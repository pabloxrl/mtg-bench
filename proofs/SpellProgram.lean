import SpellTargets
import SpellDamage
import SpellDraw
import SpellDestroy
import SpellModify
import SpellInstruction
import InteractionResolutionState

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgram
open OpeningTransition OpeningActions

/-- The selected condition has one constructor; all other conditions are rejected
    before a definition enters the supported registry. -/
def untargeted : spells.TargetChoices → Bool
  | .None => true
  | _ => false

/-- Instruction order uses the two legality flags captured before execution.
    No state-based actions occur between instructions. -/
def sequence (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) : Result (Game × Bool) := do
  let (failed,after) ← spells.Game.execute_instruction g spell program.first first second
  match program.second with
  | none => .ok (after,failed)
  | some instruction =>
    let (failedNext,result) ← spells.Game.execute_instruction after spell instruction first second
    let combined ← if failedNext then .ok true else .ok failed
    .ok (result,combined)

def effects (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) : Result (Game × Bool) := do
  let b ← match program.targets with
    | .None => .ok true
    | .One _ => .ok false
    | .TwoDistinct _ _ => .ok false
  if b then sequence g spell program first second
  else if first then sequence g spell program first second
  else if second then sequence g spell program first second
  else .ok (g,false)

/-- All illegal targets counter the entire program, including any untargeted
    instruction in that program. The resolver still puts the spell in graveyard. -/
theorem all_illegal (g : Game) (spell : StackSpell) (program : spells.Program)
    (targeted : untargeted program.targets = false) :
    effects g spell program false false = .ok (g,false) := by
  cases hc : program.targets <;> simp_all [effects,untargeted]

/-- The accumulated draw failure is sticky across the two instructions. -/
theorem sequence_two (g after result : Game) (spell : StackSpell) (program : spells.Program)
    (instruction : spells.Instruction) (first second failed failedNext : Bool)
    (tail : program.second = some instruction)
    (head : spells.Game.execute_instruction g spell program.first first second = .ok (failed,after))
    (next : spells.Game.execute_instruction after spell instruction first second = .ok (failedNext,result)) :
    sequence g spell program first second = .ok (result,failed || failedNext) := by
  cases failed <;> cases failedNext <;> simp [sequence,head,tail,next]

/-- The semantic result retains both instruction effects in order, and the
    final failure flag is their disjunction. -/
def Sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) : Prop :=
  ∃ middle failedHead,
    SpellInstruction.Effect g spell program.first first second failedHead middle ∧
    match program.second with
    | none => after = middle ∧ failed = failedHead
    | some instruction => ∃ failedNext,
        SpellInstruction.Effect middle spell instruction first second failedNext after ∧
        failed = (failedHead || failedNext)

/-- Composition checks actual instruction execution. The caller must establish
    the second instruction's resource conditions from the first effect. -/
@[step] theorem sequence_refines (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) (head : SpellInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead, SpellInstruction.Effect g spell program.first first second failedHead middle →
      ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction) :
    sequence g spell program first second ⦃ r => Sequenced g r.1 spell program first second r.2 ⦄ := by
  unfold sequence
  step with SpellInstruction.execute g spell program.first first second head as ⟨failedHead,middle,hm⟩
  cases ht : program.second with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨middle,failedHead,hm,by simp [ht]⟩
  | some instruction =>
    step with SpellInstruction.execute middle spell instruction first second (next middle failedHead hm instruction ht)
      as ⟨failedNext,after,hl⟩
    cases hf : failedNext
    all_goals
      simp only [hf,Bool.false_eq_true,↓reduceIte,bind_ok,WP.spec_ok]
      refine ⟨middle,failedHead,hm,?_⟩
      simp only [ht]
      exact ⟨failedNext,hl,by simp [hf]⟩

def Executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) : Prop :=
  if untargeted program.targets || first || second then
    Sequenced g after spell program first second failed
  else after = g ∧ failed = false

@[step] theorem effects_refines (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) (head : SpellInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead, SpellInstruction.Effect g spell program.first first second failedHead middle →
      ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction) :
    effects g spell program first second ⦃ r => Executed g r.1 spell program first second r.2 ⦄ := by
  unfold effects
  cases ht : program.targets <;> cases first <;> cases second <;>
    simp only [bind_ok,↓reduceIte]
  all_goals first
    | simpa [Executed,untargeted,ht] using sequence_refines g spell program _ _ head next
    | simp [Executed,untargeted,ht]

#print axioms sequence_refines
#print axioms effects_refines

/-- Draw failure belongs to the spell controller; simultaneous loss is a draw. -/
def loses (g : Game) (controller player : Player) (failed : Bool) : Bool :=
  decide ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).life = 0#u16) ||
    (failed && decide (controller = player))

def finish (g : Game) (controller : Player) (failed : Bool) : Game :=
  let one := loses g controller .One failed
  let two := loses g controller .Two failed
  if one || two then
    {g with outcome := some ⟨if one && two then none else if one then some .Two else some .One,
      if failed then .EmptyLibrary else .Life⟩}
  else g

set_option maxHeartbeats 800000 in
/-- Exact composition of the extracted resolver. The premises here expose the
    effects and postprocessing contracts; reachable-state composition must
    discharge them rather than assuming successful runtime execution. -/
theorem resolves (g after : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none)
    (ready : SpellTargets.Ready g) (failed : Bool)
    (he : effects g spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) = .ok (after,failed))
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (grave : alloc.vec.Vec cards.Card)
    (hgrave : grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card])
    (cleared0 cleared1 : Seat) (pruned : Game)
    (hpost :
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      let zero := Array.repeat 240#usize false
      let both := (seated.set 0#usize cleared0).set 1#usize cleared1
      triggers.Game.remove_lethal_with_triggers {after with seats := seated} zero =
        .ok {after with seats := both} ∧
        Game.surviving_combat {after with seats := both} = .ok pruned) :
    spells.Game.resolve_program g spell program ⦃ r => r = finish pruned spell.controller failed ⦄ := by
  unfold spells.Game.resolve_program
  step with SpellTargets.slot_refines g program spell.targets .First ready as ⟨first,hfirst⟩
  step with SpellTargets.slot_refines g program spell.targets .Second ready as ⟨second,hsecond⟩
  subst first
  subst second
  cases hchoices : program.targets <;> simp only [bind_ok]
  all_goals
    have he' := he
    simp only [effects,sequence,hchoices,bind_ok] at he'
    erw [he']
    simp only [bind_ok]
    simp only [ordinary, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    rw [player_index_exact]
    simp only [bind_ok]
    have ha := actor_index_bound spell.controller
    simp only [bind_tc_eq, Std.bind_assoc]
    step with Array.index_mut_usize_spec after.seats (actorIndex spell.controller) (by simpa using ha) as ⟨selected,hs,hback⟩
    rcases selected with ⟨seat,back⟩
    dsimp only at hs hback
    have hseat : seat = TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) := by
      cases hp : spell.controller <;> simpa [actorIndex,TwoDeck.atPlayer,TwoDeck.player,hp] using hs
    rw [hseat]
    step as ⟨actual,hactual⟩
    have same : actual = grave := (alloc.vec.Vec.eq_iff _ _).mpr (hactual.trans hgrave.symm)
    simp only [same,hback]
    obtain ⟨hremove,hp⟩ := hpost
    rw [hremove]
    simp only [bind_ok]
    rw [hp]
    simp only [bind_ok]
    step as ⟨s0,hs0⟩
    rw [hs0]
    have one : (if pruned.seats.val[0].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .One
        else .ok false) = .ok (loses pruned spell.controller .One failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[0].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [one]
    simp only [bind_ok]
    step as ⟨s1,hs1⟩
    rw [hs1]
    have two : (if pruned.seats.val[1].life = 0#u16 then Result.ok true
        else if failed then Player.Insts.CoreCmpPartialEqPlayer.eq spell.controller .Two
        else .ok false) = .ok (loses pruned spell.controller .Two failed) := by
      cases hc : spell.controller <;> cases failed <;>
        by_cases hz : pruned.seats.val[1].life = 0#u16 <;>
        simp [hz,loses,TwoDeck.atPlayer,TwoDeck.player,InteractionPriority.player_eq,InteractionPriority.same]
    erw [two]
    simp only [bind_ok]
    cases h0z : loses pruned spell.controller .One failed <;>
      cases h1z : loses pruned spell.controller .Two failed <;> cases failed <;>
      simp [finish,h0z,h1z]

/-- The catalog's typed spell branch dispatches to the checked program resolver. -/
theorem dispatch (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 52) (hab : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell g spell = spells.Game.resolve_program g spell program := by
  simp [Game.resolve_spell,ordinary,player_index_exact,Mana.catalog_facts_refines spell.card hc,hab]

/-- Dispatch itself covers all loaded definitions; composition and capacity are
separate premises of the program resolver. -/
theorem dispatch_expanded (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 60) (hab : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell g spell = spells.Game.resolve_program g spell program := by
  simp [Game.resolve_spell,ordinary,player_index_exact,Mana.expanded_facts_refines spell.card hc,hab]

#print axioms dispatch_expanded
#print axioms dispatch
#print axioms resolves
#print axioms all_illegal
#print axioms sequence_two
end SpellProgram
