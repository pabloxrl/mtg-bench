import SpellDamage
import SpellDraw
import SpellDestroy
import SpellModify

open Aeneas Aeneas.Std mtg_engine
namespace SpellInstruction

def enabled (slot : spells.TargetSlot) (first second : Bool) : Bool :=
  match slot with | .First => first | .Second => second

def selected (spell : StackSpell) (slot : spells.TargetSlot) (first second : Bool) : Option Target :=
  if enabled slot first second then SpellCharacteristics.selectedTarget slot spell.targets else none

/-- Semantic relation for every typed instruction. False or absent target slots
    produce no effect; draw binding is independent of targeting. -/
def Effect (g : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (after : Game) : Prop :=
  match instruction with
  | .Damage _ slot (.Fixed amount) => failed = false ∧
      match selected spell slot first second with
      | none => after = g
      | some target => SpellDamage.Effect g target amount after
  | .Draw .Controller (.Fixed amount) =>
      ∃ s : Seat,
        SpellDraw.DrawState (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)) s failed amount.val ∧
        after = {g with seats := g.seats.set (OpeningTransition.actorIndex spell.controller) s}
  | .Destroy slot => failed = false ∧
      match selected spell slot first second with
      | some (.Creature id) => SpellDestroy.Destroyed g id after
      | _ => after = g
  | .Modify slot change => failed = false ∧
      match selected spell slot first second with
      | some (.Creature id) => SpellModify.ModifiedGame g after change id
      | _ => after = g

/-- Finite-resource preconditions of the actual instruction implementations.
    These must be derived from and preserved by the whole-game invariant. -/
def Ready (g : Game) (spell : StackSpell) : spells.Instruction → Prop
  | .Damage _ _ (.Fixed amount) => SpellTargets.Ready g ∧
      ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + amount.val ≤ 65535
  | .Draw _ _ =>
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 40 ∧
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).hand.length +
        (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 80
  | .Destroy _ => (∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40) ∧
      (∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
  | .Modify _ change => (∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 40) ∧
      (∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, SpellModify.Safe change p)

/-- Complete instruction refinement, using the checked loops rather than
    assuming successful outputs of intermediate executable helpers. -/
@[step] theorem execute (g : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second : Bool) (h : Ready g spell instruction) :
    spells.Game.execute_instruction g spell instruction first second ⦃ r =>
      Effect g spell instruction first second r.1 r.2 ⦄ := by
  cases instruction with
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact SpellDraw.instruction g spell amount first second h.1 h.2
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      cases hv : enabled slot first second with
      | false =>
        rw [SpellDamage.illegal_instruction g spell slot source amount first second hv]
        simp [Effect,selected,hv]
      | true =>
        cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
        | none =>
          rw [SpellDamage.absent_instruction g spell slot source amount first second ht]
          simp [Effect,selected,hv,ht]
        | some target =>
          step with SpellDamage.catalog_instruction g spell slot source amount first second target hv ht h.1 h.2
            as ⟨after,hfailed,he⟩
          simpa [Effect,selected,hv,ht,hfailed] using he
  | Destroy slot =>
    cases hv : enabled slot first second with
    | false =>
      rw [SpellDestroy.illegal_instruction g spell slot first second hv]
      simp [Effect,selected,hv]
    | true =>
      cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
      | none =>
        rw [SpellDestroy.absent_instruction g spell slot first second ht]
        simp [Effect,selected,hv,ht]
      | some target =>
        cases target with
        | Player player =>
          cases slot <;>
            simp_all [spells.Game.execute_instruction,Effect,selected,enabled,
              SpellCharacteristics.target_slot_refines]
        | Creature id =>
          step with SpellDestroy.instruction g spell slot first second id hv ht h.1 h.2
            as ⟨after,hfailed,he⟩
          simpa [Effect,selected,hv,ht,hfailed] using he
  | Modify slot change =>
    cases hv : enabled slot first second with
    | false =>
      rw [SpellModify.illegal_instruction g spell slot change first second hv]
      simp [Effect,selected,hv]
    | true =>
      cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
      | none =>
        rw [SpellModify.absent_instruction g spell slot change first second ht]
        simp [Effect,selected,hv,ht]
      | some target =>
        cases target with
        | Player player =>
          cases slot <;>
            simp_all [spells.Game.execute_instruction,Effect,selected,enabled,
              SpellCharacteristics.target_slot_refines]
        | Creature id =>
          step with SpellModify.instruction g spell slot change first second id hv ht h.1
            (fun i p hp _ => h.2 i p hp) as ⟨after,hfailed,he⟩
          simpa [Effect,selected,hv,ht,hfailed] using he

#print axioms execute
end SpellInstruction
