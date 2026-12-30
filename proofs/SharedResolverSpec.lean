import SharedProgramStable
import SharedDamageStable
import SharedCreatureCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolverSpec

/-- Ordered program execution includes target revalidation, physical-card
movement only for spells, simultaneous death capture, and terminal checks. -/
def Program (g : Game) (spell : StackSpell) (p : spells.Program) (ordinary : Bool) (r : Game) : Prop :=
  ∃ after failed pruned,
    SharedProgram.Executed g after spell p
      (SpellTargets.slotLegal g p spell.targets .First)
      (SpellTargets.slotLegal g p spell.targets .Second) failed ∧
    (if ordinary then SharedOrdinaryPost.Post after spell pruned else SharedCleanup.Post after pruned) ∧
    r = SpellProgram.finish pruned spell.controller failed

/-- Physical permanent entry allocates one fresh object and captures the ETB
ability before priority resumes. Tokens are produced by typed programs. -/
def Creature (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  ∃ (board : alloc.vec.Vec Permanent) (next : U8) (batch : triggers.Batch),
    next.val = g.next_id.val + 1 ∧
    board.val = (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.val ++
      [⟨g.next_id,spell.card,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩] ∧
    batch.pending.val = g.triggers.pending.val ++
      TriggerEventEffect.emitted spell.card spell.controller g.next_id .EntersBattlefield ∧
    batch.active = (if (TriggerEventEffect.emitted spell.card spell.controller g.next_id .EntersBattlefield).isEmpty
      then g.triggers.active else g.active) ∧
    r = {g with
      seats := g.seats.set (OpeningTransition.actorIndex spell.controller)
        {TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller) with board := board}
      next_id := next
      triggers := batch}

/-- An independent effect relation for every selected resolver branch. It
uses captured programs directly and never requires a live source lookup. -/
def Effect (g : Game) (spell : StackSpell) (r : Game) : Prop :=
  match spell.ability with
  | some (_,p) => Program g spell p false r
  | none => match (Mana.facts spell.card).ability with
    | .Spell p => Program g spell p true r
    | .Damage first second => ∃ after pruned,
        SharedDamageBudget.Effects g spell.targets first second after ∧
        SharedOrdinaryPost.Post after spell pruned ∧ r = InteractionDamageResolution.finish pruned
    | _ => Creature g spell r

set_option maxHeartbeats 800000 in
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell
      ⦃ r => Effect (InteractionStack.popped g rest) spell r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have boardRoom : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max := by
    have bound := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
    have small : 240 < Usize.max := by scalar_tac
    cases spell.controller
    · exact lt_of_le_of_lt (bound 0) small
    · exact lt_of_le_of_lt (bound 1) small
  have identityRoom : g.next_id.val < 255 := by have := before.recipe.1; omega
  have pendingRoom : g.triggers.pending.length < Usize.max := by
    have bound := EventCapacity.pending g before.events
    have small : 80 < Usize.max := by scalar_tac
    exact lt_of_le_of_lt bound small
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    simp only [Effect,payload]
    rw [ActivatedResolution.dispatch _ spell id p payload]
    simpa only [Program,Bool.false_eq_true,↓reduceIte] using
      SharedAbilityPost.resolves _ spell p id payload
        (SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      simp only [Effect,payload,definition]
      rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
      simpa only [Program,↓reduceIte] using
        SharedOrdinaryPost.resolves _ spell p payload
          (SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers)
    case Damage first second =>
      simp only [Effect,payload,definition]
      exact SharedDamagePost.resolves _ spell first second payload registered definition
        (SharedDamageReady.composition decks g rest spell first second payload top before
          (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers)
    all_goals
      simp only [Effect,payload,definition]
      apply InteractionResolution.creature_resolves_expanded _ spell payload registered
      · intro a b; simp [definition]
      · intro p; simp [definition]
      · exact boardRoom
      · exact identityRoom
      · exact pendingRoom

#print axioms resolves
end SharedResolverSpec
