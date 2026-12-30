import SharedSpendingCore
import SharedProtocol

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingWait

/-- The first pass transfers ordinary priority without consuming event credits
or confusing a pending trigger controller with the priority holder. -/
@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have absent := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary absent priority
  rw [InteractionPass.waiting g actions live menu legal holder passed,WP.spec_ok]
  refine ⟨rfl,⟨SharedExactFrame.preserves decks g _ before.toExact rfl rfl rfl rfl,before.spending⟩,
    protocol.active,?_,?_,?_⟩
  · intro pending
    exact False.elim (pending absent)
  · intro p present
    change TriggerOrder.owner g.triggers = some p at present
    rw [absent] at present
    contradiction
  · intro _ _
    rfl

#print axioms waiting
end SharedSpendingWait
