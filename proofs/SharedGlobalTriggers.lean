import SharedGlobal
import SharedTurnTriggers
import SharedTriggerControl

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalTriggers
open SharedGlobal

@[step] theorem places (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize) (targets : Targets)
    (before : Live decks g) (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.PlaceTrigger index targets ∈ actions.val) :
    Game.apply g g.actor (Action.PlaceTrigger index targets) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by
    by_contra absent
    exact pending (SharedProtocol.empty g.triggers (before.pending absent))
  apply WP.spec_mono (WP.spec_and
    (SharedTurnTriggers.places (playerDecks decks) g index targets actions before.state pending live menu member)
    (SharedTriggerControl.places (playerDecks decks) g index targets actions before.state pending live menu member))
  rintro r ⟨result,ok,control,life⟩
  exact ⟨ok,fun _ => announced decks g r.2 before result.2 priority control life⟩

#print axioms places
@[step] theorem removes (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (before : Live decks g) (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.RemoveUnplaceableTrigger index ∈ actions.val) :
    Game.apply g g.actor (Action.RemoveUnplaceableTrigger index) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by
    by_contra absent
    exact pending (SharedProtocol.empty g.triggers (before.pending absent))
  apply WP.spec_mono (WP.spec_and
    (SharedTurnTriggers.removes (playerDecks decks) g index actions before.state pending live menu member)
    (SharedTriggerControl.removes (playerDecks decks) g index actions before.state pending live menu member))
  rintro r ⟨result,ok,control,life⟩
  exact ⟨ok,fun _ => announced decks g r.2 before result.2 priority control life⟩

#print axioms removes
end SharedGlobalTriggers
