import SharedStateAnnouncement
import SharedExactAnnouncement
import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactStateAnnouncement

/-- Captured program provenance and token origins survive the controller's
choice of simultaneous-trigger order and targets at announcement. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedStateAnnouncement.places decks g index targets actions before.toState live menu legal owner inside controller capacity)
    (SharedExactAnnouncement.places decks g index targets actions before.exactBudget live menu legal owner inside controller capacity))
  exact fun _ h => ⟨h.1.1,⟨h.1.2,h.2.2⟩⟩

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedStateAnnouncement.removes decks g index actions before.toState live menu legal owner inside controller)
    (SharedExactAnnouncement.removes decks g index actions before.exactBudget live menu legal owner inside controller))
  exact fun _ h => ⟨h.1.1,⟨h.1.2,h.2.2⟩⟩

#print axioms places
#print axioms removes
end SharedExactStateAnnouncement
