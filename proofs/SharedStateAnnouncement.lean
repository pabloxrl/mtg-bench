import SharedObjectAnnouncement
import SharedStateFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedStateAnnouncement

/-- Captured program provenance and token origins survive the controller's
choice of simultaneous-trigger order and targets at announcement. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedStateCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedStateCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedObjectAnnouncement.places decks g index targets actions before.toObjects live menu legal owner inside controller capacity)
    (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity))
  rintro r ⟨⟨ok,objects⟩,_,batch,stack,active,remaining,pushed,state⟩
  refine ⟨ok,SharedStateFrame.core decks g r.2 before objects ?_⟩
  rw [state]
  exact fun _ => rfl

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedStateCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedStateCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedObjectAnnouncement.removes decks g index actions before.toObjects live menu legal owner inside controller)
    (TriggerAnnounce.removes g index actions live menu legal owner inside controller))
  rintro r ⟨⟨ok,objects⟩,_,batch,active,remaining,state⟩
  refine ⟨ok,SharedStateFrame.core decks g r.2 before objects ?_⟩
  rw [state]
  exact fun _ => rfl

#print axioms places
#print axioms removes
end SharedStateAnnouncement
