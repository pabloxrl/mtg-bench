import SharedRecipeAnnouncementCore
import SharedObjectCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedObjectAnnouncement

/-- Captured program provenance and token origins survive the controller's
choice of simultaneous-trigger order and targets at announcement. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedObjectCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedObjectCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedRecipeAnnouncementCore.places decks g index targets actions before.toRecipe
      live menu legal owner inside controller capacity)
    (WP.spec_and
      (SharedPayload.places g index targets actions before.payloads before.pending
        live menu legal owner inside controller capacity)
      (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity)))
  rintro r ⟨recipe,⟨ok,payload,pending⟩,_,batch,stack,active,remaining,pushed,state⟩
  refine ⟨ok,⟨⟨recipe.2,pending,payload⟩,?_⟩⟩
  rw [state]
  exact before.origins

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedObjectCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedObjectCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedRecipeAnnouncementCore.removes decks g index actions before.toRecipe live menu legal owner inside controller)
    (WP.spec_and
      (SharedTriggerRegistry.removes g index actions before.pending live menu legal owner inside controller)
      (TriggerAnnounce.removes g index actions live menu legal owner inside controller)))
  rintro r ⟨recipe,⟨ok,pending⟩,_,batch,active,remaining,state⟩
  refine ⟨ok,⟨⟨recipe.2,pending,?_⟩,?_⟩⟩
  · rw [state]; exact before.payloads
  · rw [state]; exact before.origins

#print axioms places
#print axioms removes
end SharedObjectAnnouncement
