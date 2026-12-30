import SharedPotential
import SharedExactStateAnnouncement

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialTrigger
open SharedPotential
noncomputable section

theorem not_paid (entry : triggers.Captured) (targets : Targets)
    (registered : SharedTriggerRegistry.Captured entry) :
    paidEntry (TriggerAnnounce.object entry targets) = false := by
  obtain ⟨_,ability,definition,_,_⟩ := registered
  simp [paidEntry,TriggerAnnounce.object,SharedStackEvents.triggered,definition]

@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (budget : Budget g) (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ∧ Budget r.2 ⦄ := by
  have capacity := (SharedPotential.capacity g budget before.events before.resources.2.1).2
  apply WP.spec_mono (WP.spec_and
    (SharedExactStateAnnouncement.places decks g index targets actions before live menu legal owner inside controller capacity)
    (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity))
  rintro r ⟨⟨ok,core⟩,_,batch,stack,active,remaining,pushed,state⟩
  refine ⟨ok,core,?_⟩
  have selected := before.pending g.triggers.pending.val[index.val] (List.getElem_mem _)
  have counted := not_paid _ targets selected
  rw [state]
  simpa [Budget,potential,pushed,counted] using budget

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (budget : Budget g) (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ∧ Budget r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedExactStateAnnouncement.removes decks g index actions before live menu legal owner inside controller)
    (TriggerAnnounce.removes g index actions live menu legal owner inside controller))
  rintro r ⟨⟨ok,core⟩,_,batch,active,remaining,state⟩
  refine ⟨ok,core,?_⟩
  rw [state]
  exact budget

#print axioms places
#print axioms removes
end
end SharedPotentialTrigger
