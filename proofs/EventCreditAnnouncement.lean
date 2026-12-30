import EventCapacity
import TriggerAnnounce

open Aeneas Aeneas.Std mtg_engine
namespace EventCreditAnnouncement

/-- Placement transfers pending-event credit to the captured stack object.
Source presence is immaterial, and resolution consumes its credit. -/
@[step] theorem places (g : Game) (index : Usize) (targets : Targets)
    (actions : alloc.vec.Vec Action) (budget : EventCapacity.Budget g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ EventCapacity.Budget r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.places g index targets actions live menu legal
    owner inside controller capacity)
  rintro r ⟨ok,batch,stack,active,pending,pushed,result⟩
  refine ⟨ok,?_⟩
  have transfer := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.length_cons,← pending] at transfer
  have card := EventCapacity.card_bound g.triggers.pending.val[index.val].source.card
  rw [result]
  simp [EventCapacity.Budget,EventCapacity.remaining,alloc.vec.Vec.length,pushed,TriggerAnnounce.object,
    EventCapacity.stack] at budget ⊢
  omega

/-- Removing an unplaceable captured trigger discards its unused credits. -/
@[step] theorem removes (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (budget : EventCapacity.Budget g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ EventCapacity.Budget r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
  rintro r ⟨ok,batch,active,pending,result⟩
  refine ⟨ok,?_⟩
  have transfer := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.length_cons,← pending] at transfer
  rw [result]
  simp only [EventCapacity.Budget,EventCapacity.remaining,alloc.vec.Vec.length] at budget ⊢
  omega

#print axioms places
#print axioms removes
end EventCreditAnnouncement
