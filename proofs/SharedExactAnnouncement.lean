import SharedExactAllocation
import TriggerAnnounce

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactAnnouncement

/-- Captured allocation credits move to the announced stack object. Source
presence is immaterial: both representations use the captured program. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize) (targets : Targets)
    (actions : alloc.vec.Vec Action) (budget : SharedExactAllocation.Budget decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactAllocation.Budget decks r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.places g index targets actions live menu legal
    owner inside controller capacity)
  rintro r ⟨ok,batch,stack,active,pending,pushed,result⟩
  refine ⟨ok,?_⟩
  have transfer := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => TokenCapacity.program entry.program)).sum_eq
  have counters := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => CounterCapacity.program entry.program)).sum_eq
  simp only [List.map_cons,List.sum_cons,← pending] at transfer counters
  rw [result]
  simp [SharedExactAllocation.Budget,TokenCapacity.remaining,CounterCapacity.used,CounterCapacity.remaining,pushed,TriggerAnnounce.object,
    TokenCapacity.stack,CounterCapacity.stack] at budget ⊢
  constructor <;> omega

/-- Removing an unplaceable captured trigger discards its unused credits. -/
@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (budget : SharedExactAllocation.Budget decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactAllocation.Budget decks r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
  rintro r ⟨ok,batch,active,pending,result⟩
  refine ⟨ok,?_⟩
  have transfer := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => TokenCapacity.program entry.program)).sum_eq
  have counters := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => CounterCapacity.program entry.program)).sum_eq
  simp only [List.map_cons,List.sum_cons,← pending] at transfer counters
  rw [result]
  simp only [SharedExactAllocation.Budget,TokenCapacity.remaining,CounterCapacity.used,CounterCapacity.remaining] at budget ⊢
  constructor <;> omega

#print axioms places
#print axioms removes
end SharedExactAnnouncement
