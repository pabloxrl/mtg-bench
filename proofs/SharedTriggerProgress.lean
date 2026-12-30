import SharedProgressRank
import SharedTriggerSpec

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerProgress
open SharedProgressRank
open SharedGlobal (Live playerDecks)
noncomputable section

/-- Pending-to-stack transfer strictly consumes placement work. Captured token
credits remain conserved, so this does not charge a source that has vanished. -/
theorem placed (g r : Game) (index : Usize) (targets : Targets)
    (effect : SharedTriggerSpec.Placed g index targets r) :
    priority r + 1 = priority g ∧ withPass r < withPass g := by
  obtain ⟨entry,batch,stack,selected,active,pending,pushed,state⟩ := effect
  obtain ⟨inside,chosen⟩ := List.getElem?_eq_some_iff.mp selected
  have transfer := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => TokenCapacity.program entry.program)).sum_eq
  have length := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.map_cons,List.sum_cons,chosen,← pending] at transfer
  simp only [List.length_cons,← pending] at length
  have rank : priority r + 1 = priority g := by
    rw [state]
    simp only [priority,TokenCapacity.remaining,futureEvents,futureStack,alloc.vec.Vec.length,
      pushed,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,TriggerAnnounce.object,TokenCapacity.stack,
      Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    omega
  refine ⟨rank,?_⟩
  unfold withPass
  split <;> split <;> omega

theorem removed (g r : Game) (index : Usize) (inside : index.val < g.triggers.pending.length)
    (effect : SharedTriggerSpec.Removed g index r) :
    priority r + 11 ≤ priority g ∧ withPass r < withPass g := by
  obtain ⟨batch,active,pending,state⟩ := effect
  have transfer := ((List.getElem_cons_eraseIdx_perm inside).map
    (fun entry => TokenCapacity.program entry.program)).sum_eq
  have length := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.map_cons,List.sum_cons,← pending] at transfer
  simp only [List.length_cons,← pending] at length
  have rank : priority r + 11 ≤ priority g := by
    rw [state]
    simp only [priority,TokenCapacity.remaining,futureEvents,alloc.vec.Vec.length]
    omega
  refine ⟨rank,?_⟩
  unfold withPass
  split <;> split <;> omega

@[step] theorem places (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : Live decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlaceTrigger index targets ∈ actions.val) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r => withPass r.2 < withPass g ⦄ := by
  apply WP.spec_mono (SharedTriggerSpec.places decks g index targets actions before pending live menu legal)
  exact fun r effect => (placed g r.2 index targets effect).2

@[step] theorem removes (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : Live decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r => withPass r.2 < withPass g ⦄ := by
  have owner := SharedProtocol.actor g before.state.protocol pending
  have offered := SharedTriggerMenu.legal (playerDecks decks) g before.state.toState live owner
  rw [menu,WP.spec_ok] at offered
  rcases offered.2 _ legal with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (SharedTriggerSpec.removes decks g index actions before pending live menu legal)
    exact fun r effect => (removed g r.2 index inside effect).2

#print axioms placed
#print axioms removed
#print axioms places
#print axioms removes
end
end SharedTriggerProgress
