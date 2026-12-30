import SharedProgressRank
import SharedCastSpec

open Aeneas Aeneas.Std mtg_engine
namespace SharedCastProgress
open SharedProgressRank InteractionActivation OpeningTransition
noncomputable section

/-- A physical card moves from hand weight twelve to stack weight ten.
Allocation/future-event credits move with it, and payment cannot add mana. -/
theorem cast (g r : Game) (index : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (inside : index.val < (seat g).hand.length)
    (effect : ActivatedPriorityEffect.Cast g index payment targets r) :
    priority r + 2 ≤ priority g ∧ withPass r < withPass g := by
  unfold ActivatedPriorityEffect.Cast at effect
  rw [← DeploymentAPI.activation_seat] at effect
  obtain ⟨hand,stack,next,generic,coordinates,removed,pushed,state⟩ := effect
  have tokens := ((List.getElem_cons_eraseIdx_perm inside).map TokenCapacity.card).sum_eq
  have events := ((List.getElem_cons_eraseIdx_perm inside).map EventCapacity.card).sum_eq
  have length := (List.getElem_cons_eraseIdx_perm inside).length_eq
  simp only [List.map_cons,List.sum_cons,← removed] at tokens events
  simp only [List.length_cons,← removed] at length
  have mana : ActivatedPotential.total next ≤ ActivatedPotential.total (pool g) := by
    have h0 := (coordinates 0 (by omega)).2
    have h1 := (coordinates 1 (by omega)).2
    have h2 := (coordinates 2 (by omega)).2
    have h3 := (coordinates 3 (by omega)).2
    have h4 := (coordinates 4 (by omega)).2
    have h5 := (coordinates 5 (by omega)).2
    unfold ActivatedPotential.total
    omega
  rw [_root_.getElem!_pos (seat g).hand.val index.val inside] at pushed
  have rank : priority r + 2 ≤ priority g := by
    rw [state]
    cases actor : g.actor <;>
      simp [priority,TokenCapacity.remaining,TokenCapacity.seat,EventCapacity.seat,
        futureEvents,futureStack,SharedPotential.unspent,actorIndex,seat,actor,Array.set_val_eq,
        pool,TwoDeck.atPlayer,TwoDeck.player,alloc.vec.Vec.length,pushed,
        List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_append,List.length_cons,List.length_nil,TokenCapacity.stack,
        Option.isNone_none,↓reduceIte,_root_.getElem!_pos (seat g).hand.val index.val inside] at tokens events length mana ⊢
    all_goals omega
  refine ⟨rank,?_⟩
  unfold withPass
  split <;> split <;> omega

#print axioms cast
end
end SharedCastProgress
