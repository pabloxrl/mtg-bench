import SharedGameRankBound
import SharedCleanupProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalProgressHelpers
open SharedGameRank SharedGlobal
noncomputable section

theorem advances (decks : Fin 2 → cards.Deck) (g r : Game) (after : Live decks r)
    (live : r.outcome = none) (h : SharedCleanupProgress.Advances g r) : rank r < rank g := by
  apply outer_decreases g r _ (SharedGameRankBound.decision_bound decks r after)
  rcases h with ⟨turn,stage⟩ | turn
  · exact SharedStageRank.same_turn g r turn stage
  · exact SharedStageRank.next_turn g r turn
      (Nat.le_of_lt (ActivatedDrawClock.turn_bound r after.state.drawClock live))

theorem same (g r : Game) (h : SharedPriorityShape.Same g r) (decreased : decision r < decision g) : rank r < rank g := by
  obtain ⟨turn,stage⟩ := SharedPriorityShape.stage g r h
  simp only [rank,SharedStageRank.outer,turn,stage]
  omega

#print axioms advances
#print axioms same
end
end SharedGlobalProgressHelpers
