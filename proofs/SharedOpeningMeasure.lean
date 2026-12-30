import SharedGameRankBound
import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine
namespace SharedOpeningMeasure
open OpeningTransition OpeningRound Mulligan SharedGameRank SharedStageRank
noncomputable section

def score (g : Game) : Nat :=
  20 * (14 - (g.mulligans.val[0].val + g.mulligans.val[1].val)) +
  g.bottom.val[0].val + g.bottom.val[1].val +
  (if g.declarations.val[0].isNone then 1 else 0) + (if g.declarations.val[1].isNone then 1 else 0)

theorem decision_open (g : Game) (phase : g.phase = .Mulligan ∨ g.phase = .Bottom)
    (point : g.priority_point = none) : decision g = score g := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by
    rcases phase with phase | phase <;> simp [InteractionInvariant.HasPriority,point,phase]
  rcases phase with phase | phase <;> simp [decision,score,noPriority,phase]

theorem advance_score (g : Game) : score (advanceGame g) = score g := by
  unfold advanceGame
  split_ifs <;> rfl

theorem advance_turn (g : Game) : (advanceGame g).turn = g.turn := by
  unfold advanceGame
  split_ifs <;> rfl

theorem advance_stage (g : Game) (point : g.priority_point = none) :
    stage (advanceGame g) ≤ 20 := bounded _

theorem advance_open (g : Game) (point : g.priority_point = none) :
    (stage (advanceGame g) = 20 ∧ decision (advanceGame g) = score g) ∨
    stage (advanceGame g) < 20 := by
  unfold advanceGame
  split_ifs
  all_goals simp [stage,point,decision,InteractionInvariant.HasPriority,score]

#print axioms decision_open
#print axioms advance_score
#print axioms advance_turn
#print axioms advance_open
end
end SharedOpeningMeasure
