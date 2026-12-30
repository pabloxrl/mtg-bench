import SharedCombatAdvance
import InteractionCleanup

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyExits

theorem damageDecisionPending (g r : Game) (effect : SharedCombatAdvance.Transition g r) (phase : r.phase = .Damage) (point : r.priority_point = none) : ∃ i, AdvancedPending.Next r (some i) := by
  cases effect with
  | pending i h => exact ⟨i, h⟩
  | terminal resolved hn he over =>
    simp [SharedCombatAdvance.finished] at phase
  | normal resolved pruned hn he live normal frame retained =>
    simp [SharedCombatAdvance.opened] at point
  | early resolved pruned hn he live first frame retained =>
    simp [SharedCombatAdvance.opened] at point

theorem cleanupDecisionLarge (g r : Game) (effect : InteractionCleanup.Effect g r) (phase : r.phase = .Cleanup) : 7 < (InteractionCleanup.seatAt r r.active).hand.length := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · subst r
    assumption
  · obtain ⟨s0, s1, ready, turn, _, _, _, _, rfl⟩ := effect
    cases phase

#print axioms damageDecisionPending
#print axioms cleanupDecisionLarge
end SharedReadyExits
