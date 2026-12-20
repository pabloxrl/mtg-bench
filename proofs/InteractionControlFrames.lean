import InteractionControl
import AdvancedAdvance
import AdvancedEffectFacts

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlFrames
open InteractionControl

def Frame (g r : Game) : Prop :=
  r.phase = g.phase ∧ r.priority_point = g.priority_point ∧ r.first_damage_step = g.first_damage_step

theorem window {g r} (h : Window g) (frame : Frame g r) : Window r := by
  unfold Window at h ⊢
  rw [frame.2.1,frame.1,frame.2.2]
  exact h

theorem priority {g r} (h : Window g) (priority : InteractionInvariant.HasPriority g)
    (frame : Frame g r) : Compatible r := by
  refine ⟨window h frame,?_⟩
  intro point phase
  have none : g.priority_point = none := frame.2.1.symm.trans point
  have main : g.phase = .Main1 ∨ g.phase = .Main2 := by
    simpa [InteractionInvariant.HasPriority,none] using priority
  rw [frame.1] at phase
  rcases main with main | main <;> simp [main] at phase

theorem advance {g r} (phase : g.phase = .Damage) (compatible : Compatible g)
    (transition : AdvancedAdvance.Transition g r) : Compatible r := by
  cases transition with
  | pending => exact compatible
  | terminal result hn effect over =>
    constructor
    · simp [Window,InteractionCombatAdvance.finished]
    · simp [InteractionCombatAdvance.finished]
  | normal result pruned hn effect live normal frame retained
  | early result pruned hn effect live normal frame retained =>
    constructor
    · have hp : result.phase = g.phase := by rw [AdvancedEffectFacts.frame effect]
      simp only [Window,InteractionCombatAdvance.opened]
      rw [frame]
      simp [AdvancedClock.nextStep,hp,phase]
    · simp [InteractionCombatAdvance.opened]

theorem advance_closed {g r} (phase : g.phase = .Damage)
    (transition : AdvancedAdvance.Transition g r) : r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom := by
  cases transition with
  | pending => simp [phase]
  | terminal => simp [InteractionCombatAdvance.finished]
  | normal result pruned hn effect live normal frame retained
  | early result pruned hn effect live normal frame retained =>
    have hp : result.phase = g.phase := by rw [AdvancedEffectFacts.frame effect]
    simp only [InteractionCombatAdvance.opened]
    rw [frame]
    simp [AdvancedClock.nextStep,hp,phase]

end InteractionControlFrames
