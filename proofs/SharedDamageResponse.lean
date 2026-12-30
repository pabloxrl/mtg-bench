import SharedFlowDamage
import ActivatedDamageResponse

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageResponse

 def Controls (g : Game) : Prop :=
    (ActivatedDamageResponse.Required g → ActivatedAllocations.Zero g) ∧
    (¬ InteractionInvariant.HasPriority g → g.triggers.pending.val = []) ∧
    g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

 theorem transition (g r : Game) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (pending : g.triggers.pending.val = []) (step : SharedCombatAdvance.Transition g r) :
    Controls (SharedActionNormalize.state r) := by
  cases step with
  | pending i next =>
    refine ⟨?_,fun _ => pending,?_,?_⟩
    · intro required
      simp [ActivatedDamageResponse.Required,InteractionInvariant.HasPriority,SharedActionNormalize.state,point,phase] at required
    · simp [SharedActionNormalize.state,phase]
    · simp [SharedActionNormalize.state,phase]
  | terminal resolved next effect over =>
    refine ⟨fun _ => ActivatedAllocations.empty _ rfl,?_,by simp [SharedActionNormalize.state,SharedCombatAdvance.finished],by simp [SharedActionNormalize.state,SharedCombatAdvance.finished]⟩
    intro absent
    exact False.elim (absent (by simp [InteractionInvariant.HasPriority,SharedActionNormalize.state,SharedCombatAdvance.finished]))
  | normal resolved pruned next effect live normal frame shape
  | early resolved pruned next effect live first frame shape =>
    have oldPhase : resolved.phase = g.phase := (SharedCombatClock.effect_frames effect).2.1
    refine ⟨fun _ => ActivatedAllocations.pruned (SharedCombatClock.nextStep resolved) _ resolved.combat.val shape,?_,?_,?_⟩
    · intro absent
      exact False.elim (absent (by simp [InteractionInvariant.HasPriority,SharedActionNormalize.state,SharedCombatAdvance.opened]))
    · rw [frame]
      simp [SharedActionNormalize.state,SharedCombatAdvance.opened,SharedCombatClock.nextStep,oldPhase,phase]
    · rw [frame]
      simp [SharedActionNormalize.state,SharedCombatAdvance.opened,SharedCombatClock.nextStep,oldPhase,phase]

#print axioms transition
end SharedDamageResponse
