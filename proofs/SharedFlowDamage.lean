import SharedAllocationFrame
import SharedCombatAdvance
import SharedActionNormalize
import ActivatedFlowWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedFlowDamage
open ActivatedFlow ActivatedFlowWindows SharedCombatAdvance

theorem transition (g r : Game) (valid : Valid g) (phase : g.phase = .Damage)
    (step : Transition g r) : Valid r := by
  cases step with
  | pending _ _ => exact valid
  | terminal resolved _ effect _ =>
    have turn : resolved.turn = g.turn := (SharedCombatClock.effect_frames effect).1
    apply priority_valid
    · simp [InteractionInvariant.HasPriority,finished]
    · trivial
    · simpa only [finished,turn] using valid.positive
    · intros; rfl
    · simp [finished]
  | normal resolved pruned _ effect _ normal frame shape
  | early resolved pruned _ effect _ normal frame shape =>
    have turn : resolved.turn = g.turn := (SharedCombatClock.effect_frames effect).1
    have oldPhase : resolved.phase = g.phase := (SharedCombatClock.effect_frames effect).2.1
    rw [frame]
    apply priority_valid
    · simp [InteractionInvariant.HasPriority,opened]
    · simp [InteractionControl.Window,opened,SharedCombatClock.nextStep,oldPhase,phase]
    · simpa only [opened,SharedCombatClock.nextStep,turn] using valid.positive
    · simp [Quiet,opened,SharedCombatClock.nextStep,oldPhase,phase]
    · simp [opened,SharedCombatClock.nextStep]

theorem allocated (g : Game) (valid : Valid g) (phase : g.phase = .Damage)
    (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16) :
    Valid (SharedAllocationFrame.allocated g i c xs face) := by
  refine ⟨⟨valid.compatible.window,valid.compatible.closed⟩,valid.positive,?_,
    valid.stack,valid.mana,valid.activeActor,valid.blockActor,valid.snapshot⟩
  simp [Quiet,SharedAllocationFrame.allocated,phase]

theorem normalized (g r : Game) (valid : Valid g) (phase : g.phase = .Damage)
    (pending : g.triggers.pending.val = []) (step : Transition g r) :
    Valid (SharedActionNormalize.state r) := by
  have after := transition g r valid phase step
  cases step with
  | pending i next =>
    have absent := SharedProtocol.empty g.triggers pending
    simpa [SharedActionNormalize.state,absent] using valid
  | terminal resolved next effect over =>
    have absent : resolved.outcome.isNone = false := by cases h : resolved.outcome <;> simp_all
    simpa [SharedActionNormalize.state,finished,absent] using after
  | normal resolved pruned next effect live normal frame shape =>
    apply ActivatedFlow.priority_frame _ _ after
    · simp [InteractionInvariant.HasPriority,opened]
    all_goals first | rfl | exact fun h => h
  | early resolved pruned next effect live first frame shape =>
    apply ActivatedFlow.priority_frame _ _ after
    · simp [InteractionInvariant.HasPriority,opened]
    all_goals first | rfl | exact fun h => h

#print axioms transition
#print axioms allocated
#print axioms normalized
end SharedFlowDamage
