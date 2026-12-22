import ActivatedResolveFrames
import ActivatedHealthyHistory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPendingHistory

/-- A live closed damage decision always has a pending allocation; completed
    steps immediately open a response window or finish combat. -/
def Valid (g : Game) : Prop := g.phase = .Damage → g.priority_point = none → g.outcome = none →
  ∃ i : Usize, AdvancedPending.Next g (some i)

theorem transition (g r : Game) (effect : InteractionCombatAdvance.Transition g r) : Valid r := by
  cases effect with
  | pending i next => exact fun _ _ _ => ⟨i,next⟩
  | terminal => intro phase; cases phase
  | normal => intro _ point; cases point
  | early => intro _ point; cases point

theorem priority (g : Game) (h : InteractionInvariant.HasPriority g) : Valid g := by
  intro phase point
  simp [InteractionInvariant.HasPriority,phase,point] at h

theorem drawn (g r : Game) (effect : TurnDraw.Effect g r) : r.phase = .Main1 := by
  rcases effect with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩ <;> rfl

theorem cleanup (g r : Game) (phase : g.phase = .Cleanup) (effect : InteractionCleanup.Effect g r) : Valid r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]
    intro impossible
    rw [phase] at impossible
    cases impossible
  · obtain ⟨s0,s1,ready,turn,_,_,_,_,rfl⟩ := effect
    intro impossible; cases impossible

theorem boundary (g r : Game) (effect : ActivatedBoundaryEffect.Effect g r) : Valid r := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split_ifs at effect <;> rw [effect] <;> intro _ impossible <;> cases impossible
  | some window =>
    cases window <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split_ifs at effect
      · rw [effect]; intro impossible; cases impossible
      · obtain ⟨after,draw,frame⟩ := effect
        have phase := drawn _ after draw
        rw [frame]
        split_ifs
        · intro _ impossible; cases impossible
        · intro impossible; rw [phase] at impossible; cases impossible
    case Draw => rw [effect]; intro impossible; cases impossible
    case BeginningCombat => rw [effect]; intro impossible; cases impossible
    case AfterAttackers =>
      split_ifs at effect <;> rw [effect]
      · intro _ impossible; cases impossible
      · intro impossible; cases impossible
    case AfterBlockers =>
      obtain ⟨started,_,_,step⟩ := effect
      exact transition started r step
    case AfterFirstDamage => exact transition _ r effect
    case AfterDamage => rw [effect]; intro _ impossible; cases impossible
    case EndCombat => rw [effect]; intro impossible; cases impossible
    case EndStep => exact cleanup _ r rfl effect

theorem passed (g r : Game) (hasPriority : InteractionInvariant.HasPriority g)
    (effect : ActivatedPassEffect.Effect g r) : Valid r := by
  unfold ActivatedPassEffect.Effect at effect
  split at effect
  · split at effect
    · obtain ⟨pool,_,effect⟩ := effect
      exact boundary _ r effect
    · obtain ⟨rest,spell,resolved,_,effect,frame⟩ := effect
      have fields := ActivatedResolveFrames.effect _ resolved spell effect
      simp only [ActivatedResolveFrames.shape,Prod.mk.injEq] at fields
      rw [frame]
      apply priority
      simpa only [InteractionInvariant.HasPriority,fields.2.1,fields.2.2.1,InteractionStack.popped] using hasPriority
  · rw [effect]
    exact priority _ hasPriority

#print axioms transition
#print axioms boundary
#print axioms passed
end ActivatedPendingHistory
