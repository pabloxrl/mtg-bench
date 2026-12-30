import SharedCleanupFrames
import SharedExactClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupClock
open InteractionCleanup OpeningTransition

theorem lives (g r : Game) (effect : Effect g r) :
    ∀ p, (AdvancedResolve.seatAt r p).life = (AdvancedResolve.seatAt g p).life := by
  unfold Effect at effect
  split at effect
  · subst r; exact fun _ => rfl
  · obtain ⟨s0,s1,next,turn,h0,h1,hn,ht,rfl⟩ := effect
    intro p
    cases active : g.active <;> cases p <;>
      simp [AdvancedResolve.seatAt,Foundation.other,actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,active,
        hn.life,h0.life,h1.life]

/-- Cleanup moves the current turn's combat allowance into completed-turn
credit. No new life gain or relaxed runtime bound is assumed. -/
theorem clock (g r : Game) (before : SharedExactClock.WindowValid g)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (positive : 1 ≤ g.turn.val) (effect : Effect g r) : SharedExactClock.WindowValid r := by
  have life := lives g r effect
  unfold Effect at effect
  split at effect
  · subst r; exact before
  · obtain ⟨s0,s1,next,turn,h0,h1,hn,ht,state⟩ := effect
    have afterPhase : r.phase = .Main1 := by rw [state]
    have afterTurn : r.turn.val = g.turn.val + 1 := by rw [state]; exact ht
    have ceiling := SharedExactClock.cleanup_ceiling g r phase afterPhase afterTurn positive
    have afterPoint : r.priority_point = some .Upkeep := by rw [state]
    intro p
    have bound := before p
    rw [life p]
    simpa only [SharedExactClock.windowCeiling,afterPoint] using
      (le_trans (show (AdvancedResolve.seatAt g p).life.val ≤ SharedExactClock.ceiling g by
        simpa only [SharedExactClock.windowCeiling,point] using bound) ceiling)

#print axioms lives
#print axioms clock
end SharedCleanupClock
