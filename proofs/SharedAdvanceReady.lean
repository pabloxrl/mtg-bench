import SharedDecisionReady
import SharedCombatClock
import SharedReadyExits

open Aeneas Aeneas.Std mtg_engine
namespace SharedAdvanceReady
open SharedDecisionReady SharedCombatAdvance

/-- Readiness after actual damage advancement, including a zero-damage step
and a source that disappears during simultaneous state-based actions. -/
theorem effect (g r : Game) (phase : g.phase = .Damage)
    (h : Transition g r) : Ready r := by
  constructor
  · exact SharedReadyExits.damageDecisionPending g r h
  · intro cleanup
    cases h with
    | pending i next => simp [phase] at cleanup
    | terminal resolved next effect over => simp [finished] at cleanup
    | normal resolved pruned next effect live normal frame retained =>
      have fields := SharedCombatClock.effect_frames effect
      change pruned.phase = .Cleanup at cleanup
      rw [frame] at cleanup
      change resolved.phase = .Cleanup at cleanup
      rw [fields.2.1,phase] at cleanup
      contradiction
    | early resolved pruned next effect live first frame retained =>
      have fields := SharedCombatClock.effect_frames effect
      change pruned.phase = .Cleanup at cleanup
      rw [frame] at cleanup
      change resolved.phase = .Cleanup at cleanup
      rw [fields.2.1,phase] at cleanup
      contradiction

theorem normalized (g : Game) (h : Ready g) : Ready (SharedActionNormalize.state g) :=
  ⟨h.damage,h.cleanup⟩

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage) :
    Game.advance_damage g ⦃ r => Ready (SharedActionNormalize.state r) ⦄ := by
  have domain := SharedDamageReadiness.ready decks g before combat live positive point assigned
  apply WP.spec_mono (SharedCombatAdvance.advance decks g before.toDefined domain)
  exact fun r h => normalized r (effect g r phase h.1)

#print axioms effect
#print axioms normalized
#print axioms advance
end SharedAdvanceReady
