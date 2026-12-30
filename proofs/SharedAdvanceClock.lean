import SharedCombatAdvance

open Aeneas Aeneas.Std mtg_engine
namespace SharedAdvanceClock
open SharedCombatClock SharedCombatAdvance

/-- The expanded combat clock follows the actual first/normal damage response
windows, charging at most one 214-point lifelink allowance per damage step. -/
theorem preserves (g r : Game) (domain : SharedCombatResolve.Domain g)
    (clock : WindowValid g) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (transition : Transition g r) : WindowValid r := by
  have before := window_decision g point clock
  cases transition with
  | pending i next => exact clock
  | terminal resolved next effect over =>
    have growth := SharedCombatClock.growth g resolved domain effect
    have after : LifeValid (finish resolved) := by
      cases first : g.first_damage_step
      · exact normal_preserves effect before phase first growth
      · exact early_finish_preserves effect before phase first growth
    simpa [WindowValid,LifeValid,windowCeiling,finished,finish,ceiling,allowance,AdvancedResolve.seatAt] using after
  | normal resolved pruned next effect live normal frame retained =>
    have first : g.first_damage_step = false := by
      rw [← (effect_frames effect).2.2.1]
      exact normal
    have after := normal_preserves effect before phase first (SharedCombatClock.growth g resolved domain effect)
    rw [frame]
    simpa [WindowValid,LifeValid,windowCeiling,opened,nextStep,finish,ceiling,allowance,AdvancedResolve.seatAt] using after
  | early resolved pruned next effect live first frame retained =>
    have original : g.first_damage_step = true := by
      rw [← (effect_frames effect).2.2.1]
      exact first
    have after := early_preserves effect before phase original (snapshot original)
      (SharedCombatClock.growth g resolved domain effect)
    rw [frame]
    simpa [WindowValid,LifeValid,windowCeiling,opened,nextStep,ceiling,allowance,AdvancedResolve.seatAt] using after

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (core : SharedDefinedCore.Core decks g) (domain : SharedCombatResolve.Domain g)
    (clock : WindowValid g) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) :
    Game.advance_damage g ⦃ r => Transition g r ∧ SharedDefinedCore.Core decks r ∧ WindowValid r ⦄ := by
  apply WP.spec_mono (SharedCombatAdvance.advance decks g core domain)
  exact fun r h => ⟨h.1,h.2,preserves g r domain clock point phase snapshot h.1⟩

#print axioms preserves
#print axioms advance
end SharedAdvanceClock
