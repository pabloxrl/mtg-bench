import SharedCombatAdvance
import SharedExactGrowth
import SharedExactCombat

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactAdvance
open SharedExactClock SharedCombatAdvance

/-- The expanded combat clock follows the actual first/normal damage response
windows, charging at most one 194-point lifelink allowance per damage step. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (core : SharedRecipeCore.Core decks g) (exactBudget : SharedExactAllocation.Budget decks g) (domain : SharedCombatResolve.Domain g)
    (clock : WindowValid g) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (transition : Transition g r) : WindowValid r := by
  have before := window_decision g point clock
  cases transition with
  | pending i next => exact clock
  | terminal resolved next effect over =>
    have growth := SharedExactGrowth.bounded_growth decks g resolved core exactBudget domain effect
    have after : LifeValid (finish resolved) := by
      cases first : g.first_damage_step
      · exact normal_preserves effect before phase first growth
      · exact early_finish_preserves effect before phase first growth
    simpa [WindowValid,LifeValid,windowCeiling,finished,finish,ceiling,allowance,AdvancedResolve.seatAt] using after
  | normal resolved pruned next effect live normal frame retained =>
    have first : g.first_damage_step = false := by
      rw [← (effect_frames effect).2.2.1]
      exact normal
    have after := normal_preserves effect before phase first (SharedExactGrowth.bounded_growth decks g resolved core exactBudget domain effect)
    rw [frame]
    simpa [WindowValid,LifeValid,windowCeiling,opened,SharedCombatClock.nextStep,nextStep,finish,ceiling,allowance,AdvancedResolve.seatAt] using after
  | early resolved pruned next effect live first frame retained =>
    have original : g.first_damage_step = true := by
      rw [← (effect_frames effect).2.2.1]
      exact first
    have after := early_preserves effect before phase original (snapshot original)
      (SharedExactGrowth.bounded_growth decks g resolved core exactBudget domain effect)
    rw [frame]
    simpa [WindowValid,LifeValid,windowCeiling,opened,SharedCombatClock.nextStep,nextStep,ceiling,allowance,AdvancedResolve.seatAt] using after

theorem budget (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactAllocation.Budget decks g) (transition : Transition g r) :
    SharedExactAllocation.Budget decks r := by
  cases transition with
  | pending i next => exact before
  | terminal resolved next effect over =>
    exact SharedExactCombat.preserves decks g resolved before effect
  | normal resolved pruned next effect live normal frame retained =>
    rw [frame]
    exact SharedExactCombat.preserves decks g resolved before effect
  | early resolved pruned next effect live first frame retained =>
    rw [frame]
    exact SharedExactCombat.preserves decks g resolved before effect

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (core : SharedDefinedCore.Core decks g) (exactBudget : SharedExactAllocation.Budget decks g) (domain : SharedCombatResolve.Domain g)
    (clock : WindowValid g) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) :
    Game.advance_damage g ⦃ r => Transition g r ∧ SharedDefinedCore.Core decks r ∧ SharedExactAllocation.Budget decks r ∧ WindowValid r ⦄ := by
  apply WP.spec_mono (SharedCombatAdvance.advance decks g core domain)
  exact fun r h => ⟨h.1,h.2,budget decks g r exactBudget h.1,preserves decks g r core.toRecipe exactBudget domain clock point phase snapshot h.1⟩

#print axioms budget
#print axioms preserves
#print axioms advance
end SharedExactAdvance
