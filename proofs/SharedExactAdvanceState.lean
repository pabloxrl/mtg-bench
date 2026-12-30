import SharedCombatStability
import SharedExactFrame
import SharedCombatAdvance

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactAdvanceState
open SharedCombatAdvance

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g) (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      SharedStable.land p = true → AdvancedNoncombat.Outside g p.id)
    (transition : Transition g r) : SharedExactState.Core decks r := by
  cases transition with
  | pending i next => exact before
  | terminal resolved next effect over =>
    have after := SharedCombatStability.core decks g resolved before domain effect outside
    exact SharedExactFrame.preserves decks resolved _ after rfl rfl rfl rfl
  | normal resolved pruned next effect live normal frame retained =>
    have after := SharedCombatStability.core decks g resolved before domain effect outside
    have kept := SharedExactFrame.preserves decks resolved pruned after
      (by rw [frame]; rfl) (by rw [frame]; rfl) (by rw [frame]; rfl) (by rw [frame]; rfl)
    exact SharedExactFrame.preserves decks pruned _ kept rfl rfl rfl rfl
  | early resolved pruned next effect live first frame retained =>
    have after := SharedCombatStability.core decks g resolved before domain effect outside
    have kept := SharedExactFrame.preserves decks resolved pruned after
      (by rw [frame]; rfl) (by rw [frame]; rfl) (by rw [frame]; rfl) (by rw [frame]; rfl)
    exact SharedExactFrame.preserves decks pruned _ kept rfl rfl rfl rfl

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedExactState.Core decks g) (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      SharedStable.land p = true → AdvancedNoncombat.Outside g p.id) :
    Game.advance_damage g ⦃ r => Transition g r ∧ SharedExactState.Core decks r ⦄ := by
  apply WP.spec_mono (SharedCombatAdvance.advance decks g before.toDefined domain)
  exact fun r h => ⟨h.1,preserves decks g r before domain outside h.1⟩

#print axioms preserves
#print axioms advance
end SharedExactAdvanceState
