import SpellBoardTypes
import AdvancedFrame

open Aeneas Aeneas.Std mtg_engine
namespace SpellBoardCombat
open SpellBoardTypes

theorem resolution {g r : Game} (h : Valid g) (effect : AdvancedResolve.Effect g r) : Valid r := by
  intro i q hq
  have origin := AdvancedEffectFacts.origin effect
  fin_cases i
  · obtain ⟨p,hp,same⟩ := origin .One q hq
    have card := congrArg UScalar.val same.2.1
    exact card ▸ h 0 p hp
  · obtain ⟨p,hp,same⟩ := origin .Two q hq
    have card := congrArg UScalar.val same.2.1
    exact card ▸ h 1 p hp

theorem advance {g r : Game} (h : Valid g) (effect : AdvancedAdvance.Transition g r) : Valid r := by
  cases effect with
  | pending => exact h
  | normal out pruned hn he live normal frame retained =>
    rw [frame]
    exact seats_eq _ _ (resolution h he) rfl
  | terminal out hn he over =>
    exact seats_eq _ _ (resolution h he) rfl
  | early out pruned hn he live first frame retained =>
    rw [frame]
    exact seats_eq _ _ (resolution h he) rfl

#print axioms advance
end SpellBoardCombat
