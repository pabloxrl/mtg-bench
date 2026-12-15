import AdvancedAdvance

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedBoundary
open AdvancedAdvance AdvancedClock

theorem snapshot {g r : Game} (h : Transition g r)
    (hs : g.first_damage_step = true → g.early_participants.val ≠ []) :
    r.first_damage_step = true → r.early_participants.val ≠ [] := by
  cases h with
  | pending => exact hs
  | normal => simp [finish]
  | early_terminal => simp [finish]
  | early_pending first second i hn hf he ho hr hp =>
    rw [hr.1]
    simp [nextStep]
  | early_normal => simp [finish]

theorem clock {g r : Game} (h : Transition g r) (hl : LifeValid r)
    (hs : g.first_damage_step = true → g.early_participants.val ≠ []) :
    TwoDeck.LifeClock (TwoDeck.abstract r) :=
  (abstract_clock r).mpr ⟨hl,snapshot h hs⟩

/-- The public damage boundary either requests a legal allocation in its current
    step or finishes combat with the first-step snapshot cleared. -/
theorem settled {g r : Game} (h : Transition g r) :
    (∃ i, AdvancedPending.Next r (some i)) ∨
    (r.phase = .Main2 ∧ r.combat.val = [] ∧ r.first_damage_step = false ∧
      r.early_participants.val = []) := by
  cases h with
  | pending i hp => exact Or.inl ⟨i,hp⟩
  | normal => exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
  | early_terminal => exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
  | early_pending first second i hn hf he ho hr hp => exact Or.inl ⟨i,hp⟩
  | early_normal => exact Or.inr ⟨rfl,rfl,rfl,rfl⟩

end AdvancedBoundary
