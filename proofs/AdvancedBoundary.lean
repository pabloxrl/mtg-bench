import AdvancedAdvance

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedBoundary
open AdvancedAdvance AdvancedClock InteractionCombatAdvance

theorem snapshot {g r : Game} (h : AdvancedAdvance.Transition g r)
    (hs : g.first_damage_step = true → g.early_participants.val ≠ []) :
    r.first_damage_step = true → r.early_participants.val ≠ [] := by
  cases h with
  | pending => exact hs
  | normal out pruned hn effect live normal frame retained =>
    rw [frame]
    simp [opened, nextStep]
  | terminal => simp [finished]
  | early out pruned hn effect live first frame retained =>
    rw [frame]
    simp [opened, nextStep]

theorem clock {g r : Game} (h : AdvancedAdvance.Transition g r)
    (hl : InteractionCombatClock.Valid r)
    (hs : g.first_damage_step = true → g.early_participants.val ≠ []) :
    InteractionCombatClock.AbstractValid (TwoDeck.abstract r) ∧
      (r.first_damage_step = true → r.early_participants.val ≠ []) :=
  ⟨(InteractionCombatClock.abstract_valid r).mpr hl, snapshot h hs⟩

/-- A completed step exposes its response window; only a terminal result finishes
    combat immediately. Pending damage assignments remain separate decisions. -/
theorem settled {g r : Game} (h : AdvancedAdvance.Transition g r) :
    (∃ i, AdvancedPending.Next r (some i)) ∨
    (r.priority_point = some .AfterDamage ∧ r.actor = r.active) ∨
    (r.priority_point = some .AfterFirstDamage ∧ r.actor = r.active ∧ r.first_damage_step = false) ∨
    (r.phase = .Main2 ∧ r.combat.val = [] ∧ r.first_damage_step = false ∧
      r.early_participants.val = [] ∧ r.outcome ≠ none) := by
  cases h with
  | pending i hp => exact Or.inl ⟨i,hp⟩
  | normal => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  | terminal out hn effect over => exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,over⟩))
  | early out pruned hn effect live first frame retained =>
    refine Or.inr (Or.inr (Or.inl ⟨rfl,rfl,?_⟩))
    change pruned.first_damage_step = false
    rw [frame]
    rfl

end AdvancedBoundary
