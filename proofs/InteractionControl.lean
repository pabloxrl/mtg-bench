import InteractionInvariant
import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControl

/-- The window belongs to the underlying turn stage; first-strike responses
    precede normal damage. This condition is separate from card conservation. -/
def Window (g : Game) : Prop :=
  match g.priority_point with
  | none => True
  | some .Upkeep | some .Draw => g.phase = .Main1
  | some .BeginningCombat | some .AfterAttackers => g.phase = .Attack
  | some .AfterBlockers => g.phase = .Block
  | some .AfterFirstDamage => g.phase = .Damage ∧ g.first_damage_step = false
  | some .AfterDamage => g.phase = .Damage
  | some .EndCombat => g.phase = .Attack ∨ g.phase = .Damage
  | some .EndStep => g.phase = .Main2

structure Compatible (g : Game) : Prop where
  window : Window g
  closed : g.priority_point = none →
    (g.phase = .Attack ∨ g.phase = .Block ∨ g.phase = .Damage ∨ g.phase = .Cleanup) →
    g.priority = ⟨g.active,g.active,false⟩

theorem priority_phase {g} (h : Window g) (priority : InteractionInvariant.HasPriority g) :
    g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup := by
  cases point : g.priority_point with
  | none => simp only [InteractionInvariant.HasPriority,point,Option.isSome_none,Bool.false_eq_true,false_or] at priority
            rcases priority with phase | phase <;> simp [phase]
  | some window =>
    cases window <;> simp_all [Window]
    rcases h with phase | phase <;> simp [phase]

theorem opening {decks g} (h : OpeningInvariant.Inv decks g) : Compatible g := by
  constructor
  · have stage := h.stage
    cases phase : g.phase <;> simp_all [OpeningInvariant.Stage,Window,h.point]
  · intro _ _
    exact h.priority

end InteractionControl
