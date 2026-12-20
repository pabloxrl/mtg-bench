import TurnState

namespace InteractionResetState
open TwoDeck

def reset (s : State) : State :=
  {s with
    actor := s.active, priorityActive := s.active,
    priorityHolder := s.active, priorityPassed := false}

theorem valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (priority : s.priorityPoint.isSome = true) (live : s.outcome = none) : Valid decks (reset s) := by
  have nonempty : s.priorityPoint ≠ none := by
    intro empty
    simp [empty] at priority
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 phase.1 phase.2.1).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,h19,h20,h21,h22,?_,?_⟩
  all_goals simp_all [reset]

theorem clock {s} (h : LifeClock s) : LifeClock (reset s) := h

theorem draws {s} (h : TurnState.DrawBudget s) : TurnState.DrawBudget (reset s) := h

end InteractionResetState
