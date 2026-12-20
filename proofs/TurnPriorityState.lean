import TurnState

namespace TurnPriorityState
open TwoDeck

def endStep (s : State) : State :=
  {s with
    actor := s.active, priorityPoint := some .endStep,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

theorem valid {decks s} (h : Valid decks s) (phase : s.phase = .main2)
    (live : s.outcome = none) : Valid decks (endStep s) := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by simp [phase]) (by simp [phase])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,h19,h20,h21,h22,?_,?_⟩
  all_goals simp_all [endStep]

theorem clock {s} (h : LifeClock s) (phase : s.phase = .main2)
    (point : s.priorityPoint = none) : LifeClock (endStep s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,endStep,phase,point] using h

theorem draws {s} (h : TurnState.DrawBudget s) (point : s.priorityPoint = none) :
    TurnState.DrawBudget (endStep s) := by
  simpa [TurnState.DrawBudget,endStep,point] using h

end TurnPriorityState
