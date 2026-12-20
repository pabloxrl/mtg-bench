import TurnState

namespace InteractionEndCombatState
open TwoDeck

def endCombat (s : State) : State :=
  {s with
    actor := s.active, priorityPoint := some .endCombat,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

def finished (s : State) : State :=
  {s with
    phase := .main2, actor := s.active, priorityPoint := none,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false,
    combat := [], firstDamageStep := false, earlyParticipants := []}

theorem end_valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (point : s.priorityPoint = some .afterDamage) (live : s.outcome = none) :
    Valid decks (endCombat s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,h19,h20,h21,h22,?_,?_⟩
  · simp [endCombat,phase.1,phase.2.1]
  · simp [endCombat,phase.1]
  · simp [endCombat,phase.2.1]
  · intro hm hb
    exact ⟨(h14 hm hb).1,by simp [endCombat]⟩
  · simp [endCombat]
  · simp [endCombat,phase.2.2]
  · simp [endCombat]
  · simpa only [endCombat,live] using h24

theorem finish_valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom)
    (empty : s.stack = [])
    (live : s.outcome = none) : Valid decks (finished s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [finished]
  · simp [finished]
  · simp [finished]
  · intro hm hb
    exact ⟨(h14 phase.1 phase.2).1,by simp [finished]⟩
  all_goals simp_all only [finished,live,List.map_nil,List.nodup_nil,List.flatMap_nil,
    List.not_mem_nil,false_implies,implies_true,not_false_eq_true,reduceCtorEq,or_self]

theorem end_clock {s} (h : LifeClock s) (point : s.priorityPoint = some .afterDamage) :
    LifeClock (endCombat s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,endCombat,point] using h

theorem finish_clock {s} (h : LifeClock s) (point : s.priorityPoint = some .endCombat) :
    LifeClock (finished s) := by
  refine ⟨?_,by simp [finished]⟩
  simpa [lifeCeiling,combatAllowance,finished,point] using h.1

theorem end_draws {s} (h : TurnState.DrawBudget s) (point : s.priorityPoint = some .afterDamage) :
    TurnState.DrawBudget (endCombat s) := by
  simpa [TurnState.DrawBudget,endCombat,point] using h

theorem finish_draws {s} (h : TurnState.DrawBudget s) (point : s.priorityPoint = some .endCombat) :
    TurnState.DrawBudget (finished s) := by
  simpa [TurnState.DrawBudget,finished,point] using h

end InteractionEndCombatState
