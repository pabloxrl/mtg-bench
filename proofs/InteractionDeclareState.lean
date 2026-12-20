import TurnState

namespace InteractionDeclareState
open TwoDeck

def attack (s : State) : State :=
  {s with
    actor := s.active, priorityPoint := none,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

def block (s : State) : State :=
  {s with
    phase := .block, actor := other s.active, priorityPoint := none,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

def skipped (s : State) : State :=
  {s with
    actor := s.active, priorityPoint := some .endCombat,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

theorem attack_valid {decks s} (h : Valid decks s) (phase : s.phase = .attack)
    (empty : s.stack = []) (live : s.outcome = none) : Valid decks (attack s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by simp [phase]) (by simp [phase])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,h19,h20,h21,h22,?_,?_⟩
  all_goals simp_all [attack]

theorem block_valid {decks s} (h : Valid decks s) (phase : s.phase = .attack)
    (empty : s.stack = []) (live : s.outcome = none) : Valid decks (block s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by simp [phase]) (by simp [phase])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,h20,h21,?_,?_,?_⟩
  · simp [block]
  · simp [block]
  · simp [block]
  · simp [block,settled]
  · simp [block,empty]
  · simp [block]
  · simp [block]
  · intro c member
    obtain ⟨attacker,length,blocked,defenders,attack,oldblock⟩ := h22 c member
    obtain ⟨none,unblocked,player⟩ := attack phase
    have assigned : c.assigned = [] := by apply List.eq_nil_of_length_eq_zero; simpa [none] using length
    exact ⟨attacker,length,blocked,defenders,by simp [block],by simp [assigned,player]⟩
  · simp [block]
  · simpa only [block,live] using h24

theorem skipped_valid {decks s} (h : Valid decks s) (phase : s.phase = .attack)
    (live : s.outcome = none) : Valid decks (skipped s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by simp [phase]) (by simp [phase])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,h19,h20,h21,h22,?_,?_⟩
  all_goals simp_all [skipped]

theorem attack_clock {s} (h : LifeClock s) (phase : s.phase = .attack)
    (point : s.priorityPoint = some .beginningCombat) : LifeClock (attack s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,attack,phase,point] using h

theorem block_clock {s} (h : LifeClock s) (phase : s.phase = .attack)
    (point : s.priorityPoint = some .afterAttackers) : LifeClock (block s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,block,phase,point] using h

theorem skipped_clock {s} (h : LifeClock s) (phase : s.phase = .attack)
    (point : s.priorityPoint = some .afterAttackers) : LifeClock (skipped s) := by
  refine ⟨?_,h.2⟩
  intro p
  have bound := h.1 p
  simp [lifeCeiling,combatAllowance,phase,point,skipped] at bound ⊢
  omega

theorem attack_draws {s} (h : TurnState.DrawBudget s)
    (point : s.priorityPoint = some .beginningCombat) : TurnState.DrawBudget (attack s) := by
  simpa [TurnState.DrawBudget,attack,point] using h

theorem block_draws {s} (h : TurnState.DrawBudget s)
    (point : s.priorityPoint = some .afterAttackers) : TurnState.DrawBudget (block s) := by
  simpa [TurnState.DrawBudget,block,point] using h

theorem skipped_draws {s} (h : TurnState.DrawBudget s)
    (point : s.priorityPoint = some .afterAttackers) : TurnState.DrawBudget (skipped s) := by
  simpa [TurnState.DrawBudget,skipped,point] using h

end InteractionDeclareState
