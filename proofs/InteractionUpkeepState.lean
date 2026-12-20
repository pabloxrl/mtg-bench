import TurnState

namespace InteractionUpkeepState
open TwoDeck DeploymentState

/-- The empty-stack upkeep boundary consumes a draw and restores active priority. -/
def drawn (s : State) (lib : List Nat) (c : Nat) : State :=
  {s with
    seats := fun p => if p = s.active then {s.seats p with hand := (s.seats p).hand ++ [c], library := lib} else s.seats p,
    phase := .main1, actor := s.active, priorityPoint := some .draw,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

def failed (s : State) : State :=
  {s with
    phase := .main1, actor := s.active, priorityPoint := none,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false,
    outcome := some (some (other s.active),.emptyLibrary)}

theorem drawn_valid {decks s} (h : Valid decks s) (phase : s.phase = .main1)
    (empty : s.stack = []) (live : s.outcome = none) (lib : List Nat) (c : Nat)
    (library : lib ++ [c] = (s.seats s.active).library) : Valid decks (drawn s lib c) := by
  have seats : ∀ p, seatValid (decks p) ((drawn s lib c).seats p) := by
    intro p
    have old : seatValid (decks p) (s.seats p) := by simpa [empty] using h.1 p
    by_cases same : p = s.active
    · subst p
      simpa [drawn] using TurnState.draw_seat old lib c library
    · simpa [drawn,same] using old
  have ids : boardIds (drawn s lib c) = boardIds s := by
    cases a : s.active <;> simp [drawn,boardIds,a]
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have combat := h19 (Or.inl phase)
  refine ⟨by simpa [drawn,empty] using seats,by simpa only [ids] using h2,?_,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,h20,h21,?_,?_,?_⟩
  · change ∀ id ∈ boardIds (drawn s lib c), id < s.nextId
    rw [ids]
    exact h3
  · simp [drawn]
  · simp [drawn]
  · simp [drawn]
  · intro hm hb
    exact ⟨(h14 (by simp [phase]) (by simp [phase])).1,by simp [drawn]⟩
  · simp [drawn]
  · simp [drawn]
  · simp [drawn,combat]
  · simp [drawn,combat]
  · simp [drawn]
  · simp only [drawn,live]
    intro p
    have life := h24
    rw [live] at life
    split_ifs <;> exact life p

theorem failed_valid {decks s} (h : Valid decks s) (phase : s.phase = .main1)
    (live : s.outcome = none) (library : (s.seats s.active).library = []) : Valid decks (failed s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have combat := h19 (Or.inl phase)
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,h20,h21,?_,?_,?_⟩
  · simp [failed]
  · simp [failed]
  · simp [failed]
  · intro hm hb
    exact ⟨(h14 (by simp [phase]) (by simp [phase])).1,by simp [failed]⟩
  · simp [failed]
  · simp [failed]
  · simp [failed,combat]
  · simp [failed,combat]
  · simp [failed]
  · have double : other (other s.active) = s.active := by cases s.active <;> rfl
    simpa [failed,double,library] using (show ∀ p, 0 < (s.seats p).life from by simpa [live] using h24)

theorem drawn_budget {s} (h : Budget s) (lib : List Nat) (c : Nat) : Budget (drawn s lib c) := by
  cases a : s.active <;> simpa [Budget,used,drawn,a] using h

theorem drawn_clock {s} (h : LifeClock s) (phase : s.phase = .main1)
    (point : s.priorityPoint = some .upkeep) (lib : List Nat) (c : Nat) : LifeClock (drawn s lib c) := by
  refine ⟨?_,h.2⟩
  intro p
  have bound := h.1 p
  simp only [lifeCeiling,combatAllowance,phase,point] at bound
  simp only [drawn,lifeCeiling,combatAllowance]
  split_ifs <;> exact bound

theorem failed_clock {s} (h : LifeClock s) (phase : s.phase = .main1)
    (point : s.priorityPoint = some .upkeep) : LifeClock (failed s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,failed,phase,point] using h

theorem drawn_draws {s} (h : TurnState.DrawBudget s) (live : s.outcome = none)
    (point : s.priorityPoint = some .upkeep) (lib : List Nat) (c : Nat)
    (library : lib ++ [c] = (s.seats s.active).library) : TurnState.DrawBudget (drawn s lib c) := by
  have length := congrArg List.length library
  cases a : s.active <;>
    simp [TurnState.DrawBudget,drawn,live,point,a] at h length ⊢ <;> omega

theorem failed_draws {s} (h : TurnState.DrawBudget s) (live : s.outcome = none)
    (point : s.priorityPoint = some .upkeep) : TurnState.DrawBudget (failed s) := by
  simpa [TurnState.DrawBudget,failed,live,point] using h

def entered (s : State) : State :=
  {s with
    phase := .main1, actor := s.active, priorityPoint := none,
    priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

theorem entered_valid {decks s} (h : Valid decks s) (phase : s.phase = .main1)
    (live : s.outcome = none) : Valid decks (entered s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have combat := h19 (Or.inl phase)
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,h20,h21,?_,?_,?_⟩
  · simp [entered]
  · simp [entered]
  · simp [entered]
  · intro hm hb
    exact ⟨(h14 (by simp [phase]) (by simp [phase])).1,by simp [entered]⟩
  · simp [entered]
  · simp [entered]
  · simp [entered,combat]
  · simp [entered,combat]
  · simp [entered]
  · simpa only [entered,live] using h24

theorem entered_clock {s} (h : LifeClock s) (phase : s.phase = .main1)
    (point : s.priorityPoint = some .upkeep ∨ s.priorityPoint = some .draw) : LifeClock (entered s) := by
  rcases point with point | point <;>
    simpa [LifeClock,lifeCeiling,combatAllowance,entered,phase,point] using h

theorem entered_draws {decks s} (hv : Valid decks s) (h : TurnState.DrawBudget s)
    (live : s.outcome = none)
    (point : (s.priorityPoint = some .upkeep ∧ s.turn = 1) ∨ s.priorityPoint = some .draw) :
    TurnState.DrawBudget (entered s) := by
  rcases point with ⟨point,turn⟩ | point
  · have one := (hv.1 .one).2.2.2.1
    have two := (hv.1 .two).2.2.2.1
    simp only [TurnState.DrawBudget,entered,live,turn,↓reduceIte]
    omega
  · simpa [TurnState.DrawBudget,entered,live,point] using h

end InteractionUpkeepState
