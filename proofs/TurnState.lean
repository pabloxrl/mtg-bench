import DeploymentState

namespace TurnState
open TwoDeck DeploymentState

/-- Each completed upkeep consumes a library card; an open upkeep has one pending draw.
    Opening has turn one and at most eighty library cards, even after mulligans. -/
def DrawBudget (s : State) : Prop :=
  (s.seats .one).library.length + (s.seats .two).library.length + s.turn ≤
    if s.outcome = none then 81 + (if s.priorityPoint = some .upkeep then 1 else 0) else 82

theorem live_turn_bound {s : State} (h : DrawBudget s) (ho : s.outcome = none) :
    s.turn < 83 := by
  simp only [DrawBudget, ho, ↓reduceIte] at h
  split_ifs at h <;> omega

def next (s : State) (seats : Player → Seat) : State :=
  {s with
    seats, active := other s.active, actor := other s.active,
    turn := s.turn + 1, phase := .main1, landPlayed := false,
    priorityPoint := some .upkeep, priorityActive := other s.active,
    priorityHolder := other s.active, priorityPassed := false}

theorem next_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .main2 ∨ s.phase = .cleanup) (ho : s.outcome = none)
    (empty : s.stack = []) (ht : s.turn < 83) (seats : Player → Seat)
    (hs : ∀ p, seatValid (decks p) (seats p))
    (hids : boardIds (next s seats) = boardIds s)
    (hlife : ∀ p, (seats p).life = (s.seats p).life) :
    Valid decks (next s seats) := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,closed,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hc : s.combat = [] := h16 (by rcases hp with hp | hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr hp))
  have hsettled := (h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])).1
  have halive : ∀ p, 0 < (seats p).life := by
    rw [ho] at h21
    intro p; rw [hlife]; exact h21 p
  refine ⟨?_, hids ▸ h2, ?_, h4, ?_, ?_, h7, ?_, ?_, h10, h11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [next,empty] using hs
  · intro id hm; exact h3 id (hids ▸ hm)
  · simp [next] <;> omega
  · simp [next] <;> omega
  · simp only [next]
    rw [h8]
    have hm : s.turn % 2 < 2 := Nat.mod_lt _ (by decide)
    split_ifs <;> simp_all [other] <;> omega
  all_goals simp_all [next]

/-- Cleanup expires temporary changes and clears damage; drawing moves the last
    library card into the hand and preserves the exact multiset. -/
def clear (p : Permanent) : Permanent :=
  {p with
    damage := 0, temporaryPower := 0, temporaryToughness := 0,
    temporaryGrants := ⟨false, false, false, false, false, false, false, false, false⟩}
def ready (p : Permanent) : Permanent := {p with tapped := false, sick := false}

theorem clear_seat {white s} (h : seatValid white s)
    (allowed : ∀ p ∈ s.board, land p.card ∨ 0 < toughness p.card) :
    seatValid white {s with board := s.board.map clear} := by
  have hc : (s.board.map clear).map Permanent.card = s.board.map Permanent.card := by simp [List.map_map,clear]
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,by simpa using h.2.2.2.2.2.1,?_⟩
  · simpa [allCards,hc] using h.1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hv := h.2.2.2.2.2.2 q hq
    refine ⟨hv.1,by simp [clear],?_⟩
    rcases allowed q hq with hl | ht
    · exact Or.inl hl
    · exact Or.inr (by simp only [clear,effectiveToughness]; omega)

theorem ready_seat {white s} (h : seatValid white s) :
    seatValid white {s with board := s.board.map ready} := by
  have hc : (s.board.map ready).map Permanent.card = s.board.map Permanent.card := by simp [List.map_map,ready]
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,by simpa using h.2.2.2.2.2.1,?_⟩
  · simpa [allCards,hc] using h.1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h.2.2.2.2.2.2 q hq

theorem draw_seat {white s} (h : seatValid white s) (lib : List Nat) (c : Nat)
    (hl : lib ++ [c] = s.library) :
    seatValid white {s with hand := s.hand ++ [c], library := lib} := by
  have hc : (allCards {s with hand := s.hand ++ [c], library := lib}).Perm (allCards s) := by
    simp only [allCards]
    rw [← hl]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := [c]) (l₂ := lib)).append_right (s.graveyard ++ s.board.map (·.card))
  have ht := seat_total h
  have hlen := congrArg List.length hl
  simp only [List.length_append,List.length_singleton] at hlen
  refine ⟨by simpa using hc.trans (by simpa using h.1),h.2.1,?_,?_,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · simp; omega
  · dsimp; omega

theorem restage_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .main2 ∨ s.phase = .cleanup) (ho : s.outcome = none)
    (point : s.priorityPoint = none) (holder : s.priorityHolder = s.active) (empty : s.stack = [])
    (q : Phase) (hq : q = .main2 ∨ q = .cleanup)
    (hh : q = .cleanup → 7 < (s.seats s.active).hand.length) :
    Valid decks {s with phase := q} := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,closed,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hc : s.combat = [] := h16 (by rcases hp with hp | hp; exact Or.inr (Or.inl hp); exact Or.inr (Or.inr hp))
  have hsettled := h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])
  have hactor : s.actor = s.active := by rcases hp with hp | hp <;> simpa [hp,point,holder] using hsettled.2
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,priority,?_,stacked,hh,?_,h17,h18,?_,?_,?_⟩
  all_goals rcases hq with rfl | rfl <;> simp_all

end TurnState
