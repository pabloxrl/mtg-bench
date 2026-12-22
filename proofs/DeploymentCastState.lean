import DeploymentState

namespace DeploymentCastState
open TwoDeck DeploymentState

def castSeat (s : Seat) (i : Nat) : Seat := {s with hand := s.hand.eraseIdx i}

theorem conserves (s : Seat) (stacked : List Nat) (i : Nat) (hi : i < s.hand.length) :
    (allCards (castSeat s i) ++ (stacked ++ [s.hand[i]!])).Perm (allCards s ++ stacked) := by
  have removed : (s.hand[i]! :: s.hand.eraseIdx i).Perm s.hand := by
    simpa [hi] using List.getElem_cons_eraseIdx_perm hi
  have old := removed.append_right (s.library ++ s.graveyard ++ s.board.map (·.card) ++ stacked)
  simp only [castSeat, allCards, List.append_assoc] at *
  apply List.Perm.trans _ old
  simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
    (List.perm_append_comm :
      ((s.hand.eraseIdx i ++ s.library ++ s.graveyard ++ s.board.map (·.card) ++ stacked) ++ [s.hand[i]!]).Perm
        ([s.hand[i]!] ++ (s.hand.eraseIdx i ++ s.library ++ s.graveyard ++ s.board.map (·.card) ++ stacked)))

theorem seat_preserved {deck s stacked} (h : seatValid deck s stacked) (i : Nat)
    (hi : i < s.hand.length) : seatValid deck (castSeat s i) (stacked ++ [s.hand[i]!]) := by
  refine ⟨(conserves s stacked i hi).trans h.1, h.2.1, ?_, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  simp only [castSeat, List.length_eraseIdx_of_lt hi]
  have := h.2.2.1
  omega

def cast (s : State) (i : Nat) (targets : List Target) (next : List Nat) : State :=
  {s with
    seats := fun p => if p = s.actor then castSeat (s.seats p) i else s.seats p,
    stack := s.stack ++ [((s.seats s.actor).hand[i]!, s.actor)],
    stackTargets := s.stackTargets ++ [targets],
    stackAbilities := s.stackAbilities ++ [none],
    mana := fun p => if p = s.actor then next else s.mana p, priorityPassed := false}

set_option maxHeartbeats 2000000 in
theorem valid_preserved {decks s} (h : Valid decks s)
    (phase : s.phase = .main1 ∨ s.phase = .main2) (live : s.outcome = none)
    (i : Nat) (targets : List Target) (next : List Nat) (hi : i < (s.seats s.actor).hand.length)
    (card : (s.seats s.actor).hand[i]! < 52) (nonland : ¬land (s.seats s.actor).hand[i]!) :
    Valid decks (cast s i targets next) := by
  have seats : ∀ p, seatValid (decks p) ((cast s i targets next).seats p)
      (((cast s i targets next).stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
    intro p
    by_cases same : p = s.actor
    · subst p
      simpa [cast, List.filter_append] using seat_preserved (h.1 s.actor) i hi
    · simpa [cast, same, Ne.symm same, List.filter_append] using h.1 p
  have board : boardIds (cast s i targets next) = boardIds s := by
    cases a : s.actor <;> simp [cast, castSeat, boardIds, a]
  have life : ∀ p, ((cast s i targets next).seats p).life = (s.seats p).life := by
    intro p
    simp [cast, castSeat]
    split <;> rfl
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have combat : s.combat = [] := h19 (by rcases phase with hp | hp <;> simp [hp])
  refine ⟨seats, by simpa only [board] using h2, by change ∀ id ∈ boardIds (cast s i targets next), id < s.nextId; rw [board]; exact h3,
    h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,h14,h15,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rcases phase with phase | phase
  all_goals simp_all [cast, castSeat, phase, live, life]
  all_goals
    intro a b member
    rcases member with old | ⟨rfl,rfl⟩
    · exact h17 a b old
    · exact ⟨card,nonland⟩

/- Casting during any supported priority window preserves structural validity.
    Opening and cleanup decisions cannot be used as spell-casting windows. -/
set_option maxHeartbeats 2000000 in
theorem priority_valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (priority : s.priorityPoint.isSome = true ∨ s.phase = .main1 ∨ s.phase = .main2)
    (live : s.outcome = none)
    (i : Nat) (targets : List Target) (next : List Nat) (hi : i < (s.seats s.actor).hand.length)
    (card : (s.seats s.actor).hand[i]! < 52) (nonland : ¬land (s.seats s.actor).hand[i]!) :
    Valid decks (cast s i targets next) := by
  have seats : ∀ p, seatValid (decks p) ((cast s i targets next).seats p)
      (((cast s i targets next).stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
    intro p
    by_cases same : p = s.actor
    · subst p
      simpa [cast, List.filter_append] using seat_preserved (h.1 s.actor) i hi
    · simpa [cast, same, Ne.symm same, List.filter_append] using h.1 p
  have board : boardIds (cast s i targets next) = boardIds s := by
    cases a : s.actor <;> simp [cast, castSeat, boardIds, a]
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨seats, by simpa only [board] using h2, by change ∀ id ∈ boardIds (cast s i targets next), id < s.nextId; rw [board]; exact h3,
    h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,h14,h15,?_,?_,?_,h19,h20,h21,?_,?_,?_⟩
  · simp [cast,phase.1,phase.2.1]
  · simp [cast,phase.1]
  · simp [cast,phase.2.1]
  · rcases priority with window | first | second
    · have opened : s.priorityPoint ≠ none := by intro eq; simp [eq] at window
      simp [cast,opened]
    · simp [cast,first]
    · simp [cast,second]
  · intro spell member
    simp only [cast,List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact h17 spell old
    · exact ⟨card,nonland⟩
  · simp [cast,phase.2.2]
  · simpa only [cast,castSeat,apply_ite,ite_self] using h22
  · intro damage closed
    rcases priority with window | first | second
    · simp [show s.priorityPoint = none from closed] at window
    · simp_all [cast]
    · simp_all [cast]
  · simpa only [cast,castSeat,apply_ite,ite_self] using h24

theorem budget_preserved (s : State) (i : Nat) (targets : List Target) (next : List Nat) (h : Budget s) : Budget (cast s i targets next) := by
  cases a : s.actor <;> simpa [cast, castSeat, Budget, used, a] using h

theorem clock_preserved (s : State) (i : Nat) (targets : List Target) (next : List Nat) (h : LifeClock s) : LifeClock (cast s i targets next) := by
  refine ⟨?_,h.2⟩
  intro p
  have bound := h.1 p
  simp only [cast, castSeat, lifeCeiling, combatAllowance]
  split_ifs <;> exact bound

end DeploymentCastState
