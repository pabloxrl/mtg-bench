import StateSpec

namespace DeploymentState
open TwoDeck

def tap (board : List Permanent) (ids : List Nat) : List Permanent :=
  board.mapIdx (fun i p => if i ∈ ids then {p with tapped := true} else p)

@[simp] theorem tap_length (board : List Permanent) (ids : List Nat) :
    (tap board ids).length = board.length := by simp [tap]

theorem tap_get (board : List Permanent) (ids : List Nat) (i : Nat) (hi : i < board.length) :
    (tap board ids)[i]'(by simpa using hi) = if i ∈ ids then {board[i] with tapped := true} else board[i] := by
  simp [tap]

@[simp] theorem tap_cards (board : List Permanent) (ids : List Nat) :
    (tap board ids).map (·.card) = board.map (·.card) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h2
    simp only [List.getElem_map, tap_get board ids i hi]
    split <;> rfl

@[simp] theorem tap_ids (board : List Permanent) (ids : List Nat) :
    (tap board ids).map (·.id) = board.map (·.id) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h2
    simp only [List.getElem_map, tap_get board ids i hi]
    split <;> rfl

def deploySeat (s : Seat) (i id : Nat) (ids : List Nat) : Seat :=
  { s with hand := s.hand.eraseIdx i, board := tap s.board ids ++
      [{ id := id, card := s.hand[i]!, tapped := false, sick := true, damage := 0 }] }

theorem deck_length (white : mtg_engine.cards.Deck) : (deck white).length = 40 := by cases white <;> decide +kernel

theorem deck_supported (white : mtg_engine.cards.Deck) : ∀ c ∈ deck white, c < 52 := by
  cases white <;> decide +kernel

theorem positive_toughness : ∀ c : Fin 34, land c.val ∨ 0 < toughness c.val := by
  intro c; fin_cases c <;> simp [land, toughness]

theorem seat_total {white s} (h : seatValid white s) :
    s.hand.length + s.library.length + s.graveyard.length + s.board.length = 40 := by
  have he := h.1.length_eq
  simpa [allCards, deck_length, Nat.add_assoc] using he

theorem seat_total_with_stack {white s stacked} (h : seatValid white s stacked) :
    s.hand.length + s.library.length + s.graveyard.length + s.board.length + stacked.length = 40 := by
  have he := h.1.length_eq
  simpa [allCards, deck_length, Nat.add_assoc] using he

theorem stack_partition (stack : List (Nat × Player)) :
    (stack.filter (fun spell => spell.2 == .one)).length +
      (stack.filter (fun spell => spell.2 == .two)).length = stack.length := by
  induction stack with
  | nil => simp
  | cons spell rest ih =>
    rcases spell with ⟨card, player⟩
    cases player <;> simp_all <;> omega

theorem stack_bound {decks s} (h : Valid decks s) : s.stack.length ≤ 80 := by
  have one := seat_total_with_stack (h.1 .one)
  have two := seat_total_with_stack (h.1 .two)
  have partition := stack_partition s.stack
  simp only [List.length_map] at one two
  omega

theorem hand_supported {white s stacked} (h : seatValid white s stacked) {c : Nat} (hc : c ∈ s.hand) : c < 52 := by
  apply deck_supported white c
  apply h.1.mem_iff.mp
  simp [allCards, hc]

theorem move_conserves (s : Seat) (i id : Nat) (ids : List Nat) (hi : i < s.hand.length) :
    (allCards (deploySeat s i id ids)).Perm (allCards s) := by
  have he : (s.hand[i]! :: s.hand.eraseIdx i).Perm s.hand := by
    simpa [hi] using List.getElem_cons_eraseIdx_perm hi
  simp only [deploySeat, allCards, List.map_append, tap_cards, List.map_cons, List.map_nil]
  have hp := he.append_right (s.library ++ s.graveyard ++ s.board.map (·.card))
  simp only [List.append_assoc] at hp ⊢
  apply List.Perm.trans _ hp
  simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
    (List.perm_append_comm :
      ((s.hand.eraseIdx i ++ s.library ++ s.graveyard ++ s.board.map (·.card)) ++ [s.hand[i]!]).Perm
        ([s.hand[i]!] ++ (s.hand.eraseIdx i ++ s.library ++ s.graveyard ++ s.board.map (·.card))))

theorem seat_preserved {white s} (h : seatValid white s) (i id : Nat) (ids : List Nat)
    (hi : i < s.hand.length) (hc : s.hand[i]! < 52)
    (hpos : land s.hand[i]! ∨ 0 < toughness s.hand[i]!) : seatValid white (deploySeat s i id ids) := by
  have ht := seat_total h
  refine ⟨by simpa only [List.append_nil] using (move_conserves s i id ids hi).trans (by simpa only [List.append_nil] using h.1), h.2.1, ?_, h.2.2.2.1,
    h.2.2.2.2.1, ?_, ?_⟩
  · simp only [deploySeat, List.length_eraseIdx_of_lt hi]; omega
  · simp only [deploySeat, List.length_append, tap_length, List.length_singleton]; omega
  · intro p hp
    simp only [deploySeat, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
      have hj' : j < s.board.length := by simpa using hj
      have ho := h.2.2.2.2.2.2 s.board[j] (List.getElem_mem hj')
      rw [tap_get s.board ids j hj'] at he
      split at he <;> subst p <;> exact ho
    · refine ⟨hc,by simp,?_⟩
      rcases hpos with hl | ht
      · exact Or.inl hl
      · exact Or.inr (by simpa [effectiveToughness] using (show (0 : Int) < (toughness s.hand[i]! : Int) by exact_mod_cast ht))

def used (s : State) : Nat :=
  (s.seats .one).board.length + (s.seats .one).graveyard.length +
  (s.seats .two).board.length + (s.seats .two).graveyard.length

/-- Every allocated ID belongs to a card on the board or in the graveyard.
    Discards can add graveyard cards that never had an ID, so this is an upper
    bound, deliberately not an equality. -/
def Budget (s : State) : Prop := s.nextId ≤ used s

def deploy (s : State) (i : Nat) (ids : List Nat) (land : Bool) : State :=
  { s with
    seats := fun p => if p = s.active then deploySeat (s.seats p) i s.nextId ids else s.seats p
    nextId := s.nextId + 1
    landPlayed := if land then true else s.landPlayed
    priorityPassed := false }

theorem capacity {decks s} (h : Valid decks s) (hb : Budget s)
    {i : Nat} (hi : i < (s.seats s.active).hand.length) : s.nextId < 80 := by
  have h1 := seat_total_with_stack (h.1 .one)
  have h2 := seat_total_with_stack (h.1 .two)
  unfold Budget used at hb
  cases ha : s.active <;> simp only [ha] at hi <;> omega

theorem budget_preserved (s : State) (i : Nat) (ids : List Nat) (land : Bool)
    (hb : Budget s) : Budget (deploy s i ids land) := by
  unfold Budget used deploy deploySeat at *
  cases ha : s.active <;> simp_all [tap_length] <;> omega

theorem deployment_ids (s : State) (i : Nat) (ids : List Nat) (land : Bool) :
    (boardIds (deploy s i ids land)).Perm (boardIds s ++ [s.nextId]) := by
  cases ha : s.active
  · simp [boardIds, deploy, deploySeat, ha, List.append_assoc]
    apply List.Perm.append_left
    simpa using (List.perm_append_comm :
      ([s.nextId] ++ (s.seats .two).board.map (·.id)).Perm
      ((s.seats .two).board.map (·.id) ++ [s.nextId]))
  · simp [boardIds, deploy, deploySeat, ha, List.append_assoc]

set_option maxHeartbeats 2000000 in
theorem valid_preserved {decks s} (h : Valid decks s) (hb : Budget s)
    (hp : s.phase = .main1 ∨ s.phase = .main2) (ho : s.outcome = none)
    (i : Nat) (ids : List Nat) (land : Bool) (hi : i < (s.seats s.active).hand.length)
    (empty : s.stack = []) (card : (s.seats s.active).hand[i]! < 52)
    (positive : TwoDeck.land (s.seats s.active).hand[i]! ∨ 0 < toughness (s.seats s.active).hand[i]!) :
    Valid decks (deploy s i ids land) := by
  have hcap := capacity h hb hi
  have hseats : ∀ p, seatValid (decks p) ((deploy s i ids land).seats p) := by
    intro p
    dsimp only [deploy]
    split_ifs with he
    · subst p; exact seat_preserved (by simpa [empty] using h.1 s.active) i s.nextId ids hi card positive
    · simpa [empty] using h.1 p
  have hids := deployment_ids s i ids land
  have hfresh : s.nextId ∉ boardIds s := by
    intro hm
    have hh := h.2.2.1 s.nextId hm
    omega
  have hnodup : (boardIds (deploy s i ids land)).Nodup := by
    apply hids.nodup_iff.mpr
    simpa using List.nodup_append.mpr ⟨h.2.1, by simp, by
      intro a ha b hb he
      simp only [List.mem_singleton] at hb
      have hae : a = s.nextId := he.trans hb
      exact hfresh (hae ▸ ha)⟩
  have hbound : ∀ id ∈ boardIds (deploy s i ids land), id < (deploy s i ids land).nextId := by
    intro id hm
    have hh := hids.mem_iff.mp hm
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with hh | rfl
    · have hlt := h.2.2.1 id hh; change id < s.nextId + 1; omega
    · change s.nextId < s.nextId + 1; omega
  have hlife : ∀ p, ((deploy s i ids land).seats p).life = (s.seats p).life := by
    intro p; simp [deploy, deploySeat]; split <;> rfl
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨?_, hnodup, hbound, by change s.nextId + 1 ≤ 80; omega,
    h5, h6, h7, h8, ?_, h10, h11, ?_, ?_, ?_, h15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rcases hp with hp | hp <;>
      simp_all [deploy, deploySeat, hlife, empty]

theorem clock_preserved (s : State) (i : Nat) (ids : List Nat) (land : Bool)
    (h : LifeClock s) : LifeClock (deploy s i ids land) := by
  refine ⟨?_,h.2⟩
  intro p
  have hp := h.1 p
  simp only [deploy, deploySeat, lifeCeiling, combatAllowance] at hp ⊢
  split_ifs <;> exact hp

end DeploymentState
