import DeploymentState

namespace CombatState
open TwoDeck DeploymentState

@[simp] theorem other_ne (p : Player) : other p ≠ p := by cases p <;> decide
@[simp] theorem other_other (p : Player) : other (other p) = p := by cases p <;> rfl

def attackTap (board : List Permanent) (ids : List Nat) : List Permanent :=
  board.mapIdx (fun i p => if i ∈ ids then {p with tapped := !(vigilance p.card || p.temporaryGrants.vigilance)} else p)

@[simp] theorem attackTap_length (board : List Permanent) (ids : List Nat) :
    (attackTap board ids).length = board.length := by simp [attackTap]

theorem attackTap_get (board : List Permanent) (ids : List Nat) (i : Nat) (hi : i < board.length) :
    (attackTap board ids)[i]'(by simpa using hi) =
      if i ∈ ids then {board[i] with tapped := !(vigilance board[i].card || board[i].temporaryGrants.vigilance)} else board[i] := by
  simp [attackTap]

@[simp] theorem attackTap_cards (board : List Permanent) (ids : List Nat) :
    (attackTap board ids).map (·.card) = board.map (·.card) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h2
    simp only [List.getElem_map, attackTap_get board ids i hi]
    split <;> rfl

@[simp] theorem attackTap_ids (board : List Permanent) (ids : List Nat) :
    (attackTap board ids).map (·.id) = board.map (·.id) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < board.length := by simpa using h2
    simp only [List.getElem_map, attackTap_get board ids i hi]
    split <;> rfl

def tapSeat (s : Seat) (i : Nat) : Seat := {s with board := attackTap s.board [i]}

def attack (s : State) (i : Nat) (a : Permanent) : State :=
  {s with seats := fun p => if p = s.active then tapSeat (s.seats p) i else s.seats p
          combat := s.combat ++ [⟨a.id, [], false, [], 0⟩]}

def Eligible (a : Permanent) : Prop := ¬land a.card ∧ a.tapped = false ∧ (a.sick = false ∨ (haste a.card || a.temporaryGrants.haste) = true)

theorem tapSeat_valid {white s stacked} (h : seatValid white s stacked) (i : Nat) :
    seatValid white (tapSeat s i) stacked := by
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, ?_⟩
  · simpa [tapSeat, allCards] using h.1
  · simpa [tapSeat] using h.2.2.2.2.2.1
  · intro p hp
    change p ∈ attackTap s.board [i] at hp
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < s.board.length := by simpa [tapSeat] using hj
    have ho := h.2.2.2.2.2.2 s.board[j] (List.getElem_mem hj')
    rw [attackTap_get s.board [i] j hj'] at he
    split at he <;> subst p <;> exact ho

theorem tapped_stays (board : List Permanent) (i : Nat) (a : Permanent)
    (ha : a ∈ board) (ht : a.tapped = !(vigilance a.card || a.temporaryGrants.vigilance)) : a ∈ attackTap board [i] := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ha
  have hlen : j < (attackTap board [i]).length := by simpa using hj
  have hm := List.getElem_mem hlen
  rw [attackTap_get board [i] j hj] at hm
  split at hm
  · have heq : {a with tapped := !(vigilance a.card || a.temporaryGrants.vigilance)} = a := by cases a; simp_all
    simpa only [he, heq] using hm
  · simpa [he] using hm

theorem tapped_selected (board : List Permanent) (i : Nat) (hi : i < board.length) :
    {board[i] with tapped := !(vigilance board[i].card || board[i].temporaryGrants.vigilance)} ∈ attackTap board [i] := by
  have hm := List.getElem_mem (l := attackTap board [i]) (n := i) (by simpa using hi)
  simpa [attackTap_get board [i] i hi] using hm

theorem board_nodup {decks s} (h : Valid decks s) (p : Player) :
    ((s.seats p).board.map Permanent.id).Nodup := by
  have hn := List.nodup_append.mp h.2.1
  cases p
  · exact hn.1
  · exact hn.2.1

theorem id_unique {decks s} (h : Valid decks s) (p : Player) (a b : Permanent)
    (ha : a ∈ (s.seats p).board) (hb : b ∈ (s.seats p).board) (hid : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map (board_nodup h p) ha hb hid

abbrev Entry (s : State) (c : Combat) : Prop :=
    (∃ a ∈ (s.seats s.active).board, a.id = c.attacker ∧ ¬land a.card ∧
      a.tapped = !(vigilance a.card || a.temporaryGrants.vigilance) ∧ (a.sick = false ∨ (haste a.card || a.temporaryGrants.haste) = true) ∧ c.assignedPlayer + c.assigned.sum ≤ combatPower a) ∧
    c.assigned.length = c.blockers.length ∧
    (c.blockers ≠ [] → c.blocked = true) ∧
    (∀ id ∈ c.blockers, ∃ b ∈ (s.seats (other s.active)).board,
      b.id = id ∧ ¬land b.card ∧ b.tapped = false) ∧
    (s.phase = .attack → c.blockers = [] ∧ c.blocked = false ∧ c.assignedPlayer = 0) ∧
    (s.phase = .block → c.assignedPlayer + c.assigned.sum = 0)

set_option maxHeartbeats 2000000 in
theorem attack_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .attack) (ho : s.outcome = none)
    (i : Nat) (a : Permanent) (hi : i < (s.seats s.active).board.length)
    (ha : (s.seats s.active).board[i] = a) (he : Eligible a)
    (hfresh : a.id ∉ s.combat.map Combat.attacker) :
    Valid decks (attack s i a) := by
  have ham : a ∈ (s.seats s.active).board := ha ▸ List.getElem_mem hi
  have hseats : ∀ p, seatValid (decks p) ((attack s i a).seats p)
      ((s.stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
    intro p
    simp only [attack]
    split_ifs
    · exact tapSeat_valid (h.1 p) i
    · exact h.1 p
  have hids : boardIds (attack s i a) = boardIds s := by
    cases hs : s.active <;> simp [attack, boardIds, tapSeat, hs]
  have hlife : ∀ p, ((attack s i a).seats p).life = (s.seats p).life := by
    intro p; simp [attack, tapSeat]; split <;> rfl
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hentries : ∀ c ∈ (attack s i a).combat, Entry (attack s i a) c := by
    intro c hc
    simp only [attack, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨⟨b, hb, hid, hland, ht, hsick, hsum⟩, hlen, hblocked, hblocks, hattack, hblock⟩ := h19 c hc
      refine ⟨⟨b, ?_, hid, hland, ht, hsick, hsum⟩, hlen, hblocked, ?_, hattack, hblock⟩
      · simpa [attack, tapSeat] using tapped_stays (s.seats s.active).board i b hb ht
      · simpa [attack] using hblocks
    · refine ⟨⟨{a with tapped := !(vigilance a.card || a.temporaryGrants.vigilance)}, ?_, rfl, he.1, rfl, he.2.2, by simp⟩, by simp,
        by simp, by simp, by simp, ?_⟩
      · simpa [attack, tapSeat, ha] using tapped_selected (s.seats s.active).board i hi
      · simp [attack, hp]
  have hnodup : ((attack s i a).combat.map Combat.attacker).Nodup := by
    simp only [attack, List.map_append, List.map_cons, List.map_nil]
    apply List.nodup_append.mpr
    refine ⟨h17, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    apply hfresh
    simpa only [hxy.trans hy] using hx
  refine ⟨hseats, by simpa only [hids] using h2, by change ∀ id ∈ boardIds (attack s i a), id < s.nextId; rw [hids]; exact h3,
    h4,h5,h6,h7,h8, ?_,h10,h11, ?_, ?_, ?_, priority, empty, stacked, ?_, ?_, hnodup, ?_, hentries, ?_, ?_⟩
  all_goals simp_all [attack, hp, ho, hlife, Eligible]

theorem attack_budget (s : State) (i : Nat) (a : Permanent) (h : Budget s) :
    Budget (attack s i a) := by
  unfold Budget used at *
  cases hs : s.active <;> simpa [attack, tapSeat, hs] using h

theorem entries {decks s} (h : Valid decks s) : ∀ c ∈ s.combat, Entry s c := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_⟩
  exact hc

theorem combat_length {decks s} (h : Valid decks s) :
    s.combat.length ≤ (s.seats s.active).board.length := by
  have hn : (s.combat.map Combat.attacker).Nodup := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_,_⟩; exact hn
  have hs : s.combat.map Combat.attacker ⊆ (s.seats s.active).board.map Permanent.id := by
    intro id hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, hid, _⟩ := (entries h c hc).1
    exact List.mem_map.mpr ⟨a, ha, hid⟩
  simpa only [List.length_map] using hn.length_le_of_subset hs

theorem blockers_length {decks s} (h : Valid decks s) (c : Combat) (hc : c ∈ s.combat) :
    c.blockers.length ≤ (s.seats (other s.active)).board.length := by
  have hn : (s.combat.flatMap Combat.blockers).Nodup := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩; exact hn
  have hcn := (List.nodup_flatMap.mp hn).1 c hc
  have hs : c.blockers ⊆ (s.seats (other s.active)).board.map Permanent.id := by
    intro id hm
    obtain ⟨b, hb, hid, _⟩ := (entries h c hc).2.2.2.1 id hm
    exact List.mem_map.mpr ⟨b, hb, hid⟩
  simpa only [List.length_map] using hcn.length_le_of_subset hs

/-- Completing declarations opens AP priority before blockers, including when
    no attackers were declared. -/
def finishAttacks (s : State) : State :=
  {s with actor := s.active, priorityPoint := some .afterAttackers,
          priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

set_option maxHeartbeats 2000000 in
theorem finish_attacks_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .attack) (ho : s.outcome = none) : Valid decks (finishAttacks s) := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,stacked,?_,?_,h17,h18,h19,?_,?_⟩
  all_goals simp_all [finishAttacks, hp, ho]

theorem finish_attacks_budget (s : State) (h : Budget s) : Budget (finishAttacks s) := h

/-- Completing blocker declarations exposes priority before damage initialization. -/
def finishBlocks (s : State) : State :=
  {s with actor := s.active, priorityPoint := some .afterBlockers,
          priorityActive := s.active, priorityHolder := s.active, priorityPassed := false}

set_option maxHeartbeats 2000000 in
theorem finish_blocks_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .block) (ho : s.outcome = none) : Valid decks (finishBlocks s) := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,stacked,?_,?_,h17,h18,h19,?_,?_⟩
  all_goals simp_all [finishBlocks, hp, ho]

theorem finish_blocks_budget (s : State) (h : Budget s) : Budget (finishBlocks s) := h

theorem tap_single (board : List Permanent) (i : Nat) (a : Permanent)
    (ha : board[i]? = some a) : attackTap board [i] = board.set i {a with tapped := !(vigilance a.card || a.temporaryGrants.vigilance)} := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp ha
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < board.length := by simpa using hj1
    rw [attackTap_get board [i] j hj]
    by_cases hji : j = i
    · subst j; simp [he]
    · simp [hji, Ne.symm hji]

theorem attack_clock (s : State) (i : Nat) (a : Permanent) (h : LifeClock s) :
    LifeClock (attack s i a) := by
  refine ⟨?_, h.2⟩
  intro p
  have hp := h.1 p
  simp only [attack, lifeCeiling, combatAllowance, tapSeat]
  split_ifs <;> exact hp

theorem finish_attacks_clock (s : State) (hp : s.phase = .attack)
    (point : s.priorityPoint = none) (h : LifeClock s) :
    LifeClock (finishAttacks s) := by
  refine ⟨?_, h.2⟩
  intro p
  simpa [finishAttacks, lifeCeiling, combatAllowance, hp, point] using h.1 p

theorem finish_blocks_clock (s : State) (hp : s.phase = .block)
    (point : s.priorityPoint = none) (h : LifeClock s) :
    LifeClock (finishBlocks s) := by
  refine ⟨?_, h.2⟩
  intro p
  simpa [finishBlocks, lifeCeiling, combatAllowance, hp, point] using h.1 p

end CombatState
