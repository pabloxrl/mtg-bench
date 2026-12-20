import TurnState
import CombatState

namespace InteractionManaState
open TwoDeck DeploymentState

def tapSeat (s : Seat) (i : Nat) : Seat := {s with board := tap s.board [i]}

theorem seat_valid {deck s stacked} (h : seatValid deck s stacked) (i : Nat) :
    seatValid deck (tapSeat s i) stacked := by
  refine ⟨?_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,?_⟩
  · simpa [tapSeat,allCards] using h.1
  · simpa [tapSeat] using h.2.2.2.2.2.1
  · intro p hp
    change p ∈ tap s.board [i] at hp
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hp
    have bound : j < s.board.length := by simpa [tapSeat] using hj
    have old := h.2.2.2.2.2.2 s.board[j] (List.getElem_mem bound)
    rw [tap_get s.board [i] j bound] at he
    split at he <;> subst p <;> exact old

theorem nonland_stays (board : List Permanent) (i : Nat) (hi : i < board.length)
    (source : land board[i].card) (p : Permanent) (member : p ∈ board)
    (creature : ¬land p.card) : p ∈ tap board [i] := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp member
  have different : j ≠ i := by
    intro same
    subst j
    rw [he] at source
    exact creature source
  have hm := List.getElem_mem (l := tap board [i]) (n := j) (by simpa using hj)
  simpa [tap_get board [i] j hj,different,he] using hm

def activate (s : State) (i : Nat) (next : List Nat) : State :=
  {s with
    seats := fun p => if p = s.actor then tapSeat (s.seats p) i else s.seats p,
    mana := fun p => if p = s.actor then next else s.mana p,
    priorityPassed := false}

theorem valid {decks s} (h : Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (i : Nat) (next : List Nat) (hi : i < (s.seats s.actor).board.length)
    (source : land (s.seats s.actor).board[i].card) : Valid decks (activate s i next) := by
  have seats : ∀ p, seatValid (decks p) ((activate s i next).seats p)
      (((activate s i next).stack.filter (fun spell => spell.2 == p)).map Prod.fst) := by
    intro p
    by_cases same : p = s.actor
    · simpa [activate,same] using seat_valid (h.1 s.actor) i
    · simpa [activate,same] using h.1 p
  have ids : boardIds (activate s i next) = boardIds s := by
    cases a : s.actor <;> simp [activate,tapSeat,boardIds,a]
  have keep : ∀ player p, p ∈ (s.seats player).board → ¬land p.card →
      p ∈ ((activate s i next).seats player).board := by
    intro player p member creature
    by_cases same : player = s.actor
    · subst player
      simpa [activate,tapSeat] using nonland_stays _ i hi source p member creature
    · simpa [activate,same] using member
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨seats,by simpa only [ids] using h2,?_,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,h14,h15,h16,h17,?_,h19,h20,h21,?_,?_,?_⟩
  · change ∀ id ∈ boardIds (activate s i next), id < s.nextId
    rw [ids]
    exact h3
  · simp [activate,phase.1,phase.2.1]
  · simp [activate,phase.1]
  · simp [activate,phase.2.1]
  · simp [activate,phase.2.2]
  · intro c member
    obtain ⟨⟨a,ha,id,land,tapped,sick,power⟩,length,blocked,defenders,attack,block⟩ := h22 c member
    refine ⟨⟨a,keep _ a ha land,id,land,tapped,sick,power⟩,length,blocked,?_,attack,block⟩
    intro b hb
    obtain ⟨p,hp,id,land,tapped⟩ := defenders b hb
    exact ⟨p,keep _ p hp land,id,land,tapped⟩
  · intro damage point
    obtain ⟨c,hc,blocked,a,ha,id,eligible,remaining⟩ := h23 damage point
    have land := (h22 c hc).1
    obtain ⟨b,hb,hid,nonland,rest⟩ := land
    have eq : a = b := by
      have unique := CombatState.board_nodup (s := s) ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩ s.active
      exact List.inj_on_of_nodup_map unique ha hb (id.trans hid.symm)
    exact ⟨c,hc,blocked,a,keep _ a ha (eq ▸ nonland),id,eligible,remaining⟩
  · simpa only [activate,tapSeat,apply_ite,ite_self] using h24

theorem budget {s} (h : Budget s) (i : Nat) (next : List Nat) : Budget (activate s i next) := by
  cases a : s.actor <;> simpa [Budget,used,activate,tapSeat,a] using h

theorem clock {s} (h : LifeClock s) (i : Nat) (next : List Nat) : LifeClock (activate s i next) := by
  refine ⟨?_,h.2⟩
  intro p
  have bound := h.1 p
  simp only [activate,tapSeat,lifeCeiling,combatAllowance]
  split_ifs <;> exact bound

theorem draws {s} (h : TurnState.DrawBudget s) (i : Nat) (next : List Nat) : TurnState.DrawBudget (activate s i next) := by
  cases a : s.actor <;> simpa [TurnState.DrawBudget,activate,tapSeat,a] using h

end InteractionManaState
