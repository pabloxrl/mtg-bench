import CombatState

namespace CombatState
open TwoDeck DeploymentState

def finish (s : State) (seats : Player → Seat) : State :=
  {s with
    seats
    actor := s.active
    phase := .main2
    combat := []
    firstDamageStep := false
    earlyParticipants := []
    outcome := if (seats (other s.active)).life = 0 then some (s.active,.life) else none}

theorem finish_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .block ∨ s.phase = .damage) (ho : s.outcome = none)
    (seats : Player → Seat) (hs : ∀ p, seatValid (decks p) (seats p))
    (hi : (boardIds (finish s seats)).Sublist (boardIds s))
    (hlife : (s.seats s.active).life ≤ (seats s.active).life) :
    Valid decks (finish s seats) := by
  have hn := hi.nodup h.2.1
  have hib : ∀ id ∈ boardIds (finish s seats), id < s.nextId := by
    intro id hm
    exact h.2.2.1 id (hi.subset hm)
  have halive : 0 < (s.seats s.active).life := by
    have he := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [ho] at he
    exact he s.active
  have hout : match (finish s seats).outcome with
    | none => ∀ p, 0 < ((finish s seats).seats p).life
    | some (winner, .life) => winner = (finish s seats).active ∧ (finish s seats).phase = .main2 ∧
        ((finish s seats).seats (other winner)).life = 0 ∧ 0 < ((finish s seats).seats winner).life
    | some (winner, .emptyLibrary) => other winner = (finish s seats).active ∧ (finish s seats).phase = .main1 ∧
        ((finish s seats).seats (other winner)).library = [] ∧ ∀ p, 0 < ((finish s seats).seats p).life
    | some (winner, .concession) => winner = other (finish s seats).actor ∧ ∀ p, 0 < ((finish s seats).seats p).life := by
    unfold finish
    split_ifs with hz
    · exact ⟨rfl,rfl,hz,lt_of_lt_of_le halive hlife⟩
    · intro p
      have hpCases : p = s.active ∨ p = other s.active := by cases p <;> cases s.active <;> simp [other]
      rcases hpCases with he | he
      · rw [he]
        exact lt_of_lt_of_le halive hlife
      · rw [he]
        exact Nat.pos_of_ne_zero hz
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩
  have hsettled := (h14 (by rcases hp with hp | hp <;> simp [hp])
    (by rcases hp with hp | hp <;> simp [hp])).1
  refine ⟨hs,hn,hib,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,?_,?_,?_,?_,?_,?_,hout⟩
  all_goals simp [finish,hsettled]

end CombatState
