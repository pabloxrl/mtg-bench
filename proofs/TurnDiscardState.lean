import TurnState

namespace TurnDiscardState
open TwoDeck DeploymentState

def discardSeat (s : Seat) (i : Nat) : Seat :=
  {s with hand := s.hand.eraseIdx i, graveyard := s.graveyard ++ [s.hand[i]!]}

theorem seat_valid {white s} (h : seatValid white s) (i : Nat) (hi : i < s.hand.length) :
    seatValid white (discardSeat s i) := by
  have ht := seat_total h
  have he : (s.hand[i]! :: s.hand.eraseIdx i).Perm s.hand := by
    simpa [hi] using List.getElem_cons_eraseIdx_perm hi
  have hc : (allCards (discardSeat s i)).Perm (allCards s) := by
    have hp := he.append_right (s.library ++ s.graveyard ++ s.board.map (·.card))
    simp only [discardSeat,allCards,List.append_assoc] at hp ⊢
    apply List.Perm.trans _ hp
    have hx := (List.perm_append_comm (l₁ := s.hand.eraseIdx i ++ s.library ++ s.graveyard) (l₂ := [s.hand[i]!])).append_right (s.board.map (·.card))
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hx
  refine ⟨by simpa using hc.trans (by simpa using h.1),h.2.1,?_,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · simp only [discardSeat,List.length_eraseIdx_of_lt hi]; omega
  · simp only [discardSeat,List.length_append,List.length_singleton]; omega

def discard (s : State) (i : Nat) : State :=
  {s with
    seats := fun p => if p = s.actor then discardSeat (s.seats p) i else s.seats p
    phase := .main2}

theorem valid {decks s} (h : Valid decks s) (hp : s.phase = .cleanup)
    (point : s.priorityPoint = none) (holder : s.priorityHolder = s.active)
    (ho : s.outcome = none) (i : Nat) (hi : i < (s.seats s.actor).hand.length) :
    Valid decks (discard s i) := by
  have empty : s.stack = [] := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨by simp [hp],by simp [hp],point⟩
  have hs : ∀ p, seatValid (decks p) ((discard s i).seats p) := by
    intro p
    simp only [discard]
    split
    · rename_i he; subst p; exact seat_valid (by simpa [empty] using h.1 s.actor) i hi
    · simpa [empty] using h.1 p
  have hids : boardIds (discard s i) = boardIds s := by
    simp [boardIds,discard,discardSeat]; split <;> split <;> rfl
  have hlife : ∀ p, ((discard s i).seats p).life = (s.seats p).life := by
    intro p; simp [discard,discardSeat]; split <;> rfl
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,closed,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hc := h16 (Or.inr (Or.inr hp))
  have hsettled := h14 (by simp [hp]) (by simp [hp])
  have hactor : s.actor = s.active := by simpa [hp,point] using hsettled.2
  refine ⟨by simpa [discard,empty] using hs,hids ▸ h2,?_,h4,h5,h6,h7,h8,by simp [discard],h10,h11,
    by simp [discard],by simp [discard],?_,priority,?_,stacked,by simp [discard],?_,h17,h18,?_,by simp [discard],?_⟩
  · intro id hm; exact h3 id (hids ▸ hm)
  · simp [discard,hsettled.1,hactor,holder]
  · simp [discard,empty]
  · simp [discard,hc]
  · simp [discard,hc]
  · simp only [discard,ho] at h21 ⊢
    intro p; split <;> exact h21 p

end TurnDiscardState
