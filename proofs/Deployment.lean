import Mana
import OpeningAPI

open Aeneas Aeneas.Std mtg_engine

namespace Deployment

/-- Only the tapped flag of selected positions changes. -/
def tapped (board : List Permanent) (payment : List Nat) : List Permanent :=
  board.mapIdx (fun i p => if i ∈ payment then { p with tapped := true } else p)

@[simp] theorem tapped_length (board : List Permanent) (payment : List Nat) :
    (tapped board payment).length = board.length := by simp [tapped]

@[simp] theorem tapped_nil (board : List Permanent) : tapped board [] = board := by
  apply List.ext_getElem <;> simp [tapped]

theorem tapped_get (board : List Permanent) (payment : List Nat) (i : Nat)
    (hi : i < board.length) :
    (tapped board payment)[i]'(by simpa using hi) =
      if i ∈ payment then { board[i] with tapped := true } else board[i] := by
  simp [tapped]

theorem tapped_push (board : List Permanent) (payment : List Nat) (i : Nat)
    (hi : i < board.length) :
    (tapped board payment).set i { (tapped board payment)[i]'(by simpa using hi) with tapped := true } =
      tapped board (payment ++ [i]) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    by_cases hj : j = i
    · subst j
      simp [List.getElem_set, tapped_get, hi]
      split <;> simp
    · have hlt : j < board.length := by simpa using h2
      simp [List.getElem_set, tapped_get, hlt, hj]

def tapSeat (s : Seat) (payment : List Nat) : Seat :=
  { s with board := alloc.vec.Vec.from (tapped s.board.val payment) (by simpa using s.board.property) }

theorem tapSeat_step (s : Seat) (prior : List Nat) (i : Usize)
    (hi : i.val < s.board.length) :
    let cur := tapSeat s prior
    let p := cur.board.val[i.val]'(by simpa [cur, tapSeat] using hi)
    { cur with board := cur.board.set i { p with tapped := true } } =
      tapSeat s (prior ++ [i.val]) := by
  dsimp only [tapSeat]
  congr 1
  apply (alloc.vec.Vec.eq_iff _ _).mpr
  simp only [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.from_val]
  exact tapped_push s.board.val prior i.val hi

@[step] theorem tap_payment_refines (s : Seat) (payment : Slice Usize)
    (hp : payment.length ≤ 6)
    (hi : ∀ i ∈ payment.val, i.val < s.board.length) :
    Seat.tap_payment s payment ⦃ r => r = tapSeat s (payment.val.map UScalar.val) ⦄ := by
  unfold Seat.tap_payment Seat.tap_payment_loop
  apply loop.spec_decr_nat
    (fun x => payment.length - x.2.val)
    (fun x => x.2.val ≤ payment.length ∧
      x.1 = tapSeat s ((payment.val.take x.2.val).map UScalar.val))
  · rintro ⟨cur, i⟩ ⟨hb, he⟩
    dsimp only at hb he
    unfold Seat.tap_payment_loop.body
    by_cases hlt : i < Slice.len payment
    · have hidx : i.val < payment.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step
      have hland : i2.val < s.board.length := by
        rw [i2_post]
        exact hi _ (List.getElem_mem _)
      have hcur : i2.val < cur.board.length := by simpa [he, tapSeat] using hland
      step
      step
      rw [index_mut_back_post]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      subst cur
      rw [p_post]
      rw [tapSeat_step s _ i2 hland]
      rw [i3_post, List.take_succ, List.getElem?_eq_getElem hidx]
      simp only [List.map_append, List.map_cons, List.map_nil, Option.toList_some, i2_post]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = payment.length := by scalar_tac
      simpa [hend] using he
  · simp [tapSeat]

end Deployment
