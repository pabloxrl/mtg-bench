import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace TokenInventory

def physical (p : Permanent) : Bool := p.token.isNone

def count (board : List Permanent) : Nat := (board.filter physical).length

theorem prefix_succ (board : List Permanent) (n : Nat) (inside : n < board.length) :
    count (board.take (n+1)) = count (board.take n) + if physical board[n] then 1 else 0 := by
  unfold count
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem inside, Option.toList_some,
    List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- The actual invariant checker counts physical cards, not battlefield objects.
This holds for any representable board, without assuming the old 40-object cap. -/
@[step] theorem counts_cards (seat : Seat) :
    Seat.physical_board_count seat ⦃ r => r.val = count seat.board.val ⦄ := by
  have capacity := seat.board.property
  unfold Seat.physical_board_count Seat.physical_board_count_loop
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧ x.1.val = count (seat.board.val.take x.2.val))
  · rintro ⟨total, n⟩ ⟨hn, htotal⟩
    dsimp only at hn htotal
    have subtotal : total.val ≤ n.val := by
      rw [htotal]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    unfold Seat.physical_board_count_loop.body
    by_cases inside : n < alloc.vec.Vec.len seat.board
    · have hidx : n.val < seat.board.val.length := by scalar_tac
      simp only [inside, ↓reduceIte]
      step as ⟨p, hp⟩
      have hprefix :=  prefix_succ seat.board.val n.val hidx
      cases token : p.token
      all_goals simp only [token, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte, bind_ok]
      all_goals step
      all_goals try step
      all_goals simp_all [physical]
      all_goals scalar_tac
    · simp only [inside, ↓reduceIte, WP.spec_ok]
      have final : n.val = seat.board.length := by scalar_tac
      simpa [final] using htotal
  · simp [count]

/-- Appending tokens does not consume or manufacture physical cards. -/
theorem token_append (board : List Permanent) (p : Permanent)
    (token : p.token.isSome = true) : count (board ++ [p]) = count board := by
  cases ht : p.token <;> simp_all [count, physical]

#print axioms counts_cards
#print axioms token_append
end TokenInventory
