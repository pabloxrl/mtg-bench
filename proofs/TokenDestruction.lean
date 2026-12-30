import TokenAllocation
import Mana
open Aeneas Aeneas.Std mtg_engine
namespace TokenDestruction

/-- A matching token disappears from the survivor buffer without depositing its
origin card or capturing that origin's death ability. The board replacement is
performed by the enclosing destruction loop. -/
@[step] theorem matching_step (g : Game) (id : U8) (seat n : Usize)
    (controller : Player) (survivors : alloc.vec.Vec Permanent)
    (hi : seat.val < 2)
    (hn : n.val < (g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board.length)
    (hit : ((g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board.val[n.val]'hn).id = id)
    (token : ((g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board.val[n.val]'hn).token.isSome = true) :
    spells.Game.destroy_target_loop0_loop0.body id seat controller g survivors n
      ⦃ r => ∃ next : Usize, next.val = n.val + 1 ∧
        r = .cont (g, survivors, next) ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0.body
  step as ⟨s, hs⟩
  subst s
  have inside : n < alloc.vec.Vec.len (g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board := by scalar_tac
  simp only [inside, ↓reduceIte]
  step as ⟨p, hp⟩
  rw [Mana.clone_permanent]
  simp only [bind_ok, hp, hit, ↓reduceIte]
  cases ht : ((g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board.val[n.val]'hn).token
  · simp [ht] at token
  · simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte]
    have capacity := (g.seats.val[seat.val]'(by rw [Array.property]; exact hi)).board.property
    step
    simp_all

#print axioms matching_step
end TokenDestruction
