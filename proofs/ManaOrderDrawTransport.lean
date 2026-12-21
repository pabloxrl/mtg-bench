import ManaOrderCleanup
import SpellDraw

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderDrawTransport
open ManaOrderCleanup

/-- Drawing the same quantity transports exact hand/library order and deck-out,
    while retaining every source-color budget. -/
theorem seats {s t a b : Seat} {fa fb : Bool} {attempts : Nat} (same : Seats s t)
    (left : SpellDraw.DrawState s a fa attempts) (right : SpellDraw.DrawState t b fb attempts) :
    Seats a b ∧ fa = fb := by
  have ordered := SpellDraw.ordered_unique same.library same.hand left right
  refine ⟨{
    life := left.2.2.2.1.trans (same.life.trans right.2.2.2.1.symm),
    hand := ordered.2.1,library := ordered.1,
    graveyard := left.2.2.2.2.1.trans (same.graveyard.trans right.2.2.2.2.1.symm),
    board := ?_,colors := ?_},ordered.2.2⟩
  · rw [left.2.2.2.2.2.1,right.2.2.2.2.2.1]
    exact same.board
  · rw [left.2.2.2.2.2.1,right.2.2.2.2.2.1]
    exact same.colors

end ManaOrderDrawTransport
