import CounterInstruction

open Aeneas Aeneas.Std mtg_engine
namespace CounterBudget
open CounterScan CounterInstruction

def count (board : alloc.vec.Vec Permanent) : Nat :=
  (board.val.map (fun p => p.plus_one_counters.val)).sum

def total (g : Game) : Nat := count g.seats.val[0].board + count g.seats.val[1].board

def matchingObjects (g : Game) (id : U8) : Nat :=
  g.seats.val[0].board.val.countP (fun p => p.id == id) +
  g.seats.val[1].board.val.countP (fun p => p.id == id)

/-- The actual two-board instruction frame accounts for all persistent counters,
including an absent target or duplicate identities in an unconstrained input. -/
theorem exact_growth (g r : Game) (amount : U16) (id : U8)
    (changed : ModifiedGame g r amount id) :
    total r = total g + amount.val * matchingObjects g id := by
  obtain ⟨board0, board1, h0, h1, rfl⟩ := changed
  have sum0 := board_sum _ _ _ _ h0
  have sum1 := board_sum _ _ _ _ h1
  dsimp only [total, count, withBoard, CounterEffect.seatAt]
  simp [Array.set_val_eq, sum0, sum1, matchingObjects, Nat.mul_add,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A single-source budget is consumed by a counter-one resolution. The caller
must establish initialized fuel, source provenance and unique reachable IDs;
this theorem does not assume those composition obligations have been proved. -/
theorem consumes_one (g r : Game) (id : U8) (available limit : Nat)
    (changed : ModifiedGame g r 1#u16 id)
    (unique : matchingObjects g id ≤ 1) (fuel : 1 ≤ available)
    (budget : total g + available ≤ limit) :
    total r + (available - 1) ≤ limit := by
  have growth := exact_growth g r 1#u16 id changed
  change total r = total g + 1 * matchingObjects g id at growth
  omega

#print axioms exact_growth
#print axioms consumes_one
end CounterBudget
