import EventCreditRemoval
import SharedObjectBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedEventBounds

/-- Even simultaneous deaths across both boards fit the actual pending-vector
arithmetic. The event and object budgets are independent assumptions. -/
theorem capture_room (g : Game) (events : EventCapacity.Budget g)
    (fresh : InteractionIdentity.Fresh g) (tokens : TokenCapacity.Budget g) :
    g.triggers.pending.length + g.seats.val[0].board.length + g.seats.val[1].board.length < Usize.max := by
  have pending := EventCapacity.pending g events
  have objects := SharedObjectBounds.total g fresh tokens
  have big : 320 < Usize.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h,U32.max,U64.max,U32.numBits,U64.numBits]
  omega

#print axioms capture_room
end SharedEventBounds
