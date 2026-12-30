import SharedExactState
import SharedControlFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactFrame

/-- The state core is independent of control-only changes. This frame does not
assert that arbitrary phase/priority changes themselves follow the game rules. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g)
    (seats : r.seats = g.seats) (stack : r.stack = g.stack)
    (nextId : r.next_id = g.next_id) (triggers : r.triggers = g.triggers) :
    SharedExactState.Core decks r := by
  have defined := SharedControlFrame.preserves decks g r before.toDefined seats stack nextId triggers
  have origins : TokenOriginFrames.Valid r := by
    simpa only [TokenOriginFrames.Valid,seats] using before.origins
  have stable : SharedStable.Stable r := by
    simpa only [SharedStable.Stable,seats] using before.stable
  have lands : SharedStable.LandsZero r := by
    simpa only [SharedStable.LandsZero,seats] using before.lands
  have exactBudget : SharedExactAllocation.Budget decks r := by
    simpa only [SharedExactAllocation.Budget,TokenCapacity.remaining,CounterCapacity.remaining,
      CounterCapacity.used,seats,stack,nextId,triggers] using before.exactBudget
  exact ⟨⟨⟨defined,origins⟩,stable,lands⟩,exactBudget⟩

#print axioms preserves
end SharedExactFrame
