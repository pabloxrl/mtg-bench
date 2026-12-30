import SharedDefinedCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedControlFrame

/-- The shared resource/provenance core is independent of phase, priority,
combat allocation vectors and outcome. Control invariants track those fields
separately; this frame does not assert their validity. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedDefinedCore.Core decks g)
    (seats : r.seats = g.seats) (stack : r.stack = g.stack)
    (nextId : r.next_id = g.next_id) (triggers : r.triggers = g.triggers) :
    SharedDefinedCore.Core decks r := by
  have inventory : SharedInventory.Conserved decks r := by
    intro player
    simpa only [SharedInventory.inventory,seats,stack] using before.inventory player
  have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    simp only [InteractionIdentity.ids,seats]
  have tokens : TokenCapacity.remaining r = TokenCapacity.remaining g := by
    simp only [TokenCapacity.remaining,seats,stack,triggers]
  have counters : CounterCapacity.remaining r = CounterCapacity.remaining g := by
    simp only [CounterCapacity.remaining,seats,stack,triggers]
  have used : CounterCapacity.used r = CounterCapacity.used g := by
    simp only [CounterCapacity.used,seats]
  have events : EventCapacity.remaining r = EventCapacity.remaining g := by
    simp only [EventCapacity.remaining,seats,stack,triggers]
  refine ⟨⟨⟨inventory,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [ids,nextId] using before.resources.1.below
    · simpa only [ids] using before.resources.1.unique
    · simpa only [TokenCapacity.Budget,tokens,nextId] using before.resources.2.1
    · simpa only [CounterCapacity.Budget,used,counters] using before.resources.2.2
  · simpa only [EventCapacity.Budget,events] using before.events
  · simpa only [SharedBoardRegistry.Registered,seats] using before.board
  · simpa only [SharedRecipeResources.Budget,tokens,counters,used,nextId] using before.recipe
  · exact SpellResourceAllocation.seats_eq g r before.temporary seats
  · simpa only [SharedTriggerRegistry.Pending,triggers] using before.pending
  · rw [stack]; exact before.payloads

#print axioms preserves
end SharedControlFrame
