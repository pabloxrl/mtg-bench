import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedDrawFrame

/-- Drawing moves a physical card between hand and library. It does not spend
its latent token/counter/event credits or change any battlefield object. -/
structure Zones (g r : Game) : Prop where
  cards : ∀ i : Fin 2, (r.seats.val[i.val].hand.val ++ r.seats.val[i.val].library.val).Perm
    (g.seats.val[i.val].hand.val ++ g.seats.val[i.val].library.val)
  boards : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board
  graves : ∀ i : Fin 2, r.seats.val[i.val].graveyard = g.seats.val[i.val].graveyard
  stack : r.stack = g.stack
  nextId : r.next_id = g.next_id
  triggers : r.triggers = g.triggers

theorem weighted (g r : Game) (frame : Zones g r) (weight : cards.Card → Nat) (i : Fin 2) :
    (r.seats.val[i.val].hand.val.map weight).sum + (r.seats.val[i.val].library.val.map weight).sum =
    (g.seats.val[i.val].hand.val.map weight).sum + (g.seats.val[i.val].library.val.map weight).sum := by
  simpa only [List.map_append,List.sum_append] using ((frame.cards i).map weight).sum_eq

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g) (frame : Zones g r) :
    SharedExactState.Core decks r := by
  have boards := frame.boards
  have graves := frame.graves
  have b0 : r.seats.val[0].board = g.seats.val[0].board := boards 0
  have b1 : r.seats.val[1].board = g.seats.val[1].board := boards 1
  have g0 : r.seats.val[0].graveyard = g.seats.val[0].graveyard := graves 0
  have g1 : r.seats.val[1].graveyard = g.seats.val[1].graveyard := graves 1
  have weights (weight : cards.Card → Nat) (i : Nat) (hi : i < 2) :
      ((r.seats.val[i]'(by scalar_tac)).hand.val.map weight).sum + ((r.seats.val[i]'(by scalar_tac)).library.val.map weight).sum =
      ((g.seats.val[i]'(by scalar_tac)).hand.val.map weight).sum + ((g.seats.val[i]'(by scalar_tac)).library.val.map weight).sum := weighted g r frame weight ⟨i,hi⟩
  have inventory : SharedInventory.Conserved decks r := by
    have same := SharedInventory.seats_conserve g r frame.stack (by
      intro p
      have seat := (frame.cards (OpeningTransition.actorFin p)).append_right
        (g.seats.val[(OpeningTransition.actorFin p).val].graveyard.val ++
          (g.seats.val[(OpeningTransition.actorFin p).val].board.val.filter (fun p => p.token.isNone)).map Permanent.card)
      cases p <;> simpa [SpellDestroy.seatInventory,TwoDeck.atPlayer,TwoDeck.player,
        OpeningTransition.actorFin,OpeningTransition.actorIndex,b0,b1,g0,g1,List.append_assoc] using seat)
    exact fun p => (same p).trans (before.inventory p)
  have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    simp [InteractionIdentity.ids,Array.index_usize,b0,b1]
  have tokens : TokenCapacity.remaining r = TokenCapacity.remaining g := by
    simp only [TokenCapacity.remaining,TokenCapacity.seat,b0,b1,frame.stack,frame.triggers,
      weights TokenCapacity.card 0 (by decide),weights TokenCapacity.card 1 (by decide)]
  have counters : CounterCapacity.remaining r = CounterCapacity.remaining g := by
    simp only [CounterCapacity.remaining,CounterCapacity.seat,b0,b1,frame.stack,frame.triggers,
      weights CounterCapacity.card 0 (by decide),weights CounterCapacity.card 1 (by decide)]
  have used : CounterCapacity.used r = CounterCapacity.used g := by
    simp only [CounterCapacity.used,b0,b1]
  have events : EventCapacity.remaining r = EventCapacity.remaining g := by
    simp only [EventCapacity.remaining,EventCapacity.seat,b0,b1,frame.stack,frame.triggers,
      weights EventCapacity.card 0 (by decide),weights EventCapacity.card 1 (by decide)]
  have temporary : SpellResource.Budget r := by
    have objects : SpellResource.objects r = SpellResource.objects g := by
      simp only [SpellResource.objects,b0,b1]
    have credit : SpellResource.graveCredit r = SpellResource.graveCredit g := by
      simp only [SpellResource.graveCredit,g0,g1]
    exact ⟨by simpa only [objects] using before.temporary.nonnegative,
      by simpa only [SpellResource.power,objects,credit] using before.temporary.power,
      by simpa only [SpellResource.toughness,objects,credit] using before.temporary.toughness⟩
  refine ⟨⟨⟨⟨⟨⟨inventory,?_,?_,?_⟩,?_,temporary⟩,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [ids,frame.nextId] using before.resources.1.below
    · simpa only [ids] using before.resources.1.unique
    · simpa only [TokenCapacity.Budget,tokens,frame.nextId] using before.resources.2.1
    · simpa only [CounterCapacity.Budget,used,counters] using before.resources.2.2
  · simpa only [EventCapacity.Budget,events] using before.events
  · intro i p member; rw [boards] at member; exact before.board i p member
  · simpa only [SharedRecipeResources.Budget,tokens,counters,used,frame.nextId] using before.recipe
  · simpa only [SharedTriggerRegistry.Pending,frame.triggers] using before.pending
  · rw [frame.stack]; exact before.payloads
  · intro i p member; rw [boards] at member; exact before.origins i p member
  · intro i p member; rw [boards] at member; exact before.stable i p member
  · intro i p member; rw [boards] at member; exact before.lands i p member
  · simpa only [SharedExactAllocation.Budget,tokens,counters,used,frame.nextId] using before.exactBudget

#print axioms preserves
end SharedDrawFrame
