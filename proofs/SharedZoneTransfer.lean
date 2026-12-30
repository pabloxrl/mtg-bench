import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedZoneTransfer

/-- A nonallocating zone transfer retains physical cards and board objects,
may consume latent credits, and may add spent temporary-effect grave credit. -/
structure Frame (g r : Game) : Prop where
  cards : ∀ p, (SpellDestroy.seatInventory (TwoDeck.atPlayer r.seats (TwoDeck.player p))).Perm
    (SpellDestroy.seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player p)))
  weighted : ∀ (weight : mtg_engine.cards.Card → Nat) (i : Fin 2),
    (r.seats.val[i.val].hand.val.map weight).sum + (r.seats.val[i.val].library.val.map weight).sum ≤
    (g.seats.val[i.val].hand.val.map weight).sum + (g.seats.val[i.val].library.val.map weight).sum
  boards : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board
  graveCredit : SpellResource.graveCredit g ≤ SpellResource.graveCredit r
  stack : r.stack = g.stack
  nextId : r.next_id = g.next_id
  triggers : r.triggers = g.triggers

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g) (frame : Frame g r) :
    SharedExactState.Core decks r := by
  have boards := frame.boards
  have b0 : r.seats.val[0].board = g.seats.val[0].board := boards 0
  have b1 : r.seats.val[1].board = g.seats.val[1].board := boards 1
  have inventory : SharedInventory.Conserved decks r := fun p =>
    (SharedInventory.seats_conserve g r frame.stack frame.cards p).trans (before.inventory p)
  have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    simp [InteractionIdentity.ids,Array.index_usize,b0,b1]
  have tokens : TokenCapacity.remaining r ≤ TokenCapacity.remaining g := by
    have zero := frame.weighted TokenCapacity.card 0
    have one := frame.weighted TokenCapacity.card 1
    simp only [Fin.val_zero,Fin.val_one] at zero one
    simp only [TokenCapacity.remaining,TokenCapacity.seat,b0,b1,frame.stack,frame.triggers]
    omega
  have counters : CounterCapacity.remaining r ≤ CounterCapacity.remaining g := by
    have zero := frame.weighted CounterCapacity.card 0
    have one := frame.weighted CounterCapacity.card 1
    simp only [Fin.val_zero,Fin.val_one] at zero one
    simp only [CounterCapacity.remaining,CounterCapacity.seat,b0,b1,frame.stack,frame.triggers]
    omega
  have used : CounterCapacity.used r = CounterCapacity.used g := by
    simp only [CounterCapacity.used,b0,b1]
  have events : EventCapacity.remaining r ≤ EventCapacity.remaining g := by
    have zero := frame.weighted EventCapacity.card 0
    have one := frame.weighted EventCapacity.card 1
    simp only [Fin.val_zero,Fin.val_one] at zero one
    simp only [EventCapacity.remaining,EventCapacity.seat,b0,b1,frame.stack,frame.triggers]
    omega
  have temporary : SpellResource.Budget r := by
    have objects : SpellResource.objects r = SpellResource.objects g := by
      simp only [SpellResource.objects,b0,b1]
    exact ⟨by simpa only [objects] using before.temporary.nonnegative,
      le_trans (by simpa only [SpellResource.power,objects] using before.temporary.power) (Int.ofNat_le.mpr frame.graveCredit),
      le_trans (by simpa only [SpellResource.toughness,objects] using before.temporary.toughness) (Int.ofNat_le.mpr frame.graveCredit)⟩
  refine ⟨⟨⟨⟨⟨⟨inventory,?_,?_,?_⟩,?_,temporary⟩,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [ids,frame.nextId] using before.resources.1.below
    · simpa only [ids] using before.resources.1.unique
    · have old := before.resources.2.1
      unfold TokenCapacity.Budget at old ⊢
      rw [frame.nextId]; omega
    · have old := before.resources.2.2
      unfold CounterCapacity.Budget at old ⊢
      rw [used]; omega
  · have old := before.events
    unfold EventCapacity.Budget at old ⊢
    omega
  · intro i p member; rw [boards] at member; exact before.board i p member
  · have old := before.recipe
    unfold SharedRecipeResources.Budget at old ⊢
    rw [frame.nextId,used]; constructor <;> omega
  · simpa only [SharedTriggerRegistry.Pending,frame.triggers] using before.pending
  · rw [frame.stack]; exact before.payloads
  · intro i p member; rw [boards] at member; exact before.origins i p member
  · intro i p member; rw [boards] at member; exact before.stable i p member
  · intro i p member; rw [boards] at member; exact before.lands i p member
  · have old := before.exactBudget
    unfold SharedExactAllocation.Budget at old ⊢
    rw [frame.nextId,used]; constructor <;> omega

#print axioms preserves
end SharedZoneTransfer
