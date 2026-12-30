import SharedTurnCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedOpeningCore

/-- Draft: any checked opening state, including London redraw/bottom actions,
establishes the combined expanded resource/type/clock invariant. -/
theorem core (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) :
    SharedTurnCore.Core (fun p => decks (OpeningTransition.actorFin p)) g := by
  let recipes : Player → cards.Deck := fun p => decks (OpeningTransition.actorFin p)
  have boards (i : Fin 2) : g.seats.val[i.val].board.val = [] := (h.seats i).board
  have b0 : g.seats.val[0].board.val = [] := boards 0
  have b1 : g.seats.val[1].board.val = [] := boards 1
  have inventory : SharedInventory.Conserved recipes g := by
    intro p
    have hs := h.seats (OpeningTransition.actorFin p)
    have seat : TwoDeck.atPlayer g.seats (TwoDeck.player p) =
        OpeningRound.get g.seats (OpeningTransition.actorFin p) := by cases p <;> rfl
    unfold SharedInventory.inventory
    rw [seat]
    simp only [SpellDestroy.seatInventory,hs.graveyard,hs.board,h.stack,
      ActivatedInventory.stackCards,List.filter_nil,List.map_nil,List.append_nil]
    exact hs.cards
  have ids : InteractionIdentity.Fresh g := by
    constructor <;> simp [InteractionIdentity.ids,b0,b1]
  have counter0 := (SharedRecipeResources.opening_seat _ _ _ _ (h.seats 0)).2
  have counter1 := (SharedRecipeResources.opening_seat _ _ _ _ (h.seats 1)).2
  have counters : CounterCapacity.used g + CounterCapacity.remaining g ≤ 16 := by
    simp only [CounterCapacity.used,CounterCapacity.remaining,b0,b1,h.stack,h.triggers_empty,
      List.map_nil,List.sum_nil,Nat.zero_add,Nat.add_zero]
    exact Nat.add_le_add counter0 counter1
  have token0 := SharedExactAllocation.opening_seat _ _ _ _ (h.seats 0)
  have token1 := SharedExactAllocation.opening_seat _ _ _ _ (h.seats 1)
  have tokens : g.next_id.val + TokenCapacity.remaining g ≤ SharedExactAllocation.limit recipes := by
    simp only [TokenCapacity.remaining,h.nextId,h.stack,h.triggers_empty,List.map_nil,List.sum_nil,
      Nat.zero_add,Nat.add_zero,SharedExactAllocation.limit,recipes,OpeningTransition.actorFin,OpeningTransition.actorIndex]
    exact Nat.add_le_add token0 token1
  have limit := SharedExactAllocation.limit_bound recipes
  have resources : SharedPostResources.Bundle g := ⟨ids,by unfold TokenCapacity.Budget; omega,
    by unfold CounterCapacity.Budget; omega⟩
  have event0 := EventCapacity.seat_opening _ _ _ _ (h.seats 0)
  have event1 := EventCapacity.seat_opening _ _ _ _ (h.seats 1)
  have events : EventCapacity.Budget g := by
    simp only [EventCapacity.Budget,EventCapacity.remaining,h.stack,h.triggers_empty,
      List.map_nil,List.sum_nil,alloc.vec.Vec.length,List.length_nil,Nat.add_zero]
    exact Nat.add_le_add event0 event1
  have board : SharedBoardRegistry.Registered g := by intro i p member; simp [boards i] at member
  have recipe : SharedRecipeResources.Budget g := ⟨by omega,counters⟩
  have pending : SharedTriggerRegistry.Pending g := by intro p member; simp [h.triggers_empty] at member
  have payloads : SharedPayload.Supported g.stack.val := by simp [SharedPayload.Supported,h.stack]
  have origins : TokenOriginFrames.Valid g := by intro i p member; simp [boards i] at member
  have stable : SharedStable.Stable g := by intro i p member; simp [boards i] at member
  have lands : SharedStable.LandsZero g := by intro i p member; simp [boards i] at member
  have typed : SharedBoardTypeFrames.Valid g := by intro i p member; simp [boards i] at member
  have exactBudget : SharedExactAllocation.Budget recipes g := ⟨tokens,counters⟩
  have exactState : SharedExactState.Core recipes g :=
    ⟨⟨⟨⟨⟨⟨inventory,resources,events,board⟩,recipe,SpellResource.opening decks g h⟩,
      pending,payloads⟩,origins⟩,stable,lands⟩,exactBudget⟩
  have mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0 := by
    have one := h.mana .one
    have two := h.mana .two
    change g.mana.val[0].amounts.val = List.replicate 6 0#u16 at one
    change g.mana.val[1].amounts.val = List.replicate 6 0#u16 at two
    intro i
    fin_cases i
    · simp [InteractionMana.amounts,one]
    · simp [InteractionMana.amounts,two]
  have spending := SharedPotential.reset recipes g inventory ids h.stack mana
  have life : SharedExactClock.WindowValid g := by
    intro p
    have initial : (AdvancedResolve.seatAt g p).life.val = 20 := by
      cases p
      · exact (h.seats 0).life
      · exact (h.seats 1).life
    rw [initial]
    unfold SharedExactClock.windowCeiling
    split <;> (try unfold SharedExactClock.ceiling) <;> omega
  exact ⟨⟨⟨exactState,spending⟩,SharedProtocol.opening decks g h,life⟩,typed,
    ActivatedDrawClock.opening decks g h⟩

open OpeningTransition

@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        SharedTurnCore.Core (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves h phase m legal)
  exact fun r result => ⟨result.1,result.2.1,core decks r.2 result.2.1⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        SharedTurnCore.Core (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves h phase index legal)
  exact fun r result => ⟨result.1,result.2.1,core decks r.2 result.2.1⟩

#print axioms declaration
#print axioms bottom
#print axioms core
end SharedOpeningCore
