import SharedCleanupStable
import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupCore

/-- Cleanup retains physical and lifetime resource accounting while expiring
positive temporary characteristics. Battlefield-type preservation is explicit. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedExactState.Core decks g) (typed : SharedBoardTypeFrames.Valid g)
    (effect : InteractionCleanup.Effect g r) :
    SharedExactState.Core decks r ∧ SharedBoardTypeFrames.Valid r := by
  obtain ⟨stack,triggers,nextId,zones⟩ := SharedCleanupFrames.zones g r effect
  have mapped {α : Type} (f : Permanent → α)
      (clear : ∀ p, f (TurnSeats.cleared p) = f p)
      (ready : ∀ p, f (TurnSeats.ready p) = f p) := SharedCleanupFrames.mapped g r effect f clear ready
  have physical : ∀ i : Fin 2, SpellDestroy.seatInventory r.seats.val[i.val] =
      SpellDestroy.seatInventory g.seats.val[i.val] := by
    intro i
    have same := mapped (fun q => (q.token.isNone,q.card)) (by intros; rfl) (by intros; rfl) i
    have cards := congrArg (fun pairs : List (Bool × cards.Card) => (pairs.filter Prod.fst).map Prod.snd) same
    simp only [List.filter_map,List.map_map,Function.comp_def] at cards
    simp only [SpellDestroy.seatInventory,(zones i).1,(zones i).2.1,(zones i).2.2,cards]
  have inventory : SharedInventory.Conserved decks r := by
    have equal := SharedInventory.seats_conserve g r stack (by
      intro p
      cases p
      · exact (physical 0) ▸ List.Perm.refl _
      · exact (physical 1) ▸ List.Perm.refl _)
    exact fun p => (equal p).trans (before.inventory p)
  have weighted (card : cards.Card → Nat) (board : Permanent → Nat)
      (clear : ∀ p, board (TurnSeats.cleared p) = board p)
      (ready : ∀ p, board (TurnSeats.ready p) = board p) (i : Fin 2) :
      (r.seats.val[i.val].hand.val.map card).sum + (r.seats.val[i.val].library.val.map card).sum +
          (r.seats.val[i.val].board.val.map board).sum =
      (g.seats.val[i.val].hand.val.map card).sum + (g.seats.val[i.val].library.val.map card).sum +
          (g.seats.val[i.val].board.val.map board).sum := by
    rw [(zones i).1,(zones i).2.1,mapped board clear ready i]
  have tokenSeat (i : Fin 2) : TokenCapacity.seat r.seats.val[i.val] = TokenCapacity.seat g.seats.val[i.val] :=
    weighted TokenCapacity.card TokenCapacity.board (by intros; rfl) (by intros; rfl) i
  have counterSeat (i : Fin 2) : CounterCapacity.seat r.seats.val[i.val] = CounterCapacity.seat g.seats.val[i.val] :=
    weighted CounterCapacity.card CounterCapacity.board (by intros; rfl) (by intros; rfl) i
  have eventSeat (i : Fin 2) : EventCapacity.seat r.seats.val[i.val] = EventCapacity.seat g.seats.val[i.val] :=
    weighted EventCapacity.card EventCapacity.board (by intros; rfl) (by intros; rfl) i
  have tokens : TokenCapacity.remaining r = TokenCapacity.remaining g := by
    have zero := tokenSeat 0; have one := tokenSeat 1
    simp at zero one
    simp only [TokenCapacity.remaining,zero,one,stack,triggers]
  have counters : CounterCapacity.remaining r = CounterCapacity.remaining g := by
    have zero := counterSeat 0; have one := counterSeat 1
    simp at zero one
    simp only [CounterCapacity.remaining,zero,one,stack,triggers]
  have events : EventCapacity.remaining r = EventCapacity.remaining g := by
    have zero := eventSeat 0; have one := eventSeat 1
    simp at zero one
    simp only [EventCapacity.remaining,zero,one,stack,triggers]
  have used : CounterCapacity.used r = CounterCapacity.used g := by
    have zero := mapped (fun p => p.plus_one_counters.val) (by intros; rfl) (by intros; rfl) (0 : Fin 2)
    have one := mapped (fun p => p.plus_one_counters.val) (by intros; rfl) (by intros; rfl) (1 : Fin 2)
    simp at zero one
    simp only [CounterCapacity.used,zero,one]
  have ids := InteractionIdentity.cleanup_effect g r before.resources.1 effect
  have resources : SharedPostResources.Bundle r := ⟨ids,
    by simpa only [TokenCapacity.Budget,tokens,nextId] using before.resources.2.1,
    by simpa only [CounterCapacity.Budget,used,counters] using before.resources.2.2⟩
  have recipe : SharedRecipeResources.Budget r := by
    simpa only [SharedRecipeResources.Budget,tokens,counters,used,nextId] using before.recipe
  have exactBudget : SharedExactAllocation.Budget decks r := by
    simpa only [SharedExactAllocation.Budget,tokens,counters,used,nextId] using before.exactBudget
  have eventBudget : EventCapacity.Budget r := by
    simpa only [EventCapacity.Budget,events] using before.events
  have board := SharedCleanupFrames.predicates g r effect (fun p => p.card.val < 60)
    (by intros; assumption) (by intros; assumption) before.board
  have origins := SharedCleanupFrames.predicates g r effect (fun p => TokenOriginFrames.key p = true)
    (by intros; assumption) (by intros; assumption) before.origins
  have state := SharedCleanupStable.preserves g r effect before.board typed before.stable before.lands
  have temporary := SpellResourceAllocation.cleanup_effect g r before.temporary effect
  let recipeCore : SharedRecipeCore.Core decks r := ⟨⟨inventory,resources,eventBudget,board⟩,recipe,temporary⟩
  have pending : SharedTriggerRegistry.Pending r := by
    simpa only [SharedTriggerRegistry.Pending,triggers] using before.pending
  have payloads : SharedPayload.Supported r.stack.val := by rw [stack]; exact before.payloads
  exact ⟨⟨⟨⟨⟨recipeCore,pending,payloads⟩,origins⟩,state.1,state.2⟩,exactBudget⟩,
    SharedCleanupFrames.typed g r effect typed⟩

#print axioms preserves
end SharedCleanupCore
