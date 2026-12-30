import SharedTapBoard
import ActivatedResourceFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedTapCore
open SharedTapBoard OpeningTransition InteractionActivation

set_option maxHeartbeats 1200000 in
/-- Tapping an existing source preserves token-filtered physical inventory,
all lifetime credits, provenance and stable characteristics. The caller separately
establishes legal payment and any new stack payload. -/
theorem committed (decks : Player → cards.Deck) (g : Game) (p : Permanent)
    (index : Usize) (paid : activated.Paid)
    (selected : (seat g).board.val[index.val]? = some p)
    (before : SharedExactState.Core decks g) :
    SharedExactState.Core decks (SharedTapBoard.committed g p index paid) := by
  let after := SharedTapBoard.committed g p index paid
  change SharedExactState.Core decks after
  have mapped {α : Type} (f : Permanent → α) (stable : ∀ p tapped, f {p with tapped} = f p) :=
    maps g p index paid selected f stable
  have physical : ∀ i : Fin 2, SpellDestroy.seatInventory after.seats.val[i.val] =
      SpellDestroy.seatInventory g.seats.val[i.val] := by
    intro i
    have cards := SharedTapBoard.physical g p index paid selected i
    change ((after.seats.val[i.val].board.val.filter (fun q => q.token.isNone)).map Permanent.card) = _ at cards
    simp only [SpellDestroy.seatInventory,cards]
    fin_cases i <;> cases actor : g.actor <;>
      simp [after,SharedTapBoard.committed,actorIndex,seat,Array.set_val_eq,actor]
  have inventory : SharedInventory.Conserved decks after := by
    intro player
    have same : SharedInventory.inventory after player = SharedInventory.inventory g player := by
      cases player
      · exact congrArg (fun cards => cards ++ ActivatedInventory.stackCards g.stack.val .One) (physical 0)
      · exact congrArg (fun cards => cards ++ ActivatedInventory.stackCards g.stack.val .Two) (physical 1)
    rw [same]
    exact before.inventory player
  have tokenMap := mapped TokenCapacity.board (by intros; rfl)
  have counterMap := mapped CounterCapacity.board (by intros; rfl)
  have eventMap := mapped EventCapacity.board (by intros; rfl)
  have tokenSeat : ∀ i : Fin 2, TokenCapacity.seat after.seats.val[i.val] = TokenCapacity.seat g.seats.val[i.val] := by
    intro i
    simp only [TokenCapacity.seat,show after.seats.val[i.val].board.val.map TokenCapacity.board = _ from tokenMap i]
    fin_cases i <;> cases actor : g.actor <;>
      simp [after,SharedTapBoard.committed,actorIndex,seat,Array.set_val_eq,actor]
  have counterSeat : ∀ i : Fin 2, CounterCapacity.seat after.seats.val[i.val] = CounterCapacity.seat g.seats.val[i.val] := by
    intro i
    simp only [CounterCapacity.seat,show after.seats.val[i.val].board.val.map CounterCapacity.board = _ from counterMap i]
    fin_cases i <;> cases actor : g.actor <;>
      simp [after,SharedTapBoard.committed,actorIndex,seat,Array.set_val_eq,actor]
  have eventSeat : ∀ i : Fin 2, EventCapacity.seat after.seats.val[i.val] = EventCapacity.seat g.seats.val[i.val] := by
    intro i
    simp only [EventCapacity.seat,show after.seats.val[i.val].board.val.map EventCapacity.board = _ from eventMap i]
    fin_cases i <;> cases actor : g.actor <;>
      simp [after,SharedTapBoard.committed,actorIndex,seat,Array.set_val_eq,actor]
  have tokens : TokenCapacity.remaining after = TokenCapacity.remaining g := by
    have zero := tokenSeat (0 : Fin 2)
    have one := tokenSeat (1 : Fin 2)
    simp at zero one
    unfold TokenCapacity.remaining
    rw [zero,one]
    rfl
  have counters : CounterCapacity.remaining after = CounterCapacity.remaining g := by
    have zero := counterSeat (0 : Fin 2)
    have one := counterSeat (1 : Fin 2)
    simp at zero one
    unfold CounterCapacity.remaining
    rw [zero,one]
    rfl
  have events : EventCapacity.remaining after = EventCapacity.remaining g := by
    have zero := eventSeat (0 : Fin 2)
    have one := eventSeat (1 : Fin 2)
    simp at zero one
    unfold EventCapacity.remaining
    rw [zero,one]
    rfl
  have counterValues := mapped (fun q => q.plus_one_counters.val) (by intros; rfl)
  have used : CounterCapacity.used after = CounterCapacity.used g := by
    have zero := counterValues (0 : Fin 2)
    have one := counterValues (1 : Fin 2)
    simp at zero one
    unfold CounterCapacity.used
    rw [zero,one]
  have identityValues := mapped (fun q => q.id.val) (by intros; rfl)
  have ids : InteractionIdentity.ids after = InteractionIdentity.ids g := by
    have zero := identityValues (0 : Fin 2)
    have one := identityValues (1 : Fin 2)
    simp at zero one
    unfold InteractionIdentity.ids
    exact congrArg₂ List.append zero one
  have resources : SharedPostResources.Bundle after := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa only [ids,show after.next_id = g.next_id from rfl] using before.resources.1.below
    · simpa only [ids] using before.resources.1.unique
    · simpa only [TokenCapacity.Budget,tokens,show after.next_id = g.next_id from rfl] using before.resources.2.1
    · simpa only [CounterCapacity.Budget,used,counters] using before.resources.2.2
  have recipe : SharedRecipeResources.Budget after := by
    simpa only [SharedRecipeResources.Budget,tokens,counters,used,show after.next_id = g.next_id from rfl] using before.recipe
  have exactBudget : SharedExactAllocation.Budget decks after := by
    simpa only [SharedExactAllocation.Budget,tokens,counters,used,show after.next_id = g.next_id from rfl] using before.exactBudget
  have eventBudget : EventCapacity.Budget after := by
    simpa only [EventCapacity.Budget,events] using before.events
  have board := predicates g p index paid selected (fun q => q.card.val < 60)
    (by intros; assumption) before.board
  have origins := predicates g p index paid selected (fun q => TokenOriginFrames.key q = true)
    (by intros; assumption) before.origins
  have stable := predicates g p index paid selected
    (fun q => SharedStable.land q = true ∨ q.damage.val < (PermanentToughness.effective q).toNat)
    (by intros; assumption) before.stable
  have lands := predicates g p index paid selected
    (fun q => SharedStable.land q = true → q.damage.val = 0)
    (by intro q tapped h; exact h) before.lands
  have temporary := ActivatedResourceFrames.committed g p index paid g.stack selected before.temporary
  let recipeCore : SharedRecipeCore.Core decks after := ⟨⟨inventory,resources,eventBudget,board⟩,recipe,temporary⟩
  exact ⟨⟨⟨⟨recipeCore,before.pending,before.payloads⟩,origins⟩,stable,lands⟩,exactBudget⟩

#print axioms committed
end SharedTapCore
