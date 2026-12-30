import SharedLand
import SharedExactAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactLand
open OpeningTransition InteractionActivation

/-- A basic land consumes one allocation credit, creates no counter credit,
and does not borrow a physical-card bound for the token-expanded board. -/
@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (hand : Usize) (actions : alloc.vec.Vec Action)
    (budget : SharedExactAllocation.Budget decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand hand ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : hand.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240) (color : cards.Color)
    (definition : (Mana.facts ((seat g).hand.val[hand.val]'inside)).ability = .BasicMana color) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r => r.1 = .Ok () ∧ SharedExactAllocation.Budget decks r.2 ⦄ := by
  have idRoom : g.next_id.val < 255 := by
    have allocated := budget.1
    have bound := SharedExactAllocation.limit_bound decks
    omega
  apply WP.spec_mono (SharedLand.plays g hand actions live holder menu legal handBound inside boardBound idRoom)
  rintro r ⟨ok,remaining,board,next,removed,appended,advanced,state⟩
  refine ⟨ok,?_⟩
  have tokens := ((List.getElem_cons_eraseIdx_perm inside).map TokenCapacity.card).sum_eq
  have counters := ((List.getElem_cons_eraseIdx_perm inside).map CounterCapacity.card).sum_eq
  simp only [List.map_cons,List.sum_cons,← removed] at tokens counters
  have tokenCard : TokenCapacity.card ((seat g).hand.val[hand.val]'inside) = 1 := by
    simp [TokenCapacity.card,definition]
  have counterCard : CounterCapacity.card ((seat g).hand.val[hand.val]'inside) = 0 := by
    simp [CounterCapacity.card,definition]
  have tokenBoard : TokenCapacity.board
      ⟨g.next_id,(seat g).hand.val[hand.val]'inside,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ = 0 := by
    simp [TokenCapacity.board,definition]
  have counterBoard : CounterCapacity.board
      ⟨g.next_id,(seat g).hand.val[hand.val]'inside,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ = 0 := by
    simp [CounterCapacity.board,definition]
  rw [state]
  cases actor : g.actor <;>
    simp [SharedExactAllocation.Budget,TokenCapacity.remaining,TokenCapacity.seat,
      CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      actorIndex,seat,Array.set_val_eq,actor,appended,advanced] at budget tokens counters tokenCard counterCard tokenBoard counterBoard ⊢
  all_goals constructor <;> omega

#print axioms plays
end SharedExactLand
