import SharedLand
import SharedInventory

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandInventory
open OpeningTransition InteractionActivation

theorem committed (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (before : SharedInventory.Conserved decks g) (inside : index.val < (seat g).hand.length)
    (hand : alloc.vec.Vec cards.Card) (board : alloc.vec.Vec Permanent) (next : U8)
    (removed : hand.val = (seat g).hand.val.eraseIdx index.val)
    (appended : board.val = (seat g).board.val ++
      [⟨g.next_id,(seat g).hand.val[index.val]'inside,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩]) :
    SharedInventory.Conserved decks {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand,board},
      next_id := next,land_played := true,priority := {g.priority with passed := false}} := by
  intro player
  have moved := (InteractionInventory.move_to_tail (seat g).hand.val
    ((seat g).library.val ++ (seat g).graveyard.val ++
      ((seat g).board.val.filter (fun p => p.token.isNone)).map Permanent.card)
    index.val inside).append_right (ActivatedInventory.stackCards g.stack.val g.actor)
  have preserved : (SharedInventory.inventory {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand,board},
      next_id := next,land_played := true,priority := {g.priority with passed := false}} player).Perm
      (SharedInventory.inventory g player) := by
    cases actor : g.actor <;> cases player
    all_goals
      simp [SharedInventory.inventory,SpellDestroy.seatInventory,removed,appended,
        actor,actorIndex,seat,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        List.append_assoc] at moved ⊢
    all_goals exact moved
  exact preserved.trans (before player)

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedInventory.Conserved decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand index ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : index.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240) (identity : g.next_id.val < 255) :
    Game.apply g g.actor (.PlayLand index) ⦃ r => r.1 = .Ok () ∧ SharedInventory.Conserved decks r.2 ⦄ := by
  apply WP.spec_mono (SharedLand.plays g index actions live holder menu legal handBound inside boardBound identity)
  rintro r ⟨ok,hand,board,next,removed,appended,advanced,state⟩
  refine ⟨ok,?_⟩
  rw [state]
  exact committed decks g index before inside hand board next removed appended

#print axioms committed
#print axioms plays
end SharedLandInventory
