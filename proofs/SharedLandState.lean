import SharedLand
import SharedRecipeCore
import SpellResourceAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandState
open OpeningTransition InteractionActivation

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand index ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : index.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240)
    (registered : ((seat g).hand.val[index.val]'inside).val < 60) (color : cards.Color)
    (definition : (Mana.facts ((seat g).hand.val[index.val]'inside)).ability = .BasicMana color) :
    Game.apply g g.actor (.PlayLand index) ⦃ r =>
      r.1 = .Ok () ∧ InteractionIdentity.Fresh r.2 ∧ SharedBoardRegistry.Registered r.2 ∧
        SpellResource.Budget r.2 ∧ EventCapacity.Budget r.2 ⦄ := by
  have identity : g.next_id.val < 255 := by have cap := before.recipe.1; omega
  apply WP.spec_mono (SharedLand.plays g index actions live holder menu legal handBound inside boardBound identity)
  rintro r ⟨ok,hand,board,next,removed,appended,advanced,state⟩
  refine ⟨ok,?_,?_,?_,?_⟩
  · rw [state]
    apply InteractionIdentity.allocated g _ before.resources.1 _ advanced
    have same := InteractionIdentity.appended g g.actor board
      ((seat g).hand.val[index.val]'inside) next
      (by simpa only [InteractionInventory.actor_seat] using appended)
    cases actor : g.actor <;>
      simpa [InteractionIdentity.ids,actorIndex,seat,TwoDeck.atPlayer,TwoDeck.player,actor,Array.set_val_eq] using same
  · have here : ∀ p ∈ (seat g).board.val, p.card.val < 60 := by
      cases actor : g.actor <;>
        simpa [seat,actorIndex,actorFin,actor] using before.board (actorFin g.actor)
    have added : ∀ p ∈ board.val, p.card.val < 60 := by
      intro p hp
      rw [appended] at hp
      rcases List.mem_append.mp hp with old | new
      · exact here p old
      · simpa only [List.mem_singleton.mp new] using registered
    rw [state]
    intro i
    fin_cases i <;> cases actor : g.actor <;> simp [actorIndex,seat,actor,Array.set_val_eq]
    all_goals first | exact added | exact before.board 0 | exact before.board 1
  · have added := SpellResourceAllocation.allocated g g.actor {seat g with hand,board}
      ⟨g.next_id,(seat g).hand.val[index.val]'inside,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩
      before.temporary (by simp only [InteractionInventory.actor_seat])
      (by simpa only [InteractionInventory.actor_seat] using appended) rfl
    rw [state]
    exact SpellResourceAllocation.seats_eq _ _ added rfl
  · have transfer := ((List.getElem_cons_eraseIdx_perm inside).map EventCapacity.card).sum_eq
    simp only [List.map_cons,List.sum_cons,← removed] at transfer
    have cardCredit : EventCapacity.card ((seat g).hand.val[index.val]'inside) = 0 := by
      simp [EventCapacity.card,definition]
    have boardCredit : EventCapacity.board
        ⟨g.next_id,(seat g).hand.val[index.val]'inside,none,false,true,0#u16,0#u16,spells.Temporary.NONE⟩ = 0 := by
      simp [EventCapacity.board,definition]
    have budget := before.events
    rw [state]
    cases actor : g.actor <;>
      simp [EventCapacity.Budget,EventCapacity.remaining,EventCapacity.seat,
        actorIndex,seat,Array.set_val_eq,actor,appended] at budget transfer cardCredit boardCredit ⊢
    all_goals omega

#print axioms plays
end SharedLandState
