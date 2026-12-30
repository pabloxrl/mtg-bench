import SharedManaExecution
import SharedTapCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaCore
open OpeningTransition InteractionActivation

@[step] theorem activates (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.ActivateMana id ∈ actions.val)
    (available : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boardBound : (seat g).board.length ≤ 240 := by
    cases actor : g.actor
    · simpa [seat,actorIndex,actor] using boards 0
    · simpa [seat,actorIndex,actor] using boards 1
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g before.resources.1 g.actor
  apply WP.spec_mono (SharedManaExecution.activates g id actions live holder menu legal boardBound unique available)
  rintro r ⟨ok,index,p,next,selected,identity,coordinates,state⟩
  refine ⟨ok,?_⟩
  rw [state]
  exact SharedTapCore.committed decks g p index ⟨next,true⟩ selected before

#print axioms activates
end SharedManaCore
