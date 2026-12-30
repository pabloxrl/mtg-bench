import SharedLandInventory
import SharedLandState
import SharedRecipeLand

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeLandCore
open InteractionActivation

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand index ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : index.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240)
    (registered : ((seat g).hand.val[index.val]'inside).val < 60) (color : cards.Color)
    (definition : (Mana.facts ((seat g).hand.val[index.val]'inside)).ability = .BasicMana color) :
    Game.apply g g.actor (.PlayLand index) ⦃ r => r.1 = .Ok () ∧ SharedRecipeCore.Core decks r.2 ⦄ := by
  have identity : g.next_id.val < 255 := by have cap := before.recipe.1; omega
  apply WP.spec_mono (WP.spec_and
    (SharedLandState.plays decks g index actions before live holder menu legal handBound inside boardBound registered color definition)
    (WP.spec_and
      (SharedLandInventory.plays decks g index actions before.inventory live holder menu legal handBound inside boardBound identity)
      (SharedRecipeLand.plays g index actions before.recipe live holder menu legal handBound inside boardBound color definition)))
  rintro r ⟨⟨ok,fresh,board,temporary,events⟩,inventory,recipe⟩
  refine ⟨ok,⟨⟨inventory.2,⟨fresh,?_,?_⟩,events,board⟩,recipe.2,temporary⟩⟩
  · unfold TokenCapacity.Budget
    have bound := recipe.2.1
    omega
  · unfold CounterCapacity.Budget
    have bound := recipe.2.2
    omega

#print axioms plays
end SharedRecipeLandCore
