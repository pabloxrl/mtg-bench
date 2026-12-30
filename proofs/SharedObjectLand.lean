import SharedRecipeLandCore
import SharedObjectCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedObjectLand
open InteractionActivation

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedObjectCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand index ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : index.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240)
    (registered : ((seat g).hand.val[index.val]'inside).val < 60) (color : cards.Color)
    (definition : (Mana.facts ((seat g).hand.val[index.val]'inside)).ability = .BasicMana color) :
    Game.apply g g.actor (.PlayLand index) ⦃ r => r.1 = .Ok () ∧ SharedObjectCore.Core decks r.2 ⦄ := by
  have identity : g.next_id.val < 255 := by have cap := before.recipe.1; omega
  apply WP.spec_mono (WP.spec_and
    (SharedRecipeLandCore.plays decks g index actions before.toRecipe live holder menu legal handBound inside boardBound registered color definition)
    (SharedLand.plays g index actions live holder menu legal handBound inside boardBound identity))
  rintro r ⟨recipe,ok,remaining,board,next,removed,added,advanced,state⟩
  refine ⟨ok,⟨⟨recipe.2,?_,?_⟩,?_⟩⟩
  · rw [state]; exact before.pending
  · rw [state]; exact before.payloads
  · have old : ∀ p ∈ (seat g).board.val, TokenOriginFrames.key p = true := by
      cases actor : g.actor
      · simpa [seat,OpeningTransition.actorIndex,actor] using before.origins 0
      · simpa [seat,OpeningTransition.actorIndex,actor] using before.origins 1
    have all : ∀ p ∈ board.val, TokenOriginFrames.key p = true := by
      intro p member
      rw [added] at member
      rcases List.mem_append.mp member with prior | new
      · exact old p prior
      · have same := List.mem_singleton.mp new
        rw [same]
        simp [TokenOriginFrames.key]
    rw [state]
    intro i
    fin_cases i <;> cases actor : g.actor <;>
      simp [seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]
    all_goals first | exact all | exact before.origins 0 | exact before.origins 1

#print axioms plays
end SharedObjectLand
