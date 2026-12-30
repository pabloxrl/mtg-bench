import SharedActivationStack
import SharedTapCore
import SharedActivatedExecution

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationCore
open OpeningTransition InteractionActivation

@[step] theorem activates (decks : Player → cards.Deck) (g : Game) (p : Permanent)
    (payment : interaction.ManaPool) (targets : Targets) (ability : activated.Ability)
    (source : activated.Source) (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Activate p.id payment targets ∈ actions.val)
    (member : p ∈ (seat g).board.val)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (activation : activated.Card.activation p.card = .ok (some ability))
    (snapshot : Permanent.activation_source p = .ok source)
    (prepared : activated.Ability.prepare ability source (pool g) payment = .ok (some paid))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boardBound : (seat g).board.length ≤ 240 := by
    cases actor : g.actor
    · simpa [seat,actorIndex,actor] using boards 0
    · simpa [seat,actorIndex,actor] using boards 1
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g before.resources.1 g.actor
  have registered : p.card.val < 60 := by
    cases actor : g.actor
    · exact before.board 0 p (by simpa [seat,actorIndex,actor] using member)
    · exact before.board 1 p (by simpa [seat,actorIndex,actor] using member)
  apply WP.spec_mono (SharedActivatedExecution.activates g p payment targets ability source paid actions
    live holder menu legal boardBound member unique activation snapshot prepared capacity)
  rintro r ⟨ok,index,stack,selected,result,state⟩
  refine ⟨ok,?_⟩
  have tapped := SharedTapCore.committed decks g p index paid selected before
  rw [state]
  cases effect : ability.effect with
  | Mana kind amount =>
    simp only [ActivatedExecution.StackResult,effect] at result
    rw [result]
    exact tapped
  | Program program =>
    have added : stack.val = g.stack.val ++
        [{card := p.card,controller := g.actor,targets := targets,ability := some (p.id,program)}] := by
      simpa only [ActivatedExecution.StackResult,effect] using result
    exact SharedActivationStack.pushes decks (SharedTapBoard.committed g p index paid)
      {card := p.card,controller := g.actor,targets := targets,ability := some (p.id,program)}
      stack p.id ability program rfl registered definition effect added tapped

#print axioms activates
end SharedActivationCore
