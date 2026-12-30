import SharedStateCasting
import SharedExactState
import SharedExactCasting

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactStateCasting
open OpeningTransition

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.CastTargeted hand payment targets ∈ actions.val)
    (handBound : (InteractionActivation.seat g).hand.length ≤ 40)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (cardBound : ((InteractionActivation.seat g).hand.val[hand.val]'inside).val < 60)
    (stackBound : g.stack.length < Usize.max)
    (paid : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedStateCasting.targeted decks g hand payment next targets actions before.toState
      live holder menu legal handBound inside cardBound stackBound paid)
    (SharedExactCasting.targeted decks g hand payment next targets actions before.exactBudget
      live holder menu legal handBound inside cardBound stackBound paid))
  exact fun _ h => ⟨h.1.1,⟨h.1.2,h.2.2⟩⟩

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (before : SharedExactState.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.CastPaid hand payment ∈ actions.val)
    (handBound : (InteractionActivation.seat g).hand.length ≤ 40)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (cardBound : ((InteractionActivation.seat g).hand.val[hand.val]'inside).val < 60)
    (stackBound : g.stack.length < Usize.max)
    (paid : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r =>
      r.1 = .Ok () ∧ SharedExactState.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedStateCasting.paid decks g hand payment next actions before.toState
      live holder menu legal handBound inside cardBound stackBound paid)
    (SharedExactCasting.paid decks g hand payment next actions before.exactBudget
      live holder menu legal handBound inside cardBound stackBound paid))
  exact fun _ h => ⟨h.1.1,⟨h.1.2,h.2.2⟩⟩

#print axioms targeted
#print axioms paid
end SharedExactStateCasting
