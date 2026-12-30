import SharedTurnCore
import SharedSpendingTriggers

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnTriggers

/-- APNAP placement retains combat-window credit even when the decision actor
is not the ordinary priority holder. Membership supplies the captured index. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlaceTrigger index targets ∈ actions.val) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  have owner := SharedProtocol.actor g before.protocol pending
  have offered := SharedTriggerMenu.legal decks g before.toState live owner
  rw [menu,WP.spec_ok] at offered
  rcases offered.2 _ legal with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (WP.spec_and
      (SharedSpendingTriggers.places decks g index targets actions before.toSpending before.protocol pending live menu legal)
      (TriggerAnnounce.places g index targets actions live menu legal owner inside controller
        (SharedPotential.capacity g before.spending before.events before.resources.2.1).2))
    rintro r ⟨result,_,batch,stack,active,remaining,pushed,state⟩
    refine ⟨result.1,⟨result.2.1,result.2.2,?_⟩,?_,?_⟩
    · rw [state]; exact before.clock
    · rw [state]; exact before.typed
    · rw [state]; exact before.drawClock

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  have owner := SharedProtocol.actor g before.protocol pending
  have offered := SharedTriggerMenu.legal decks g before.toState live owner
  rw [menu,WP.spec_ok] at offered
  rcases offered.2 _ legal with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (WP.spec_and
      (SharedSpendingTriggers.removes decks g index actions before.toSpending before.protocol pending live menu legal)
      (TriggerAnnounce.removes g index actions live menu legal owner inside controller))
    rintro r ⟨result,_,batch,active,remaining,state⟩
    refine ⟨result.1,⟨result.2.1,result.2.2,?_⟩,?_,?_⟩
    · rw [state]; exact before.clock
    · rw [state]; exact before.typed
    · rw [state]; exact before.drawClock

#print axioms places
#print axioms removes
end SharedTurnTriggers
