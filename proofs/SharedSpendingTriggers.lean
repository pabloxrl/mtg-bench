import SharedSpendingCore
import SharedPotentialTrigger
import SharedTriggerMenu
import SharedProtocol

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingTriggers

/-- Menu membership discharges index and event-controller selection. The
protocol supplies the APNAP decision actor, while resource budgets supply room. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (pending : TriggerOrder.owner g.triggers ≠ none)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ⦄ := by
  have owner := SharedProtocol.actor g protocol pending
  have offered := SharedTriggerMenu.legal decks g before.toState live owner
  rw [menu,WP.spec_ok] at offered
  have owned := offered.2 _ legal
  rcases owned with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (WP.spec_and
      (SharedPotentialTrigger.places decks g index targets actions before.toExact before.spending live menu legal owner inside controller)
      (SharedProtocol.places g index targets actions live menu legal owner inside controller
        (SharedPotential.capacity g before.spending before.events before.resources.2.1).2))
    exact fun _ h => ⟨h.1.1,⟨h.1.2.1,h.1.2.2⟩,h.2.2⟩

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (pending : TriggerOrder.owner g.triggers ≠ none)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ⦄ := by
  have owner := SharedProtocol.actor g protocol pending
  have offered := SharedTriggerMenu.legal decks g before.toState live owner
  rw [menu,WP.spec_ok] at offered
  have owned := offered.2 _ legal
  rcases owned with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (WP.spec_and
      (SharedPotentialTrigger.removes decks g index actions before.toExact before.spending live menu legal owner inside controller)
      (SharedProtocol.removes g index actions protocol live menu legal owner inside controller))
    exact fun _ h => ⟨h.1.1,⟨h.1.2.1,h.1.2.2⟩,h.2.2⟩

#print axioms places
#print axioms removes
end SharedSpendingTriggers
