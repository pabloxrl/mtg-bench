import SharedTriggerMenu
import SharedStateAnnouncement

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerActions

/-- Actual menu membership supplies captured index and controller conditions;
callers cannot select another simultaneous trigger's owner or a stale index. -/
@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedStateCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedStateCore.Core decks r.2 ⦄ := by
  have offered := SharedTriggerMenu.legal decks g before live owner
  rw [menu,WP.spec_ok] at offered
  have owned := offered.2 _ legal
  rcases owned with impossible | ⟨inside,controller⟩
  · cases impossible
  · exact SharedStateAnnouncement.places decks g index targets actions before live menu legal owner inside controller capacity

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedStateCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor)) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedStateCore.Core decks r.2 ⦄ := by
  have offered := SharedTriggerMenu.legal decks g before live owner
  rw [menu,WP.spec_ok] at offered
  have owned := offered.2 _ legal
  rcases owned with impossible | ⟨inside,controller⟩
  · cases impossible
  · exact SharedStateAnnouncement.removes decks g index actions before live menu legal owner inside controller

#print axioms places
#print axioms removes
end SharedTriggerActions
