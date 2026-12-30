import SharedSafeDamageWindows
import SharedGlobal
import SharedDamageWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeDamage
open SharedGlobal

@[step] theorem blocker (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedSafeAssignment.blocker (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker blocker actions menu member)
  exact fun r h => ⟨h.1,h.2⟩

@[step] theorem player (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedSafeAssignment.player (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker actions menu member)
  exact fun r h => ⟨h.1,h.2⟩

@[step] theorem blockersPassed (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (SharedSafeDamageWindows.blockers (playerDecks decks) g before.state before.combat before.flow
    (before.zero (Or.inl (by simp [phase]))) live phase point actions menu member passed empty)
  exact fun r h => ⟨h.1,h.2⟩

@[step] theorem firstPassed (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (SharedSafeDamageWindows.afterFirst (playerDecks decks) g before.state before.combat before.flow
    (before.zero (Or.inr (by simp [InteractionInvariant.HasPriority,point]))) live phase point actions menu member passed empty)
  exact fun r h => ⟨h.1,h.2⟩

#print axioms blocker
#print axioms player
#print axioms blockersPassed
#print axioms firstPassed
end SharedSafeDamage
