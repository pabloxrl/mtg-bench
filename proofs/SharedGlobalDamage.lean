import SharedGlobal
import SharedDamageWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalDamage
open SharedGlobal

 theorem continuing (decks : Fin 2 → cards.Deck) (g : Game)
    (after : SharedAssignmentCore.Continuing (playerDecks decks) g) : Inv decks g := by
  intro alive
  obtain ⟨core,combat,allocations,snapshot,flow,zero,pending,closed⟩ := after alive
  refine ⟨core,flow,combat,allocations,zero,pending,?_⟩
  intro opened
  rcases opened with m | b
  · exact False.elim (closed.1 m)
  · exact False.elim (closed.2 b)

@[step] theorem blocker (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedAssignmentCore.blocker (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker blocker actions menu member)
  exact fun r h => ⟨h.1,continuing decks r.2 h.2⟩

@[step] theorem player (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedAssignmentCore.player (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker actions menu member)
  exact fun r h => ⟨h.1,continuing decks r.2 h.2⟩

@[step] theorem blockersPassed (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (SharedDamageWindows.blockers (playerDecks decks) g before.state before.combat before.flow
    (before.zero (Or.inl (by simp [phase]))) live phase point actions menu member passed empty)
  exact fun r h => ⟨h.1,continuing decks r.2 h.2⟩

@[step] theorem firstPassed (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (SharedDamageWindows.afterFirst (playerDecks decks) g before.state before.combat before.flow
    (before.zero (Or.inr (by simp [InteractionInvariant.HasPriority,point]))) live phase point actions menu member passed empty)
  exact fun r h => ⟨h.1,continuing decks r.2 h.2⟩

#print axioms blocker
#print axioms player
#print axioms blockersPassed
#print axioms firstPassed
end SharedGlobalDamage
