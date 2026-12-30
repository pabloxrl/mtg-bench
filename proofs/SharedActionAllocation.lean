import SharedAssignmentSpec
import SharedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionAllocation
open SharedGlobal

@[step] theorem blocker (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ SharedAssignmentSpec.Blocker g attacker blocker r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedAssignmentSpec.blocker (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker blocker actions menu member)
  exact fun r h => h

@[step] theorem player (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ SharedAssignmentSpec.Player g attacker r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (SharedAssignmentSpec.player (playerDecks decks) g before.state before.combat before.flow
    before.allocations live before.flow.positive point phase before.flow.snapshot
    (before.flow.stack noPriority) (before.flow.mana noPriority)
    (before.flow.compatible.closed point (Or.inr (Or.inr (Or.inl phase))))
    (before.flow.activeActor point (Or.inr (Or.inl phase))) attacker actions menu member)
  exact fun r h => h

#print axioms blocker
#print axioms player
end SharedActionAllocation
