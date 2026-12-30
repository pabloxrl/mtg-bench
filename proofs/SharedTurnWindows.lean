import SharedWindowFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnWindows

@[step] theorem simple (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = [])
    (drawPhase : g.priority_point = some .Draw → g.phase = .Main1)
    (combatPhase : g.priority_point = some .BeginningCombat → g.phase = .Attack)
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by
    rcases window with point | point | point | point <;> simp [InteractionInvariant.HasPriority,point]
  have supported : SharedWindowFrames.Supported g := by
    rcases window with point | point | point | point <;> simp [SharedWindowFrames.Supported,point]
  apply WP.spec_mono (WP.spec_and
    (SharedSimpleWindows.advances decks g actions before.toPriority live menu legal passed empty drawPhase combatPhase window)
    (SharedWindowFrames.fields g actions before.protocol priority live menu legal passed empty supported))
  exact fun r h => ⟨h.1.1,SharedWindowFrames.retained decks g r.2 before live h.1.2 h.2.2.1 h.2.2.2 supported⟩

@[step] theorem attackers (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have supported : SharedWindowFrames.Supported g := by simp [SharedWindowFrames.Supported,point]
  apply WP.spec_mono (WP.spec_and
    (SharedAttackersWindow.advances decks g actions before.toPriority phase point live menu legal passed empty)
    (SharedWindowFrames.fields g actions before.protocol priority live menu legal passed empty supported))
  exact fun r h => ⟨h.1.1,SharedWindowFrames.retained decks g r.2 before live h.1.2 h.2.2.1 h.2.2.2 supported⟩

#print axioms simple
#print axioms attackers
end SharedTurnWindows
