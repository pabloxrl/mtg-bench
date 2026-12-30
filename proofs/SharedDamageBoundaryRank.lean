import SharedDamageBoundaryProgress
import SharedGlobalProgressHelpers
import SharedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageBoundaryRank
open SharedGlobal SharedGameRank
noncomputable section

theorem changed (decks : Fin 2 → cards.Deck) (g r : Game) (after : Live decks r)
    (live : r.outcome = none) (h : SharedDamageBoundaryProgress.Changed g r) : rank r < rank g := by
  exact SharedGlobalProgressHelpers.advances decks g r after live (h.resolve_right (by simpa using live))

@[step] theorem blockers (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDamage.blockersPassed decks g before live phase point actions menu member passed empty)
    (SharedDamageBoundaryProgress.blockers (playerDecks decks) g before.state before.combat before.flow
      (before.zero (Or.inl (by simp [phase]))) live phase point actions menu member passed empty))
  exact fun r h alive => changed decks g r.2 (h.1.2 alive) alive h.2.2

@[step] theorem first (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalDamage.firstPassed decks g before live phase point actions menu member passed empty)
    (SharedDamageBoundaryProgress.afterFirst (playerDecks decks) g before.state before.combat before.flow
      (before.zero (Or.inr (by simp [InteractionInvariant.HasPriority,point]))) live phase point actions menu member passed empty))
  exact fun r h alive => changed decks g r.2 (h.1.2 alive) alive h.2.2

#print axioms changed
#print axioms blockers
#print axioms first
end
end SharedDamageBoundaryRank
