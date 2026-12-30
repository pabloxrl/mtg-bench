import SharedSafeBoundary
import SharedSafeDiscard
import SharedGlobalDeclarations
import SharedCleanupControls
import SharedUpkeepFlow

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeCleanup
open SharedGlobal

@[step] theorem upkeep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedTurnUpkeep.passes (playerDecks decks) g actions before.state live phase point menu member passed empty)
    (SharedSafeBoundary.bounds decks g before (by simp [InteractionInvariant.HasPriority,point]) live actions menu member passed empty (by simp [point]) (by simp [point])))
  rintro r ⟨core,ok,bounds⟩
  exact ⟨ok,core.2.toSpending,bounds⟩

@[step] theorem endStep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedEndStep.passes (playerDecks decks) g actions before.state.toPriority before.state.typed before.state.drawClock
      live phase point before.flow.positive menu member passed empty)
    (SharedSafeBoundary.bounds decks g before (by simp [InteractionInvariant.HasPriority,point]) live actions menu member passed empty (by simp [point]) (by simp [point])))
  rintro r ⟨core,ok,bounds⟩
  exact ⟨ok,core.2.1.toSpending,bounds⟩

@[step] theorem discard (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (selected : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact SharedSafeDiscard.applies (playerDecks decks) g before.state (SharedSafeState.live decks g before live).bounds live phase point before.flow.positive
    (before.pending noPriority) (before.flow.stack noPriority) (before.flow.mana noPriority) i selected

#print axioms upkeep
#print axioms endStep
#print axioms discard
end SharedSafeCleanup
