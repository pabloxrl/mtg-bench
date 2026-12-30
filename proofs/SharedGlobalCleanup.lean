import SharedGlobalDeclarations
import SharedCleanupControls
import SharedUpkeepFlow

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalCleanup
open SharedGlobal

 theorem restored (decks : Fin 2 → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core (playerDecks decks) g) (controls : SharedCleanupControls.Controls g) : Live decks g :=
  SharedGlobalDeclarations.restored decks g core controls.flow
    (SharedCombatMembership.empty g controls.combat) (ActivatedAllocations.empty g controls.combat) controls.pending controls.closed

@[step] theorem upkeep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedTurnUpkeep.passes (playerDecks decks) g actions before.state live phase point menu member passed empty)
    (SharedUpkeepFlow.upkeep (playerDecks decks) g before.state before.flow live phase point actions menu member passed empty))
  rintro r ⟨core,ok,flow,pending,nextPhase⟩
  refine ⟨ok,fun _ => restored decks r.2 core.2 ⟨flow,?_,pending,by simp [nextPhase]⟩⟩
  exact flow.quiet (Or.inr (Or.inr (Or.inl nextPhase)))

@[step] theorem endStep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedEndStep.passes (playerDecks decks) g actions before.state.toPriority before.state.typed before.state.drawClock
      live phase point before.flow.positive menu member passed empty)
    (SharedCleanupControls.end_step (playerDecks decks) g before.state before.flow live phase point actions menu member passed empty))
  rintro r ⟨core,ok,controls⟩
  exact ⟨ok,fun _ => restored decks r.2 ⟨core.2.1,core.2.2.1,core.2.2.2⟩ controls⟩

@[step] theorem discard (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (selected : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (WP.spec_and
    (SharedDiscard.applies (playerDecks decks) g before.state live phase point before.flow.positive
      (before.pending noPriority) (before.flow.stack noPriority) (before.flow.mana noPriority) i selected)
    (SharedCleanupControls.discard (playerDecks decks) g before.state before.flow live phase point before.flow.positive
      (before.pending noPriority) (before.flow.stack noPriority) (before.flow.mana noPriority) i selected))
  rintro r ⟨core,ok,controls⟩
  exact ⟨ok,fun _ => restored decks r.2 core.2 controls⟩

#print axioms upkeep
#print axioms endStep
#print axioms discard
end SharedGlobalCleanup
