import SharedGlobalProgressHelpers
import SharedBoundaryProgress
import SharedUpkeepProgress
import SharedDiscardProgress
import SharedGlobalPass

open Aeneas Aeneas.Std mtg_engine
namespace SharedPhaseProgress
open SharedGameRank SharedGlobal
noncomputable section

@[step] theorem boundary (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) (supported : SharedWindowFrames.Supported g) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalPass.accepted decks g before live priority actions menu member)
    (SharedBoundaryProgress.fields g actions before.state.protocol before.flow priority live menu member passed empty supported))
  exact fun r h alive => SharedGlobalProgressHelpers.advances decks g r.2 (h.1.2 alive) alive (Or.inl h.2.2)

@[step] theorem upkeep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalCleanup.upkeep decks g before live phase point actions menu member passed empty)
    (SharedUpkeepProgress.upkeep (playerDecks decks) g before.state live phase point actions menu member passed empty))
  exact fun r h alive => SharedGlobalProgressHelpers.advances decks g r.2 (h.1.2 alive) alive (Or.inl h.2.2)

@[step] theorem endStep (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalCleanup.endStep decks g before live phase point actions menu member passed empty)
    (SharedCleanupProgress.end_step (playerDecks decks) g before.state live point actions menu member passed empty))
  exact fun r h alive => SharedGlobalProgressHelpers.advances decks g r.2 (h.1.2 alive) alive h.2.2

theorem discarded (decks : Fin 2 → cards.Deck) (g r : Game) (after : Live decks r)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (live : r.outcome = none)
    (h : SharedDiscardProgress.Changed g r) : rank r < rank g := by
  rcases h with ⟨same,decreased⟩ | turn
  · have fields := same
    simp only [SharedPriorityShape.Same,SharedPriorityShape.shape,Prod.mk.injEq] at fields
    have afterPhase := fields.2.1.trans phase
    have afterPoint := fields.2.2.1.trans point
    have beforePriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
    have afterPriority : ¬ InteractionInvariant.HasPriority r := by simp [InteractionInvariant.HasPriority,afterPoint,afterPhase]
    apply SharedGlobalProgressHelpers.same g r same
    simp only [decision,beforePriority,afterPriority,↓reduceIte,phase,afterPhase]
    omega
  · exact SharedGlobalProgressHelpers.advances decks g r after live (Or.inr turn)

@[step] theorem discard (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (selected : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalCleanup.discard decks g before live phase point i selected)
    (SharedDiscardProgress.discard (playerDecks decks) g before.state before.flow live phase point before.flow.positive
      (before.pending noPriority) (before.flow.stack noPriority) (before.flow.mana noPriority) i selected))
  exact fun r h alive => discarded decks g r.2 (h.1.2 alive) phase point alive h.2.2

#print axioms boundary
#print axioms upkeep
#print axioms endStep
#print axioms discarded
#print axioms discard
end
end SharedPhaseProgress
