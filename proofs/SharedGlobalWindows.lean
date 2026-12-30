import SharedGlobalDeclarations
import SharedFlowWindows
import SharedFlowAttackers
import SharedWindowStructure

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalWindows
open SharedGlobal

@[step] theorem combines (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) (supported : SharedWindowFrames.Supported g)
    (core : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core (playerDecks decks) r.2 ⦄)
    (flow : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedFlow.Valid r.2 ⦄) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  apply WP.spec_mono (WP.spec_and core (WP.spec_and flow
    (SharedWindowStructure.fields g actions before.state.protocol before.flow priority live menu member passed empty supported)))
  rintro r ⟨core,flow,ok,shape⟩
  refine ⟨ok,fun _ => SharedGlobalDeclarations.restored decks r.2 core.2 flow.2
    (SharedWindowStructure.membership g r.2 shape before.combat)
    (SharedWindowStructure.zero g r.2 shape (before.zero (Or.inr priority))) ?_ shape.closed⟩
  rw [shape.triggers,pending]

@[step] theorem main (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ :=
  combines decks g before (Or.inr phase) live actions menu member passed empty (Or.inl ⟨point,phase⟩)
    (SharedWindowFrames.main (playerDecks decks) g actions before.state phase point live menu member passed empty)
    (SharedFlowWindows.main g before.state.protocol before.flow live phase point actions menu member passed empty)

@[step] theorem simple (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by
    rcases window with point | point | point | point <;> simp [InteractionInvariant.HasPriority,point]
  have supported : SharedWindowFrames.Supported g := by
    rcases window with point | point | point | point
    · exact Or.inr (Or.inl point)
    · exact Or.inr (Or.inr (Or.inl point))
    · exact Or.inr (Or.inr (Or.inr (Or.inl point)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl point))))
  apply combines decks g before priority live actions menu member passed empty supported
  · apply SharedTurnWindows.simple (playerDecks decks) g actions before.state live menu member passed empty _ _ window
    · intro point; simpa [InteractionControl.Window,point] using before.flow.compatible.window
    · intro point; simpa [InteractionControl.Window,point] using before.flow.compatible.window
  · exact SharedFlowWindows.simple g before.state.protocol before.flow live priority actions menu member passed empty window

@[step] theorem attackers (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply combines decks g before (by simp [InteractionInvariant.HasPriority,point]) live actions menu member passed empty
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr point)))))
  · exact SharedTurnWindows.attackers (playerDecks decks) g actions before.state phase point live menu member passed empty
  · exact SharedFlowAttackers.passes g before.state.protocol before.flow live phase point actions menu member passed empty

#print axioms main
#print axioms simple
#print axioms attackers
end SharedGlobalWindows
