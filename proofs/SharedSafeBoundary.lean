import SharedSafeState
import SharedBoundaryEffect
import ActivatedDiagnosticWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeBoundary
open SharedGlobal ActivatedWindowFrames

@[step] theorem bounds (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (notBlockers : g.priority_point ≠ some .AfterBlockers) (notFirst : g.priority_point ≠ some .AfterFirstDamage) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDiagnosticBounds.Valid r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions ActivatedDiagnosticBounds.Valid
    live menu member holder passed (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun _ _ h => ⟨h.turn,h.life⟩)
  intro pool zero
  apply WP.spec_mono (SharedBoundaryEffect.advances decks g before live priority empty notBlockers notFirst pool zero)
  intro r effect
  exact ActivatedDiagnosticBounds.boundary (cleared g pool) r
    ⟨(SharedSafeState.live decks g before live).bounds.turn,(SharedSafeState.live decks g before live).bounds.life⟩
    (ActivatedDrawClock.turn_bound g before.state.drawClock live) notBlockers notFirst effect

#print axioms bounds
end SharedSafeBoundary
