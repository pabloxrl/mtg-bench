import SharedStageRank
import SharedWindowStructure

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoundaryProgress
open ActivatedWindowFrames SharedStageRank

@[step] theorem fields (g : Game) (actions : alloc.vec.Vec Action)
    (protocol : SharedProtocol.Valid g) (flow : ActivatedFlow.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) (supported : SharedWindowFrames.Supported g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ r.2.turn = g.turn ∧ stage r.2 < stage g ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions (fun r => r.turn = g.turn ∧ stage r < stage g)
    live menu member holder passed (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player h => h)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => r.turn = g.turn ∧ stage r < stage g ⦄
  rcases supported with ⟨point,phase|phase⟩ | point | point | point | point | point
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    simp [stage,cleared,point,phase]
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    simp [stage,cleared,point,phase]
  · have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using flow.compatible.window
    simp [Game.advance_priority_window,cleared,point,WP.spec_ok,stage,phase]
  · simp [Game.advance_priority_window,cleared,point,WP.spec_ok,stage]
  · simp [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok,stage]
  · simp [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok,stage]
  · by_cases combat : g.combat.length = 0
    · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
      simp [stage,cleared,point]
    · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
      simp [stage,cleared,point]

#print axioms fields
end SharedBoundaryProgress
