import SharedTurnWindows
import ActivatedFlowWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedFlowWindows
open ActivatedFlow ActivatedWindowFrames ActivatedFlowWindows

@[step] theorem main (g : Game)
    (protocol : SharedProtocol.Valid g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    rcases phase with phase | phase
    · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
      refine ⟨?_,pending⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · simp [InteractionControl.Window,cleared,phase]
      · exact valid.positive
      · simp [Quiet]
      · exact valid.snapshot
    · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
      refine ⟨?_,pending⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · simp [InteractionControl.Window,cleared,phase]
      · exact valid.positive
      · intro _
        exact valid.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))
      · exact valid.snapshot


@[step] theorem simple (g : Game)
    (protocol : SharedProtocol.Valid g) (valid : Valid g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    rcases window with point | point | point | point
    · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
      refine ⟨?_,pending⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · trivial
      · exact valid.positive
      · intro _
        have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using valid.compatible.window
        exact valid.quiet (Or.inr (Or.inr (Or.inl phase)))
      · exact valid.snapshot
    · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
      refine ⟨?_,pending⟩
      refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
      · intro _ _
        change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
        rw [protocol.active]
      · simp [Quiet]
      · intros; rfl
      · simp
    · simp only [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
      refine ⟨?_,pending⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · have phase : g.phase = .Damage := by simpa [InteractionControl.Window,point] using valid.compatible.window
        simp [InteractionControl.Window,phase]
      · exact valid.positive
      · exact valid.quiet
      · exact valid.snapshot
    · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
      refine ⟨?_,pending⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · trivial
      · exact valid.positive
      · intros; rfl
      · simp


#print axioms simple

#print axioms main
end SharedFlowWindows
