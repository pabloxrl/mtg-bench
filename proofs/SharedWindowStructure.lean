import SharedWindowFrames
import SharedCombatExtension
import ActivatedAllocations
import ActivatedFlow

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowStructure
open ActivatedWindowFrames

 structure Shape (g r : Game) : Prop where
  seats : r.seats = g.seats
  active : r.active = g.active
  combat : r.combat = g.combat ∨ r.combat.val = []
  triggers : r.triggers = g.triggers
  closed : r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom

 theorem membership (g r : Game) (shape : Shape g r) (before : SharedCombatMembership.Valid g) :
    SharedCombatMembership.Valid r := by
  rcases shape.combat with same | empty
  · exact SharedCombatExtension.frame g r before shape.seats shape.active same
  · exact SharedCombatMembership.empty r empty

 theorem zero (g r : Game) (shape : Shape g r) (before : ActivatedAllocations.Zero g) :
    ActivatedAllocations.Zero r := by
  rcases shape.combat with same | empty
  · exact ActivatedAllocations.frame g r before same
  · exact ActivatedAllocations.empty r empty

@[step] theorem fields (g : Game) (actions : alloc.vec.Vec Action)
    (protocol : SharedProtocol.Valid g) (flow : ActivatedFlow.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) (supported : SharedWindowFrames.Supported g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Shape g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions (Shape g) live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player h => ⟨h.seats,h.active,h.combat,h.triggers,h.closed⟩)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => Shape g r ⦄
  rcases supported with ⟨point,phase|phase⟩ | point | point | point | point | point
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp⟩
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp [cleared,phase]⟩
  · have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using flow.compatible.window
    simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp⟩
  · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp⟩
  · have phase : g.phase = .Damage := by simpa [InteractionControl.Window,point] using flow.compatible.window
    simp only [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp [phase]⟩
  · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
    exact ⟨rfl,rfl,Or.inr rfl,rfl,by simp⟩
  · have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using flow.compatible.window
    by_cases combat : g.combat.length = 0
    · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
      exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp [cleared,phase]⟩
    · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
      exact ⟨rfl,rfl,Or.inl rfl,rfl,by simp⟩

#print axioms fields
end SharedWindowStructure
