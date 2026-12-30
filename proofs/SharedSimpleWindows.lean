import SharedPriorityWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedSimpleWindows
open ActivatedWindowFrames SharedPriorityWindows

/-- Closing a response window without drawing or dealing damage preserves the
expanded resource and APNAP invariants. The phase premise records the reachable
draw-window shape rather than assuming an arbitrary life-clock reset is safe. -/
@[step] theorem advances (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedPriorityCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = [])
    (drawPhase : g.priority_point = some .Draw → g.phase = .Main1)
    (combatPhase : g.priority_point = some .BeginningCombat → g.phase = .Attack)
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedPriorityCore.Core decks r.2 ⦄ := by
  have batch := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by
    rcases window with h | h | h | h <;> simp [InteractionInvariant.HasPriority,h]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers batch) priority
  let Q : Game → Prop := fun r => SharedPriorityCore.Core decks r ∧ r.triggers.pending.val = []
  have checked : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
    apply InteractionPass.advances g actions Q live menu legal holder passed
      (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ h => h.2)
    intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Q r ⦄
    rcases window with point | point | point | point
    · rw [InteractionBoundaries.draw (cleared g pool) point,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · exact no_pending _ batch (by simp [cleared,before.protocol.active]) rfl
      · intro p
        simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,SharedExactClock.allowance,
          cleared,AdvancedResolve.seatAt,point,drawPhase point] using before.clock p
    · rw [InteractionBoundaries.beginning_combat (cleared g pool) point,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · exact no_pending _ batch (by simp [cleared,before.protocol.active]) rfl
      · intro p
        have previous := before.clock p
        simp only [SharedExactClock.windowCeiling,point,SharedExactClock.ceiling,
          combatPhase point,SharedExactClock.allowance] at previous
        change (AdvancedResolve.seatAt g p).life.val ≤ 20 + 388 * (g.turn.val - 1)
        exact previous
    · rw [InteractionBoundaries.after_damage (cleared g pool) point,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · exact no_pending _ batch rfl rfl
      · intro p
        simpa [SharedExactClock.windowCeiling,cleared,AdvancedResolve.seatAt,point] using before.clock p
    · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · exact no_pending _ batch (by simp [before.protocol.active]) rfl
      · intro p
        simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,SharedExactClock.allowance,
          AdvancedResolve.seatAt,point] using before.clock p
  exact WP.spec_mono checked (fun _ h => ⟨h.1,h.2.1⟩)

#print axioms advances
end SharedSimpleWindows
