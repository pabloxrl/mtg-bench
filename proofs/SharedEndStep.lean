import SharedCleanupPriority

open Aeneas Aeneas.Std mtg_engine
namespace SharedEndStep
open ActivatedWindowFrames SharedPriorityWindows

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedPriorityCore.Core decks g)
    (typed : SharedBoardTypeFrames.Valid g) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (positive : 1 ≤ g.turn.val) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedPriorityCore.Core decks r.2 ∧
      SharedBoardTypeFrames.Valid r.2 ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have batch := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers batch) priority
  let Q : Game → Prop := fun r => SharedPriorityCore.Core decks r ∧ SharedBoardTypeFrames.Valid r ∧
    ActivatedDrawClock.Bounded r ∧ r.triggers.pending.val = []
  have checked : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
    apply InteractionPass.advances g actions Q live menu legal holder passed
      (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ h => h.2.2.2)
    intro pool zero
    let initial : Game := {cleared g pool with phase := .Cleanup,priority_point := none}
    have initialCore : SharedPriorityCore.Core decks initial := by
      apply reset decks g initial before empty rfl rfl rfl rfl
      · exact no_pending _ batch (by simp [initial,cleared,before.protocol.active]) rfl
      · intro p
        simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,SharedExactClock.allowance,
          AdvancedResolve.seatAt,initial,cleared,point,phase] using before.clock p
      · exact cleared_pools g pool zero
    have initialClock : ActivatedDrawClock.Bounded initial :=
      ActivatedDrawClock.window g initial clock live rfl (le_refl _) (by simp [point])
    change Game.advance_priority_window (cleared g pool) ⦃ r => Q r ⦄
    rw [InteractionBoundaries.end_step (cleared g pool) point]
    exact SharedCleanupPriority.cleanup decks initial initialCore typed initialClock live rfl rfl positive
      empty batch (cleared_pools g pool zero)
  exact WP.spec_mono checked (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)

#print axioms passes
end SharedEndStep
