import SharedPriorityWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedAttackersWindow
open ActivatedWindowFrames SharedPriorityWindows

/-- The empty-stack post-attack window either opens end-combat priority or
hands the next declaration to the defender. Both paths retain shared resources. -/
@[step] theorem advances (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedPriorityCore.Core decks g)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedPriorityCore.Core decks r.2 ⦄ := by
  have batch := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers batch) priority
  let Q : Game → Prop := fun r => SharedPriorityCore.Core decks r ∧ r.triggers.pending.val = []
  have checked : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
    apply InteractionPass.advances g actions Q live menu legal holder passed
      (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ h => h.2)
    intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Q r ⦄
    by_cases combat : g.combat.length = 0
    · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · exact no_pending _ batch rfl rfl
      · intro p
        have previous := before.clock p
        simp only [SharedExactClock.windowCeiling,point,SharedExactClock.ceiling,phase,
          SharedExactClock.allowance] at previous
        change (AdvancedResolve.seatAt g p).life.val ≤ 20 + 388 * (g.turn.val - 1) + 388
        omega
    · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ (cleared_pools g pool zero),batch⟩
      · have absent := SharedProtocol.empty g.triggers batch
        refine ⟨before.protocol.active,?_,?_,?_⟩
        · intro h; exact False.elim (h absent)
        · intro p h
          change TriggerOrder.owner g.triggers = some p at h
          rw [absent] at h
          contradiction
        · intro _ h; simp [InteractionInvariant.HasPriority] at h
      · intro p
        simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,SharedExactClock.allowance,
          AdvancedResolve.seatAt,cleared,point,phase] using before.clock p
  exact WP.spec_mono checked (fun _ h => ⟨h.1,h.2.1⟩)

#print axioms advances
end SharedAttackersWindow
