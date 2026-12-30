import SharedDraw

open Aeneas Aeneas.Std mtg_engine
namespace SharedUpkeep
open ActivatedWindowFrames SharedPriorityWindows

@[step] theorem opened (decks : Player → cards.Deck) (g : Game)
    (before : SharedPriorityCore.Core decks g) (point : g.priority_point = none)
    (empty : g.triggers.pending.val = []) :
    Game.open_priority g .Draw ⦃ r => SharedPriorityCore.Core decks r ∧ r.triggers.pending.val = [] ⦄ := by
  simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
  refine ⟨⟨⟨SharedExactFrame.preserves decks g _ before.toExact rfl rfl rfl rfl,before.spending⟩,
    no_pending _ empty rfl rfl,?_⟩,empty⟩
  intro p
  simpa only [SharedExactClock.windowCeiling,SharedExactClock.ceiling,AdvancedResolve.seatAt,point] using before.clock p

/-- Upkeep responses close before the mandatory draw. First-turn skipping and
empty-library termination follow the actual Rust branch, including its phase. -/
@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedPriorityCore.Core decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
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
    let initial : Game := {cleared g pool with priority_point := none}
    have initialCore : SharedPriorityCore.Core decks initial := by
      apply reset decks g initial before empty rfl rfl rfl rfl
      · exact no_pending _ batch (by simp [initial,cleared,before.protocol.active]) rfl
      · intro p
        simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,AdvancedResolve.seatAt,initial,cleared,point] using before.clock p
      · exact cleared_pools g pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Q r ⦄
    by_cases first : g.turn = 1#u16
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
      refine ⟨?_,batch⟩
      simpa only [initial,cleared,phase,first] using initialCore
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
      change (do
        let drawn ← Game.draw_for_turn initial
        if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
        ⦃ r => Q r ⦄
      step with SharedDraw.draws decks initial initialCore phase empty (cleared_pools g pool zero)
        as ⟨drawn,effect,core⟩
      have drawnPoint : drawn.priority_point = none := (SharedDraw.fields initial drawn effect).2.2.1
      have drawnBatch : drawn.triggers.pending.val = [] := by
        rw [(SharedDraw.zones initial drawn effect).triggers]
        exact batch
      split
      · exact opened decks drawn core drawnPoint drawnBatch
      · simpa only [WP.spec_ok] using (show Q drawn from ⟨core,drawnBatch⟩)
  exact WP.spec_mono checked (fun _ h => ⟨h.1,h.2.1⟩)

#print axioms opened
#print axioms passes
end SharedUpkeep
