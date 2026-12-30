import InteractionEndCombat
import InteractionEndStepState
import TurnPass

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEndStep

def closed (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool}

theorem closed_preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (live : g.outcome = none) (pool : interaction.ManaPool) : TurnPreserve.Inv decks (closed g pool) := by
  let source := {g with mana := Array.repeat 2#usize pool}
  have abstract : TwoDeck.abstract (closed g pool) = InteractionEndStepState.closed (TwoDeck.abstract source) := rfl
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract]
    apply InteractionEndStepState.valid h.valid
    · simp [TwoDeck.abstract,TwoDeck.phase,phase]
    · simp [TwoDeck.abstract,live]
  · rw [abstract]
    apply InteractionEndStepState.clock h.clock
    · simp [TwoDeck.abstract,TwoDeck.phase,phase]
    · simp [TwoDeck.abstract,TwoDeck.priorityPoint,point]
  · rw [abstract]
    apply InteractionEndStepState.draws h.draws
    simp [TwoDeck.abstract,TwoDeck.priorityPoint,point]

/-- Closing end-step priority performs actual cleanup: discard decisions or the next upkeep. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        TurnCleanup.Effect {closed g pool with phase := .Cleanup} r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr (Or.inr phase)
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (fun r => TurnPreserve.Inv decks r ∧
    ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
      TurnCleanup.Effect {closed g pool with phase := .Cleanup} r) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.1.triggers_empty)
  intro pool zero
  simp only [Game.advance_priority_window,point,InteractionEndCombat.active h.toInv]
  change Game.cleanup {closed g pool with phase := .Cleanup} ⦃ r => _ ⦄
  have base := closed_preserves h phase point live pool
  apply WP.spec_mono (TurnCleanup.cleanup {closed g pool with phase := .Cleanup} (fun p => by
    simpa [closed,TwoDeck.abstract,TwoDeck.seat,TurnCleanup.seatAt,InteractionCleanup.seatAt] using
      (h.valid.1 (TwoDeck.player p)).2.2.2.2.2.1)
    (TurnState.live_turn_bound h.draws (by simp [TwoDeck.abstract,live])))
  intro r effect
  exact ⟨TurnPass.preserves base phase rfl rfl empty live effect,pool,zero,effect⟩

end InteractionEndStep
