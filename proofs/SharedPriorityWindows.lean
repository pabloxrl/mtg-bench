import SharedPriorityCore
import ActivatedWindowFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedPriorityWindows
open ActivatedWindowFrames

theorem mainOneClock (g r : Game) (bounded : SharedExactClock.WindowValid g) (turn : r.turn = g.turn) (seats : r.seats = g.seats) (point : g.priority_point = none) (phase : g.phase = .Main1) (nextPoint : r.priority_point = some .BeginningCombat) (nextPhase : r.phase = .Attack) : SharedExactClock.WindowValid r := by
  intro p
  have h := bounded p
  cases p <;> simpa only [AdvancedResolve.seatAt, seats, SharedExactClock.windowCeiling, point, nextPoint, SharedExactClock.ceiling, turn, phase, nextPhase, SharedExactClock.allowance] using h

theorem mainTwoClock (g r : Game) (bounded : SharedExactClock.WindowValid g) (turn : r.turn = g.turn) (seats : r.seats = g.seats) (point : g.priority_point = none) (phase : g.phase = .Main2) (nextPoint : r.priority_point = some .EndStep) (nextPhase : r.phase = .Main2) : SharedExactClock.WindowValid r := by
  intro p
  have h := SharedExactClock.window_decision g point bounded p
  have life : (AdvancedResolve.seatAt r p).life.val = (AdvancedResolve.seatAt g p).life.val := by
    cases p <;> simp [AdvancedResolve.seatAt, seats]
  rw [life]
  simpa only [SharedExactClock.windowCeiling, nextPoint, SharedExactClock.ceiling,
    nextPhase, phase, SharedExactClock.allowance, turn] using h

/-- Empty-stack transitions retain physical resources and clear mana.
The window implementation must separately supply valid control and clock. -/
theorem reset (decks : Player → cards.Deck) (g r : Game)
    (before : SharedPriorityCore.Core decks g) (empty : g.stack.val = [])
    (seats : r.seats = g.seats) (nextId : r.next_id = g.next_id)
    (stack : r.stack = g.stack) (triggers : r.triggers = g.triggers)
    (protocol : SharedProtocol.Valid r) (clock : SharedExactClock.WindowValid r)
    (mana : ∀ i : Fin 2, InteractionMana.amounts r.mana.val[i.val] = List.replicate 6 0) :
    SharedPriorityCore.Core decks r := by
  have exactState := SharedExactFrame.preserves decks g r before.toExact seats stack nextId triggers
  exact ⟨⟨exactState,SharedPotential.reset decks r exactState.inventory exactState.resources.1
    (by rw [stack]; exact empty) mana⟩,protocol,clock⟩

theorem no_pending (g : Game) (empty : g.triggers.pending.val = [])
    (priority : g.priority = ⟨g.active,g.active,false⟩) (actor : g.actor = g.active) :
    SharedProtocol.Valid g := by
  have absent := SharedProtocol.empty g.triggers empty
  refine ⟨by rw [priority],fun h => False.elim (h absent),?_,?_⟩
  · intro p present
    rw [absent] at present
    contradiction
  · intro _ _
    simp [priority,actor]

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedPriorityCore.Core decks g)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedPriorityCore.Core decks r.2 ⦄ := by
  have batch := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers batch) (Or.inr phase)
  let Q : Game → Prop := fun r => SharedPriorityCore.Core decks r ∧ r.triggers.pending.val = []
  have checked : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Q r.2 ⦄ := by
    apply InteractionPass.advances g actions Q live menu legal holder passed
      (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ h => h.2)
    intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Q r ⦄
    rcases phase with phase | phase
    · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ ?_,batch⟩
      · exact no_pending _ batch rfl rfl
      · exact mainOneClock g _ before.clock rfl rfl point phase rfl rfl
      · exact cleared_pools g pool zero
    · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
      refine ⟨reset decks g _ before empty rfl rfl rfl rfl ?_ ?_ ?_,batch⟩
      · exact no_pending _ batch rfl rfl
      · exact mainTwoClock g _ before.clock rfl rfl point phase rfl phase
      · exact cleared_pools g pool zero
  exact WP.spec_mono checked (fun _ h => ⟨h.1,h.2.1⟩)

#print axioms reset
#print axioms main
end SharedPriorityWindows
