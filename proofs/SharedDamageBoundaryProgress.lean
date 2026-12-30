import SharedDamageStage
import SharedDamageWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageBoundaryProgress
open ActivatedWindowFrames SharedDamageWindows SharedStageRank
noncomputable section

def Changed (g r : Game) : Prop := SharedCleanupProgress.Advances g r ∨ r.outcome ≠ none

@[step] theorem advance (decks : Player → cards.Deck) (g started : Game)
    (core : SharedTurnCore.Core decks started) (combat : SharedCombatMembership.Valid started)
    (assigned : SharedAllocations.Valid started) (live : started.outcome = none) (positive : 1 ≤ started.turn.val)
    (point : started.priority_point = none) (phase : started.phase = .Damage)
    (turn : started.turn = g.turn) (earlier : stage started < stage g) :
    Game.advance_damage started ⦃ r => Changed g (SharedActionNormalize.state r) ⦄ := by
  have ready := SharedDamageReadiness.ready decks started core combat live positive point assigned
  apply WP.spec_mono (SharedCombatAdvance.advance decks started core.toDefined ready)
  intro r h
  rcases SharedDamageStage.transition started r phase point h.1 with same | next | over
  · rw [same]; exact Or.inl (Or.inl ⟨turn,earlier⟩)
  · exact Or.inl (Or.inl ⟨next.1.trans turn,next.2.trans earlier⟩)
  · exact Or.inr over

@[step] theorem blockers (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Changed g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (Changed g) live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  let cleared := ActivatedWindowFrames.cleared g pool
  let entered := SharedDamageEntry.entering cleared
  have core := clearedCore decks g before empty pending pool zero
  have membership := SharedCombatExtension.frame g cleared combat rfl rfl rfl
  have reset : cleared.priority = ⟨cleared.active,cleared.active,false⟩ := by
    change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
    rw [before.protocol.active]
    rfl
  change Game.advance_priority_window cleared ⦃ r => Changed g (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  change (do let started ← Game.begin_damage entered; Game.advance_damage started) ⦃ r => _ ⦄
  step with SharedDamageEntry.begins decks cleared core membership live phase point empty pending reset rfl
    (cleared_pools g pool zero) as ⟨started,startedCore,startedCombat,snapshot,state⟩
  have startedFlow := snapshotFlow entered started (enteringFlow g flow empty before.protocol pool zero) rfl state
  have noAllocations : ActivatedAllocations.Zero started := by rw [state]; exact allocations
  have alive : started.outcome = none := by rw [state]; exact live
  have batch : started.triggers.pending.val = [] := by rw [state]; exact pending
  apply advance decks g started startedCore startedCombat
    (SharedAllocations.zero started startedCombat noAllocations) alive startedFlow.positive
    (by rw [state]; rfl) (by rw [state]; rfl) (by rw [state]; rfl)
  rw [state]
  simp [stage,SharedDamageEntry.entering,cleared,ActivatedWindowFrames.cleared,point]
  split <;> decide

@[step] theorem afterFirst (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Changed g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (Changed g) live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  let cleared := ActivatedWindowFrames.cleared g pool
  let resumed : Game := {cleared with priority_point := none}
  have clearedCore := clearedCore decks g before empty pending pool zero
  have reset : resumed.priority = ⟨resumed.active,resumed.active,false⟩ := by
    change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
    rw [before.protocol.active]
    rfl
  have core : SharedTurnCore.Core decks resumed := by
    refine ⟨SharedPriorityWindows.reset decks cleared resumed clearedCore.toPriority empty rfl rfl rfl rfl
      (SharedPriorityWindows.no_pending resumed pending reset rfl)
      (SharedFirstWindow.clock cleared point clearedCore.clock) (cleared_pools g pool zero),before.typed,?_⟩
    apply ActivatedDrawClock.window g resumed before.drawClock live rfl (le_refl _)
    simp [point]
  have membership := SharedCombatExtension.frame g resumed combat rfl rfl rfl
  have resumedFlow : ActivatedFlow.Valid resumed := by
    simpa [SharedDamageEntry.entering,cleared,resumed,ActivatedWindowFrames.cleared,phase] using
      enteringFlow g flow empty before.protocol pool zero
  change Game.advance_priority_window cleared ⦃ r => Changed g (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  apply advance decks g resumed core membership
    (SharedAllocations.zero resumed membership allocations) live resumedFlow.positive rfl phase rfl
  have first : g.first_damage_step = false := by
    have compatible := flow.compatible.window
    exact (by simpa [InteractionControl.Window,point] using compatible : g.phase = .Damage ∧ g.first_damage_step = false).2
  simp [stage,resumed,cleared,ActivatedWindowFrames.cleared,point,phase,first]


#print axioms advance
#print axioms blockers
#print axioms afterFirst
end
end SharedDamageBoundaryProgress
