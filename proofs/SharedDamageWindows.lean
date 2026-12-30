import SharedAssignmentCore
import SharedDamageEntry
import SharedPassAdvance
import SharedFirstWindow

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageWindows
open ActivatedWindowFrames

 theorem clearedCore (decks : Player → cards.Deck) (g : Game) (before : SharedTurnCore.Core decks g)
    (empty : g.stack.val = []) (pending : g.triggers.pending.val = [])
    (pool : interaction.ManaPool) (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    SharedTurnCore.Core decks (cleared g pool) := by
  refine ⟨SharedPriorityWindows.reset decks g _ before.toPriority empty rfl rfl rfl rfl ?_ before.clock
    (cleared_pools g pool zero),before.typed,before.drawClock⟩
  apply SharedPriorityWindows.no_pending (cleared g pool) pending _ rfl
  simp only [cleared]
  rw [before.protocol.active]

 theorem enteringFlow (g : Game) (valid : ActivatedFlow.Valid g) (empty : g.stack.val = [])
    (protocol : SharedProtocol.Valid g) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    ActivatedFlow.Valid (SharedDamageEntry.entering (cleared g pool)) := by
  refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
  · intro _ _
    change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
    rw [protocol.active]
    rfl
  · simp [SharedDamageEntry.entering,cleared,ActivatedFlow.Quiet]
  · intros; rfl
  · simp [SharedDamageEntry.entering,cleared]

 theorem snapshotFlow (g r : Game) (valid : ActivatedFlow.Valid g) (point : g.priority_point = none)
    (state : r = {g with early_participants := r.early_participants,first_damage_step := !r.early_participants.val.isEmpty}) :
    ActivatedFlow.Valid r := by
  rw [state]
  refine ⟨⟨?_,valid.compatible.closed⟩,valid.positive,valid.quiet,valid.stack,valid.mana,
    valid.activeActor,valid.blockActor,?_⟩
  · simp [InteractionControl.Window,point]
  · intro first empty
    rw [empty] at first
    simp at first

@[step] theorem blockers (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedAssignmentCore.Continuing decks r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (SharedAssignmentCore.Continuing decks) live menu member holder passed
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
  change Game.advance_priority_window cleared ⦃ r => SharedAssignmentCore.Continuing decks (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  change (do let started ← Game.begin_damage entered; Game.advance_damage started) ⦃ r => _ ⦄
  step with SharedDamageEntry.begins decks cleared core membership live phase point empty pending reset rfl
    (cleared_pools g pool zero) as ⟨started,startedCore,startedCombat,snapshot,state⟩
  have startedFlow := snapshotFlow entered started (enteringFlow g flow empty before.protocol pool zero) rfl state
  have noAllocations : ActivatedAllocations.Zero started := by rw [state]; exact allocations
  have alive : started.outcome = none := by rw [state]; exact live
  have batch : started.triggers.pending.val = [] := by rw [state]; exact pending
  exact SharedAssignmentCore.advance decks started startedCore startedCombat startedFlow
    (SharedAllocations.zero started startedCombat noAllocations) alive batch (by rw [state]; rfl) (by rw [state]; rfl)

@[step] theorem afterFirst (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedAssignmentCore.Continuing decks r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (SharedAssignmentCore.Continuing decks) live menu member holder passed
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
  change Game.advance_priority_window cleared ⦃ r => SharedAssignmentCore.Continuing decks (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  exact SharedAssignmentCore.advance decks resumed core membership resumedFlow
    (SharedAllocations.zero resumed membership allocations) live pending rfl phase

#print axioms afterFirst

#print axioms clearedCore
#print axioms enteringFlow
#print axioms blockers
end SharedDamageWindows
