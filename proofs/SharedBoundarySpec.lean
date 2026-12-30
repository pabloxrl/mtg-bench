import SharedBoundaryEffect
import SharedDamageWindows
import SharedPassAdvance

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoundarySpec
open ActivatedWindowFrames SharedDamageWindows

/-- The selected damage windows use token-aware early-strike snapshots and
shared simultaneous combat semantics. Other windows use the established exact
turn/draw/cleanup relation. -/
def Window (g r : Game) : Prop :=
  match g.priority_point with
  | some .AfterBlockers => ∃ started,
      started.early_participants.val = g.combat.val.flatMap (SharedBeginDamage.combatEarly (SharedDamageEntry.entering g)) ∧
      started = {SharedDamageEntry.entering g with early_participants := started.early_participants, first_damage_step := !started.early_participants.val.isEmpty} ∧
      SharedCombatAdvance.Transition started r
  | some .AfterFirstDamage => SharedCombatAdvance.Transition {g with priority_point := none} r
  | _ => ActivatedBoundaryEffect.Effect g r

/-- Both mana pools clear before advancing; captured-trigger ownership is
normalized only after the complete boundary transition. -/
def Effect (g r : Game) : Prop :=
  ∃ (pool : interaction.ManaPool) (after : Game),
    InteractionMana.amounts pool = List.replicate 6 0 ∧
    Window (cleared g pool) after ∧ r = SharedActionNormalize.state after

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => SharedCombatAdvance.Transition g r ⦄ := by
  have domain := SharedDamageReadiness.ready decks g core combat live positive point assigned
  apply WP.spec_mono (SharedCombatAdvance.advance decks g core.toDefined domain)
  exact fun r h => h.1

@[step] theorem blockers (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Effect g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (Effect g) live menu member holder passed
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
  change Game.advance_priority_window cleared ⦃ r => Effect g (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  change (do let started ← Game.begin_damage entered; Game.advance_damage started) ⦃ r => _ ⦄
  have geometry := SharedCombatGeometry.bound g before.resources.1 (by have := before.recipe.1; omega) combat
  have basic := SharedCombatDomain.blockers decks g before.toRecipe
  step with (WP.spec_and
    (SharedDamageEntry.begins decks cleared core membership live phase point empty pending reset rfl (cleared_pools g pool zero))
    (SharedBeginDamage.begin_damage entered geometry.combat basic.boards basic.unique basic.cards geometry.blockers))
      as ⟨started,startedCore,startedCombat,snapshot,state,early,shape⟩
  have startedFlow := snapshotFlow entered started (enteringFlow g flow empty before.protocol pool zero) rfl state
  have noAllocations : ActivatedAllocations.Zero started := by rw [state]; exact allocations
  have alive : started.outcome = none := by rw [state]; exact live
  have batch : started.triggers.pending.val = [] := by rw [state]; exact pending
  apply WP.spec_mono (advance decks started startedCore startedCombat
    (SharedAllocations.zero started startedCombat noAllocations) alive startedFlow.positive (by rw [state]; rfl))
  intro after transition
  refine ⟨pool,after,zero,?_,rfl⟩
  simp only [Window,cleared,ActivatedWindowFrames.cleared,point]
  exact ⟨started,early,shape,transition⟩

@[step] theorem afterFirst (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (flow : ActivatedFlow.Valid g) (allocations : ActivatedAllocations.Zero g)
    (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Effect g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (Effect g) live menu member holder passed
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
  change Game.advance_priority_window cleared ⦃ r => Effect g (SharedActionNormalize.state r) ⦄
  simp only [Game.advance_priority_window,cleared,ActivatedWindowFrames.cleared,point]
  apply WP.spec_mono (advance decks resumed core membership
    (SharedAllocations.zero resumed membership allocations) live resumedFlow.positive rfl)
  intro after transition
  refine ⟨pool,after,zero,?_,rfl⟩
  simpa only [Window,resumed,cleared,ActivatedWindowFrames.cleared,point] using transition

@[step] theorem ordinary (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (notBlockers : g.priority_point ≠ some .AfterBlockers)
    (notFirst : g.priority_point ≠ some .AfterFirstDamage) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Effect g r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions (Effect g) live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  apply WP.spec_mono (SharedBoundaryEffect.advances decks g before live priority empty notBlockers notFirst pool zero)
  intro r h
  refine ⟨pool,r,zero,?_,rfl⟩
  cases point : g.priority_point with
  | none => simpa [Window,cleared,point] using h
  | some window =>
    cases window <;> simp_all [Window,cleared]

#print axioms advance
#print axioms blockers
#print axioms afterFirst
#print axioms ordinary
end SharedBoundarySpec
