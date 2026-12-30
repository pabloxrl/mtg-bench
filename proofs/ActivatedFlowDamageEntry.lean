import ActivatedFlowAttackers

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowDamageEntry
open ActivatedFlow ActivatedWindowFrames

@[step] theorem begins (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (legacy : LegacyRegistry.Decks decks) (fresh : InteractionIdentity.Fresh g)
    (geometry : ActivatedGeometry.Bounded g) (valid : Valid g) (point : g.priority_point = none) :
    Game.begin_damage g ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (AdvancedBegin.begin_damage g geometry.combat
    (ActivatedAttack.board_bound decks g inventory) (InteractionIdentity.board_unique g fresh)
    (ActivatedAttack.board_cards decks g inventory legacy) geometry.blockers)
  rintro r ⟨_,state⟩
  rw [state]
  refine ⟨⟨?_,valid.compatible.closed⟩,valid.positive,valid.quiet,valid.stack,valid.mana,
    valid.activeActor,valid.blockActor,?_⟩
  · simp [InteractionControl.Window,point]
  · intro first empty
    rw [empty] at first
    simp at first

@[step] theorem blockers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    let before := ActivatedDamageEntry.entering (cleared g pool)
    have beforeFlow : Valid before := by
      refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
      · intro _ _
        change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
        rw [structural.protocol.active]
        rfl
      · simp [before,ActivatedDamageEntry.entering,Quiet]
      · intros; rfl
      · simp [before,ActivatedDamageEntry.entering]
    have beforeFresh : InteractionIdentity.Fresh before := ⟨structural.identities.below,structural.identities.unique⟩
    have beforeGeometry : ActivatedGeometry.Bounded before :=
      ⟨domain.state.live.combat.turn.state.geometry.combat,domain.state.live.combat.turn.state.geometry.blockers⟩
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    simp only [Game.advance_priority_window,cleared,point]
    change (do let started ← Game.begin_damage before; Game.advance_damage started) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    step with WP.spec_and
      (ActivatedDamageStart.begins decks (cleared g pool)
        (ActivatedDamagePass.cleared_domain decks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero))
      (begins decks before structural.inventory structural.legacy beforeFresh beforeGeometry beforeFlow rfl)
      as ⟨started,ready,alive,damage,noPoint,snapshot,flow⟩
    exact ActivatedFlowDamage.advance_empty decks started ready.state flow alive
      (ActivatedAllocations.bounds started ready.zero) damage noPoint

@[step] theorem first_damage (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    let before := {cleared g pool with priority_point := none}
    have beforeFlow : Valid before := by
      refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
      · intro _ _
        change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
        rw [structural.protocol.active]
        rfl
      · simp [before,cleared,Quiet,phase]
      · intros; rfl
      · simp [before,cleared,phase]
    have ready := ActivatedDamagePass.after_first_domain decks (cleared g pool)
      (ActivatedDamagePass.cleared_domain decks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero)
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    rw [InteractionBoundaries.after_first_damage (cleared g pool) point]
    exact ActivatedFlowDamage.advance_empty decks before ready.state beforeFlow live
      (ActivatedAllocations.bounds before ready.zero) phase rfl

#print axioms first_damage
#print axioms begins
#print axioms blockers
end ActivatedFlowDamageEntry
