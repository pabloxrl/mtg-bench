import ActivatedDiagnosticWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticDamagePass
open ActivatedGlobal ActivatedFlow ActivatedWindowFrames

@[step] theorem blockers (decks : Fin 2 → cards.Deck) (g : Game)
    (h : ActivatedGlobal.Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDiagnosticBounds.Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  let physicalDecks := playerDecks decks
  have domain := response decks g h (Or.inr priority)
  have valid := h.flow
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory physicalDecks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions (ActivatedDiagnosticBounds.Valid) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => ⟨valid.turn,valid.life⟩)
  intro pool zero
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
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDiagnosticBounds.Valid r ⦄
  simp only [Game.advance_priority_window,cleared,point]
  change (do let started ← Game.begin_damage before; Game.advance_damage started) ⦃ r => ActivatedDiagnosticBounds.Valid r ⦄
  step with WP.spec_and
    (ActivatedDamageStart.begins physicalDecks (cleared g pool)
      (ActivatedDamagePass.cleared_domain physicalDecks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero))
    (ActivatedFlowDamageEntry.begins physicalDecks before structural.inventory structural.legacy beforeFresh beforeGeometry beforeFlow rfl)
    as ⟨started,ready,alive,damage,noPoint,snapshot,flow⟩
  have startedLive := ActivatedGlobalDeclarations.restored decks started ready flow (by simp [damage])
  exact ActivatedDiagnosticBounds.advance decks started startedLive alive damage noPoint

@[step] theorem first_damage (decks : Fin 2 → cards.Deck) (g : Game)
    (h : ActivatedGlobal.Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDiagnosticBounds.Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  let physicalDecks := playerDecks decks
  have domain := response decks g h (Or.inr priority)
  have valid := h.flow
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory physicalDecks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions (ActivatedDiagnosticBounds.Valid) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => ⟨valid.turn,valid.life⟩)
  intro pool zero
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
  have ready := ActivatedDamagePass.after_first_domain physicalDecks (cleared g pool)
    (ActivatedDamagePass.cleared_domain physicalDecks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero)
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDiagnosticBounds.Valid r ⦄
  rw [InteractionBoundaries.after_first_damage (cleared g pool) point]
  have readyLive := ActivatedGlobalDeclarations.restored decks before ready beforeFlow (by simp [before,cleared,phase])
  exact ActivatedDiagnosticBounds.advance decks before readyLive live phase rfl


#print axioms blockers
#print axioms first_damage
end ActivatedDiagnosticDamagePass
