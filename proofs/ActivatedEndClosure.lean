import ActivatedCleanupExtras

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedEndClosure
open ActivatedWindowFrames ActivatedWindowExtras

@[step] theorem end_extras (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (positive : 1 ≤ g.turn.val) (noCombat : g.combat.val = [])
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Extras r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions Extras live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player valid => ⟨ActivatedCombatPost.same r {r with actor := player}
      valid.combat rfl rfl rfl,valid.life,valid.tight,valid.zero⟩)
  intro pool zero
  let before : Game := {cleared g pool with phase := .Cleanup,priority_point := none}
  have beforeExtras : Extras before := by
    apply framed decks g before domain live rfl rfl (Or.inl rfl)
    simp [before,cleared,AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,phase,point]
  have turn := ActivatedDrawClock.turn_bound g domain.state.live.combat.turn.clock live
  have boards : ∀ p, (InteractionCleanup.seatAt before p).board.length ≤ 40 :=
    ActivatedAttack.board_bound decks g structural.inventory
  change Game.advance_priority_window (cleared g pool) ⦃ r => Extras r ⦄
  rw [InteractionBoundaries.end_step (cleared g pool) point]
  change Game.cleanup before ⦃ r => Extras r ⦄
  apply WP.spec_mono (InteractionCleanup.cleanup before boards (by change g.turn.val < 65535; omega))
  exact fun r effect => ActivatedCleanupExtras.preserves before r beforeExtras live rfl rfl positive noCombat effect

@[step] theorem end_step (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (positive : 1 ≤ g.turn.val) (noCombat : g.combat.val = [])
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnWindows.end_step decks g domain.state.live.combat.turn live point member passed empty)
    (end_extras decks g domain live phase point positive noCombat member passed empty))
  exact fun r h => ⟨h.1.1,combine decks r.2 h.1.2 h.2.2⟩

#print axioms end_step
end ActivatedEndClosure
