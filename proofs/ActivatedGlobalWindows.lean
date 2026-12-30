import ActivatedClosedWindows

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalWindows
open ActivatedGlobal ActivatedWindowFrames ActivatedClosedWindows

theorem combine (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = [])
    (state : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain (playerDecks decks) r.2 ⦄)
    (flow : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedFlow.Valid r.2 ⦄)
    (closed : ∀ pool, InteractionMana.amounts pool = List.replicate 6 0 →
      Game.advance_priority_window (cleared g pool) ⦃ r => Closed r ⦄) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have core := h.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live hasPriority)
  have closedResult := InteractionPass.advances_actor_stable g actions Closed live actual
    (by simpa only [order] using member) (core.structural.protocol.owner hasPriority) passed
    (by simp [alloc.vec.Vec.length,empty]) closed (fun _ _ result => result)
  apply WP.spec_mono (WP.spec_and state (WP.spec_and flow closedResult))
  exact fun r result => ⟨result.1.1,fun _ => ActivatedGlobalDeclarations.restored decks r.2 result.1.2 result.2.1.2 result.2.2.2⟩

@[step] theorem simple (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply combine decks g h live hasPriority member passed empty
    (ActivatedWindowExtras.simple_domain (playerDecks decks) g (response decks g h (Or.inr hasPriority)) live
      h.flow.compatible.window hasPriority member passed empty window)
    (ActivatedFlowWindows.simple (playerDecks decks) g h.state.live.combat.turn.state.core h.flow live hasPriority member passed empty window)
  exact fun pool _ => ActivatedClosedWindows.simple (cleared g pool) window h.flow.compatible.window

@[step] theorem main (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hasPriority : InteractionInvariant.HasPriority g := Or.inr phase
  apply combine decks g h live hasPriority member passed empty
    (ActivatedMainWindows.main (playerDecks decks) g (response decks g h (Or.inr hasPriority)) live phase point member passed empty)
    (ActivatedFlowWindows.main (playerDecks decks) g h.state.live.combat.turn.state.core h.flow live phase point member passed empty)
  exact fun pool _ => ActivatedClosedWindows.main (cleared g pool) phase point

@[step] theorem attackers (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hasPriority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  apply combine decks g h live hasPriority member passed empty
    (ActivatedMainWindows.attackers (playerDecks decks) g (response decks g h (Or.inr hasPriority)) live phase point member passed empty)
    (ActivatedFlowAttackers.passes (playerDecks decks) g h.state.live.combat.turn.state.core h.flow live phase point member passed empty)
  exact fun pool _ => ActivatedClosedWindows.attackers (cleared g pool) phase point

@[step] theorem upkeep (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hasPriority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  apply combine decks g h live hasPriority member passed empty
    (ActivatedUpkeepClosure.upkeep (playerDecks decks) g (response decks g h (Or.inr hasPriority)) live phase point member passed empty)
    (ActivatedFlowUpkeep.upkeep (playerDecks decks) g h.state.live.combat.turn.state.core h.flow live phase point member passed empty)
  intro pool _
  have total := ActivatedInventory.seat_total (playerDecks decks) g h.state.live.combat.turn.state.core.structural.inventory g.active
  apply ActivatedClosedWindows.upkeep (cleared g pool) phase point
  · change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
    omega
  · change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
    omega

@[step] theorem end_step (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hasPriority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have noCombat := h.flow.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))
  apply combine decks g h live hasPriority member passed empty
    (ActivatedEndClosure.end_step (playerDecks decks) g (response decks g h (Or.inr hasPriority)) live phase point h.flow.positive noCombat member passed empty)
    (ActivatedFlowCleanup.end_step (playerDecks decks) g h.state.live.combat.turn h.flow live phase point member passed empty)
  intro pool _
  rw [InteractionBoundaries.end_step (cleared g pool) point]
  have turn := ActivatedDrawClock.turn_bound g h.state.live.combat.turn.clock live
  apply WP.spec_mono (InteractionCleanup.cleanup {cleared g pool with phase := .Cleanup,priority_point := none}
    (ActivatedAttack.board_bound (playerDecks decks) g h.state.live.combat.turn.state.core.structural.inventory)
    (by change g.turn.val < 65535; omega))
  exact fun r effect => ActivatedClosedWindows.cleanup {cleared g pool with phase := .Cleanup,priority_point := none} r rfl effect

#print axioms simple
#print axioms main
#print axioms attackers
#print axioms upkeep
#print axioms end_step
end ActivatedGlobalWindows
