import ActivatedFlowUpkeep

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowCleanup
open ActivatedFlow ActivatedFlowWindows ActivatedWindowFrames

theorem effect (g r : Game) (valid : Valid g) (phase : g.phase = .Cleanup)
    (effect : InteractionCleanup.Effect g r) : Valid r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · subst r; exact valid
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    apply priority_valid
    · simp [InteractionInvariant.HasPriority]
    · trivial
    · change 1 ≤ turn.val
      omega
    · intro _
      exact valid.quiet (Or.inr (Or.inr (Or.inr (Or.inr phase))))
    · exact valid.snapshot

@[step] theorem end_step (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities live priority)
  apply InteractionPass.advances g actions Valid live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  let before := {cleared g pool with phase := .Cleanup,priority_point := none}
  have beforeFlow : Valid before := by
    refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
    · intro _ _
      change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
      rw [structural.protocol.active]
      rfl
    · intro _
      exact valid.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))
    · intros; rfl
    · simp [before]
  have turn := ActivatedDrawClock.turn_bound g domain.clock live
  have boards : ∀ p, (InteractionCleanup.seatAt before p).board.length ≤ 40 :=
    ActivatedAttack.board_bound decks g structural.inventory
  change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ⦄
  rw [InteractionBoundaries.end_step (cleared g pool) point]
  change Game.cleanup before ⦃ r => Valid r ⦄
  apply WP.spec_mono (InteractionCleanup.cleanup before boards (by change g.turn.val < 65535; omega))
  exact fun r cleaned => effect before r beforeFlow rfl cleaned

theorem discarded (g : Game) (valid : Valid g) (hand graveyard : alloc.vec.Vec cards.Card) :
    Valid (InteractionDiscard.discarded g hand graveyard) :=
  ⟨⟨valid.compatible.window,valid.compatible.closed⟩,valid.positive,valid.quiet,valid.stack,
    valid.mana,valid.activeActor,valid.blockActor,valid.snapshot⟩

#print axioms effect
#print axioms end_step
#print axioms discarded
end ActivatedFlowCleanup
