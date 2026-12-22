import ActivatedFlowDamage

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowAttackers
open ActivatedFlow ActivatedFlowWindows ActivatedWindowFrames

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities live priority)
  apply InteractionPass.advances g actions Valid live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ⦄
  by_cases combat : g.combat.length = 0
  · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
    apply priority_valid
    · simp [InteractionInvariant.HasPriority]
    · simp [InteractionControl.Window,cleared,phase]
    · exact valid.positive
    · simp [Quiet,cleared,phase]
    · exact valid.snapshot
  · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
    refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
    · intro _ _
      change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
      rw [domain.structural.protocol.active]
      rfl
    · simp [Quiet]
    · simp
    · intros; rfl

#print axioms passes
end ActivatedFlowAttackers
