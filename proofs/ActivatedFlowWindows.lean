import ActivatedFlowPriority

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowWindows
open ActivatedFlow ActivatedWindowFrames

theorem priority_valid (g : Game) (priority : InteractionInvariant.HasPriority g)
    (window : InteractionControl.Window g) (positive : 1 ≤ g.turn.val)
    (quiet : Quiet g.phase → g.combat.val = [])
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) : Valid g := by
  have noDecision : g.priority_point = none →
      ¬ (g.phase = .Attack ∨ g.phase = .Block ∨ g.phase = .Damage ∨ g.phase = .Cleanup) := by
    intro point
    have main : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases main with main | main <;> simp [main]
  refine ⟨⟨window,?_⟩,positive,quiet,fun h => False.elim (h priority),
    fun h => False.elim (h priority),?_,?_,snapshot⟩
  · intro point phase; exact False.elim (noDecision point phase)
  · intro point phase
    apply False.elim
    apply noDecision point
    rcases phase with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro point phase
    exact False.elim (noDecision point (Or.inr (Or.inl phase)))

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    rcases phase with phase | phase
    · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · simp [InteractionControl.Window,cleared,phase]
      · exact valid.positive
      · simp [Quiet]
      · exact valid.snapshot
    · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · simp [InteractionControl.Window,cleared,phase]
      · exact valid.positive
      · intro _
        exact valid.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))
      · exact valid.snapshot


@[step] theorem simple (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    rcases window with point | point | point | point
    · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · trivial
      · exact valid.positive
      · intro _
        have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using valid.compatible.window
        exact valid.quiet (Or.inr (Or.inr (Or.inl phase)))
      · exact valid.snapshot
    · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
      · intro _ _
        change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
        rw [domain.structural.protocol.active]
      · simp [Quiet]
      · intros; rfl
      · simp
    · simp only [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · have phase : g.phase = .Damage := by simpa [InteractionControl.Window,point] using valid.compatible.window
        simp [InteractionControl.Window,phase]
      · exact valid.positive
      · exact valid.quiet
      · exact valid.snapshot
    · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
      refine ⟨?_,domain.structural.triggers_empty⟩
      apply priority_valid
      · simp [InteractionInvariant.HasPriority]
      · trivial
      · exact valid.positive
      · intros; rfl
      · simp


#print axioms simple
#print axioms priority_valid
#print axioms main
end ActivatedFlowWindows
