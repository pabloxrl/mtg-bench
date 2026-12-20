import InteractionEndCombat
import CombatReach

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEndCombatReach
open InteractionEndCombat CombatReach

/-- Two explicit legal passes advance post-damage priority to end of combat. -/
theorem after_damage {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .AfterDamage) (live : g.outcome = none)
    (first : g.priority.passed = false) (empty : g.stack.val = []) :
    Reach Game.apply 2 g (fun r => DeploymentInvariant.Inv decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = ended g pool) := by
  refine ⟨.Pass,WP.spec_mono (InteractionWaitInvariant.passes_state h phase
    (by simp [InteractionInvariant.HasPriority,point]) live first) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hw,rfl⟩
  refine ⟨ok,.Pass,WP.spec_mono (InteractionEndCombat.after_damage hw phase point live rfl empty) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
  exact ⟨ok,ended_preserves hw phase point live pool,pool,zero,rfl⟩

/-- End-of-combat priority ends only after both players pass. -/
theorem end_combat {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .EndCombat) (live : g.outcome = none)
    (first : g.priority.passed = false) (empty : g.stack.val = []) :
    Reach Game.apply 2 g (fun r => DeploymentInvariant.Inv decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = finished g pool) := by
  refine ⟨.Pass,WP.spec_mono (InteractionWaitInvariant.passes_state h phase
    (by simp [InteractionInvariant.HasPriority,point]) live first) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hw,rfl⟩
  refine ⟨ok,.Pass,WP.spec_mono (InteractionEndCombat.end_combat hw phase point live rfl empty) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
  exact ⟨ok,finished_preserves hw phase point live empty pool,pool,zero,rfl⟩

/-- The deterministic no-response policy makes four actual pass decisions from
    post-damage priority to the second main phase, emptying pools at both boundaries. -/
theorem complete {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .AfterDamage) (live : g.outcome = none)
    (first : g.priority.passed = false) (empty : g.stack.val = []) :
    Reach Game.apply 4 g (fun r => DeploymentInvariant.Inv decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r = finished g pool) := by
  apply CombatReach.bind (n := 2) (m := 2) (after_damage h phase point live first empty)
  rintro middle ⟨hm,pool,zero,rfl⟩
  apply CombatReach.mono (end_combat hm phase rfl live rfl empty)
  rintro after ⟨ha,pool',zero',rfl⟩
  exact ⟨ha,pool',zero',rfl⟩

end InteractionEndCombatReach
