import InteractionCombatAdvance
import AdvancedEffectFacts

open Aeneas Aeneas.Std mtg_engine
namespace TriggerLegacyCombat

/-- The legacy combat relation retains the captured batch through deaths and pruning. -/
theorem transition {g r : Game} (h : InteractionCombatAdvance.Transition g r) :
    r.triggers = g.triggers := by
  cases h with
  | pending => rfl
  | terminal resolved _ effect _ =>
    rw [AdvancedEffectFacts.frame effect]
    rfl
  | normal resolved pruned _ effect _ _ frame _ =>
    rw [frame,AdvancedEffectFacts.frame effect]
    rfl
  | early resolved pruned _ effect _ _ frame _ =>
    rw [frame,AdvancedEffectFacts.frame effect]
    rfl

@[step] theorem advance (g : Game) (h : AdvancedResolve.Domain g)
    (allocations : ∀ c ∈ g.combat.val,
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 23) :
    Game.advance_damage g ⦃ r => r.triggers = g.triggers ⦄ := by
  apply WP.spec_mono (InteractionCombatAdvance.advance g h allocations)
  exact fun _ result => transition result

#print axioms transition
#print axioms advance
end TriggerLegacyCombat
