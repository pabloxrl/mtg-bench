import InteractionEndCombat
import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEndCombatInvariant

/-- Closing post-damage priority preserves the pending-draw budget as well as
    the board, inventory and life-clock invariants. -/
@[step] theorem after_damage {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .AfterDamage) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionEndCombat.after_damage h.toInv phase point live passed empty)
  rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
  refine ⟨ok,InteractionEndCombat.ended_preserves h.toInv phase point live pool,?_,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  change TurnState.DrawBudget (InteractionEndCombatState.endCombat (TwoDeck.abstract g))
  exact InteractionEndCombatState.end_draws h.draws (by simp [TwoDeck.abstract,TwoDeck.priorityPoint,point])

/-- Both players passing end-of-combat priority enters the second main phase
    with an empty combat record and the full turn invariant. -/
@[step] theorem end_combat {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .EndCombat) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionEndCombat.end_combat h.toInv phase point live passed empty)
  rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
  refine ⟨ok,InteractionEndCombat.finished_preserves h.toInv phase point live empty pool,?_,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  change TurnState.DrawBudget (InteractionEndCombatState.finished (TwoDeck.abstract g))
  exact InteractionEndCombatState.finish_draws h.draws (by simp [TwoDeck.abstract,TwoDeck.priorityPoint,point])

end InteractionEndCombatInvariant
