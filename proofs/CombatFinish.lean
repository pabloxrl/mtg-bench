import AdvancedFinish

open Aeneas Aeneas.Std mtg_engine
namespace CombatFinish

/-- One required damage step ends at its explicit response window. -/
abbrev Advance := AdvancedAdvance.Transition

/-- Finishing blocker declarations begins the response window before damage. -/
def Started (g r : Game) : Prop := r = InteractionCombatAdvance.opened g .AfterBlockers

@[step] theorem advance (g : Game) (h : AdvancedAdvance.Domain g) :
    Game.advance_damage g ⦃ r => Advance g r ∧ InteractionCombatClock.Valid r ⦄ :=
  AdvancedAdvance.advance g h

@[step] theorem finish_blocks (g : Game) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.FinishBlocks ∈ actions.val) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Started g r.2 ⦄ :=
  AdvancedFinish.finish_blocks g actions live menu member

end CombatFinish
