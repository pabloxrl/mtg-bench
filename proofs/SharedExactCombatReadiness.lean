import SharedCombatReadiness
import SharedExactClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactCombatReadiness
open SharedCombatReadiness

/-- The correlated 388-per-turn clock discharges the same runtime arithmetic
premises without changing the combat decision and assignment obligations. -/
theorem ready (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g)
    (clock : SharedExactClock.WindowValid g) (draws : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (positive : 1 ≤ g.turn.val) (point : g.priority_point = none)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combats : g.combat.length ≤ 240)
    (entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 41 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 41)
    (attackers : (g.combat.val.map Combat.attacker).Nodup)
    (blockers : (SharedCombatBudget.blockerIds g g.combat.length).Nodup)
    (assigned : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤
        SharedCombatBudget.potential g g.active c.attacker) : SharedCombatResolve.Domain g := by
  have turn := ActivatedDrawClock.turn_bound g draws live
  have life := SharedExactClock.life_domain g (SharedExactClock.window_decision g point clock) positive (by omega)
  have marks := SharedStable.marks decks g core stable lands
  apply resolution decks g core life _ combats entries attackers blockers assigned
  intro player
  cases player
  · exact marks 0
  · exact marks 1


#print axioms ready
end SharedExactCombatReadiness
