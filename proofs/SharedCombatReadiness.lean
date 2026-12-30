import SharedCombatResolve
import SharedCombatDomain
import SharedRecipeReadiness
import SharedCombatClock
import SharedStable
import ActivatedDrawClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatReadiness

/-- The arithmetic and zone premises of combat resolution come from the
initialized recipe core. Combat control and stable life/damage bounds remain
explicit until the corresponding action invariant is closed. -/
theorem resolution (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g)
    (life : ∀ player, (AdvancedResolve.seatAt g player).life.val ≤ 40000)
    (marks : ∀ player, ∀ p ∈ (AdvancedResolve.seatAt g player).board.val, p.damage.val ≤ 647)
    (combats : g.combat.length ≤ 240)
    (entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 41 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 41)
    (attackers : (g.combat.val.map Combat.attacker).Nodup)
    (blockers : (SharedCombatBudget.blockerIds g g.combat.length).Nodup)
    (assigned : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤
        SharedCombatBudget.potential g g.active c.attacker) : SharedCombatResolve.Domain g := by
  have deaths := SharedRecipeReadiness.deaths decks g core
  refine ⟨SharedCombatDomain.blockers decks g core,?_,?_,life,marks,combats,entries,
    attackers,blockers,?_,assigned,deaths.room⟩
  · intro player
    cases player
    · exact deaths.toughness 0
    · exact deaths.toughness 1
  · intro player
    cases player
    · exact deaths.graves 0
    · exact deaths.graves 1
  · intro player
    apply SharedPowerBound.seat decks g core.inventory core.resources.1 core.recipe player
    · cases player
      · exact core.board 0
      · exact core.board 1
    · intro p hp
      have bound := SharedTemporaryBounds.bounded decks g core.inventory core.temporary
      cases player
      · exact (bound 0 p hp).1
      · exact (bound 1 p hp).1
    · exact SharedTemporaryBounds.board_power decks g core.inventory core.temporary player

/-- Stable-state and initialized clock conditions discharge numeric life and
marked-damage premises. Combat references and assignments remain control-flow
obligations, rather than consequences of a finite physical deck. -/
theorem stable_resolution (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g)
    (clock : SharedCombatClock.WindowValid g) (draws : ActivatedDrawClock.Bounded g)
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
  have life := SharedCombatClock.life_domain g (SharedCombatClock.window_decision g point clock) positive (by omega)
  have marks := SharedStable.marks decks g core stable lands
  apply resolution decks g core life _ combats entries attackers blockers assigned
  intro player
  cases player
  · exact marks 0
  · exact marks 1

#print axioms stable_resolution
#print axioms resolution
end SharedCombatReadiness
