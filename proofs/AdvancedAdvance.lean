import AdvancedStepDomain
import AdvancedSurvivorBudget
import InteractionCombatClock

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAdvance
open AdvancedResolve AdvancedClock AdvancedPreservation AdvancedStepDomain AdvancedPending AdvancedSurvivors

structure Domain (g : Game) : Prop extends toResolve : AdvancedResolve.Domain g where
  life_clock : LifeValid g
  turn_min : 1 ≤ g.turn.val
  turn_max : g.turn.val ≤ 83
  phase : g.phase = .Damage
  snapshot : g.first_damage_step = true → g.early_participants.val ≠ []
  capacity : ∀ p, (seatAt g p).graveyard.length + (seatAt g p).board.length ≤ 40
  effective_toughness : ∀ player, ∀ p ∈ (board g player).val,
    ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 241
  lands_outside : ∀ player, ∀ p ∈ (board g player).val, AdvancedStepDomain.Land p → AdvancedNoncombat.Outside g p.id
  blockers_count : AdvancedBudget.blockersCount g g.combat.length ≤ 40
  allocations : ∀ c ∈ g.combat.val, c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 23

def Pruned (first second : Game) : Prop :=
  second = {nextStep first with combat := second.combat} ∧
  second.combat.val.map TwoDeck.combat = entries (nextStep first) first.combat.val

/-- The shared runtime relation includes the real response windows. -/
abbrev Transition := InteractionCombatAdvance.Transition

@[step] theorem advance (g : Game) (h : Domain g) :
    Game.advance_damage g ⦃ r => Transition g r ∧ InteractionCombatClock.Valid r ⦄ :=
  InteractionCombatClock.advance g h.toResolve h.life_clock h.phase h.snapshot
    h.blockers_count h.allocations

end AdvancedAdvance
