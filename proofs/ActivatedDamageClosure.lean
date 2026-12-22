import ActivatedCombatWindow

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamageClosure

/-- Continuing states retain every condition needed for another decision.
    Terminal states have no subsequent allocation or activation obligation. -/
def Continuing (decks : Player → cards.Deck) (g : Game) : Prop :=
  g.outcome = none → ActivatedTightPriority.Domain decks g ∧
    ActivatedResolverDomain.Allocations g ∧
    (g.first_damage_step = true → g.early_participants.val ≠ [])

theorem transition (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (step : InteractionCombatAdvance.Transition g r) (life : InteractionCombatClock.Valid r) :
    Continuing decks r := by
  cases step with
  | pending i pending => exact fun _ => ⟨domain,allocations,snapshot⟩
  | terminal resolved pending effect over =>
    intro outcome
    exact False.elim (over outcome)
  | normal resolved pruned pending effect alive normal frame shape =>
    have checked := ActivatedCombatWindow.window decks g resolved pruned .AfterDamage domain live point effect frame shape life
    intro _
    refine ⟨checked.state,ActivatedAllocations.bounds _ checked.zero,?_⟩
    change pruned.first_damage_step = true → _
    rw [frame]
    simp [AdvancedClock.nextStep]
  | early resolved pruned pending effect alive first frame shape =>
    have checked := ActivatedCombatWindow.window decks g resolved pruned .AfterFirstDamage domain live point effect frame shape life
    intro _
    refine ⟨checked.state,ActivatedAllocations.bounds _ checked.zero,?_⟩
    change pruned.first_damage_step = true → _
    rw [frame]
    simp [AdvancedClock.nextStep]

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) :
    Game.advance_damage g ⦃ r => Continuing decks r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance decks g domain live allocations phase point snapshot)
  exact fun r h => transition decks g r domain live allocations point snapshot h.1 h.2

@[step] theorem assigned (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (ActivatedAllocationFrame.allocated g i c xs face) ⦃ r => Continuing decks r ⦄ := by
  have bounded := ActivatedAdvanceDamage.allocation_bound decks g domain live allocations c (List.mem_of_getElem? selected) _ sum
  have source : face.val + CombatAllocation.total xs.val ≤ AdvancedBudget.potential g g.active c.attacker := sum
  have assigned := ActivatedAllocations.assigned g allocations i c xs face bounded source
  exact advance decks (ActivatedAllocationFrame.allocated g i c xs face)
    (ActivatedAllocationFrame.preserves decks g domain i c selected xs face length) live assigned phase point snapshot

@[step] theorem assign_player (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Continuing decks r.2 ⦄ := by
  apply ActivatedAssignPlayer.assign decks g domain allocations phase point live attacker actions menu member (Continuing decks)
  intro i c v selected sum
  exact assigned decks g domain live allocations phase point snapshot i c selected c.assigned v rfl sum

@[step] theorem assign_blocker (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Continuing decks r.2 ⦄ := by
  apply ActivatedAssignBlocker.assign decks g domain allocations phase point live attacker blocker actions menu member (Continuing decks)
  intro i c xs selected length sum
  exact assigned decks g domain live allocations phase point snapshot i c selected xs c.assigned_player length sum

#print axioms transition
#print axioms advance
#print axioms assign_player
#print axioms assign_blocker
end ActivatedDamageClosure
