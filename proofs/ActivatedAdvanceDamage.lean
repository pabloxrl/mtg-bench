import ActivatedAllocationFrame
import ActivatedAssignPlayer
import ActivatedAssignBlocker

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAdvanceDamage

theorem blockers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) : AdvancedBudget.blockersCount g g.combat.length ≤ 40 := by
  have bound := ActivatedCombatCapacity.blockers decks g domain.live.combat.turn.state.core.structural.inventory domain.live.combat.combat
  have length : ((g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers).length =
      (g.combat.val.map (fun c => c.blockers.length)).sum := by
    simp [List.length_flatMap,List.map_map,Function.comp_def,TwoDeck.combat,alloc.vec.Vec.length]
  rw [length] at bound
  simp only [alloc.vec.Vec.length] at bound
  simp only [AdvancedBudget.blockersCount,alloc.vec.Vec.length,List.take_length]
  omega

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ []) :
    Game.advance_damage g ⦃ r => InteractionCombatAdvance.Transition g r ∧ InteractionCombatClock.Valid r ⦄ := by
  exact InteractionCombatClock.advance g (ActivatedResolverDomain.resolve decks g domain live allocations)
    (AdvancedClock.window_decision g point (domain.live.life live)) phase snapshot
    (blockers decks g domain) (fun c hc => (allocations c hc).1)

theorem allocation_bound (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) (c : Combat) (member : c ∈ g.combat.val)
    (n : Nat) (bound : n ≤ CombatPending.attackPower g c.attacker) : n ≤ 23 := by
  have pending := ActivatedPendingDomain.pending decks g domain live allocations
  obtain ⟨p,hp,id,card,_⟩ := pending.attackers c member
  have lookup := CombatPending.power_lookup_domain pending p hp
  rw [← id,lookup] at bound
  have budget := (ActivatedCombatArithmetic.accumulation decks g domain.live).powerBudget g.active p hp
  have facts := AdvancedPending.power_facts p.card card
  rw [facts] at budget
  simp only [TwoDeck.combatPower,TwoDeck.permanent] at bound
  omega

@[step] theorem assigned (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (ActivatedAllocationFrame.allocated g i c xs face) ⦃ r =>
      InteractionCombatAdvance.Transition (ActivatedAllocationFrame.allocated g i c xs face) r ∧
      InteractionCombatClock.Valid r ⦄ := by
  have bounded := allocation_bound decks g domain live allocations c (List.mem_of_getElem? selected) _ sum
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
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ InteractionCombatClock.Valid r.2 ⦄ := by
  apply ActivatedAssignPlayer.assign decks g domain allocations phase point live attacker actions menu member InteractionCombatClock.Valid
  intro i c v selected sum
  apply WP.spec_mono (assigned decks g domain live allocations phase point snapshot i c selected c.assigned v rfl sum)
  exact fun _ h => h.2

@[step] theorem assign_blocker (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ InteractionCombatClock.Valid r.2 ⦄ := by
  apply ActivatedAssignBlocker.assign decks g domain allocations phase point live attacker blocker actions menu member InteractionCombatClock.Valid
  intro i c xs selected length sum
  apply WP.spec_mono (assigned decks g domain live allocations phase point snapshot i c selected xs c.assigned_player length sum)
  exact fun _ h => h.2

#print axioms assign_blocker
#print axioms assign_player
#print axioms blockers
#print axioms advance
#print axioms allocation_bound
#print axioms assigned
end ActivatedAdvanceDamage
