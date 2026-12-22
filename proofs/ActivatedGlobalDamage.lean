import ActivatedGlobalPriority

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalDamage
open ActivatedGlobal

theorem closed (g r : Game) (phase : g.phase = .Damage)
    (step : InteractionCombatAdvance.Transition g r) : r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom := by
  cases step with
  | pending _ _ => simp [phase]
  | terminal => simp [InteractionCombatAdvance.finished]
  | normal resolved pruned _ effect _ _ frame _
  | early resolved pruned _ effect _ _ frame _ =>
    have oldPhase : resolved.phase = g.phase := (AdvancedClock.effect_frames effect).2.1
    simp only [InteractionCombatAdvance.opened]
    rw [frame]
    simp [AdvancedClock.nextStep,oldPhase,phase]

@[step] theorem advance (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => Inv decks r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance (playerDecks decks) g h.state live h.allocations phase point h.flow.snapshot)
  intro r result alive
  have domain := ActivatedDamageClosure.transition (playerDecks decks) g r h.state live h.allocations point h.flow.snapshot result.1 result.2 alive
  have phaseClosed := closed g r phase result.1
  refine ⟨domain.1,ActivatedFlowDamage.transition g r h.flow phase result.1,domain.2.1,
    ActivatedDamageResponse.transition g r phase point result.1,?_⟩
  intro opening
  rcases opening with m | b
  · exact False.elim (phaseClosed.1 m)
  · exact False.elim (phaseClosed.2 b)

theorem allocated (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Live decks (ActivatedAllocationFrame.allocated g i c xs face) := by
  have bounded := ActivatedAdvanceDamage.allocation_bound (playerDecks decks) g h.state live h.allocations c (List.mem_of_getElem? selected) _ sum
  have source : face.val + CombatAllocation.total xs.val ≤ AdvancedBudget.potential g g.active c.attacker := sum
  refine ⟨ActivatedAllocationFrame.preserves (playerDecks decks) g h.state i c selected xs face length,
    ActivatedFlowDamage.allocated g h.flow phase i c xs face,
    ActivatedAllocations.assigned g h.allocations i c xs face bounded source,?_,?_⟩
  · intro required
    simp [ActivatedDamageResponse.Required,ActivatedAllocationFrame.allocated,
      InteractionInvariant.HasPriority,point,phase] at required
  · intro opening
    simp [ActivatedAllocationFrame.allocated,phase] at opening

@[step] theorem assigned (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (ActivatedAllocationFrame.allocated g i c xs face) ⦃ r => Inv decks r ⦄ :=
  advance decks _ (allocated decks g h live phase point i c selected xs face length sum) live phase point

@[step] theorem assign_player (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply ActivatedAssignPlayer.assign (playerDecks decks) g h.state h.allocations phase point live attacker actions menu member (Inv decks)
  intro i c v selected sum
  exact assigned decks g h live phase point i c selected c.assigned v rfl sum

@[step] theorem assign_blocker (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply ActivatedAssignBlocker.assign (playerDecks decks) g h.state h.allocations phase point live attacker blocker actions menu member (Inv decks)
  intro i c xs selected length sum
  exact assigned decks g h live phase point i c selected xs c.assigned_player length sum

#print axioms advance
#print axioms assigned
#print axioms assign_player
#print axioms assign_blocker
end ActivatedGlobalDamage
