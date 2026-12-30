import SharedSafeCombat
import SharedAssignBlocker
import SharedAssignPlayer
import SharedAllocationFrame
import SharedDamageReadiness
import SharedTurnCombat
import SharedCombatLandExclusion
import SharedAllocations
import SharedFlowDamage
import SharedDamageResponse

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeAssignment

 abbrev Allocations := SharedAllocations.Valid

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : Allocations g) (live : g.outcome = none) (pending : g.triggers.pending.val = [])
    (point : g.priority_point = none) (phase : g.phase = .Damage) :
    Game.advance_damage g ⦃ r => SharedSafeState.Valid decks (SharedActionNormalize.state r) ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact SharedSafeCombat.advance decks g before combat assigned live flow.positive point phase flow.snapshot
    (flow.stack noPriority) (flow.mana noPriority)

@[step] theorem allocated (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : Allocations g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (pending : g.triggers.pending.val = []) (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (bounded : face.val + CombatAllocation.total xs.val ≤ SharedCombatBudget.potential g g.active c.attacker) :
    Game.advance_damage (SharedAllocationFrame.allocated g i c xs face)
      ⦃ r => SharedSafeState.Valid decks (SharedActionNormalize.state r) ⦄ := by
  let next := SharedAllocationFrame.allocated g i c xs face
  have core := SharedAllocationFrame.core decks g before i c xs face
  have membership := SharedAllocationFrame.membership g combat i c selected xs face length
  have assignments := SharedAllocationFrame.allocations g assigned i c selected xs face length bounded
  exact SharedSafeCombat.advance decks next core membership assignments live positive point phase snapshot empty mana

@[step] theorem blocker (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : Allocations g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid decks r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions (.Assign attacker blocker) live menu member (by simp [TriggerMenu.PlacementChoice])
  have ready := SharedDamageReadiness.ready decks g before combat live positive point assigned
  have bounds := SharedCombatAdvance.assigned_bound g ready
  have entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧ c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 41 := by
    intro c hc
    exact ⟨(ready.entries c hc).1,(assigned c hc).1,(bounds c hc).2⟩
  have model := SharedDamageMenu.menu g ready.boards ready.unique ready.cards ready.powerBounds ready.toughness
    ready.combats entries phase live point pending
  rw [menu,WP.spec_ok] at model
  apply SharedAssignBlocker.assign_detailed g ready.combats
    (fun c hc d hd equal => List.inj_on_of_nodup_map ready.attackers hc hd equal) entries live attacker blocker actions menu model member (SharedSafeState.Valid decks)
  intro i c k v selected identity blockSelected index increment bounded
  exact allocated decks g before combat flow assigned live positive point phase snapshot pending empty mana reset active
    i c selected (c.assigned.set k v) c.assigned_player
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) bounded

@[step] theorem player (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : Allocations g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid decks r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions (.AssignPlayer attacker) live menu member (by simp [TriggerMenu.PlacementChoice])
  have ready := SharedDamageReadiness.ready decks g before combat live positive point assigned
  have bounds := SharedCombatAdvance.assigned_bound g ready
  have entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧ c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 41 := by
    intro c hc
    exact ⟨(ready.entries c hc).1,(assigned c hc).1,(bounds c hc).2⟩
  have model := SharedDamageMenu.menu g ready.boards ready.unique ready.cards ready.powerBounds ready.toughness
    ready.combats entries phase live point pending
  rw [menu,WP.spec_ok] at model
  apply SharedAssignPlayer.assign_detailed g ready.combats
    (fun c hc d hd equal => List.inj_on_of_nodup_map ready.attackers hc hd equal)
    (fun c hc => (bounds c hc).2) live attacker actions menu model member (SharedSafeState.Valid decks)
  intro i c v selected identity permitted increment bounded
  exact allocated decks g before combat flow assigned live positive point phase snapshot pending empty mana reset active
    i c selected c.assigned v rfl bounded

#print axioms advance
#print axioms allocated
#print axioms blocker
#print axioms player
end SharedSafeAssignment
