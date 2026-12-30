import SharedDamageStage
import AdvancedAllocationProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedAssignmentProgress
open SharedDamageStage

theorem increments (g : Game) (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16)
    (selected : g.combat.val[i.val]? = some c)
    (added : face.val + CombatAllocation.total xs.val = c.assigned_player.val + CombatAllocation.total c.assigned.val + 1) :
    assigned (SharedAllocationFrame.allocated g i c xs face) = assigned g + 1 :=
  AdvancedAllocationTargets.assigned_update g i c selected xs face added

@[step] theorem blocker (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Changed g r.2 ⦄ := by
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
    (fun c hc d hd equal => List.inj_on_of_nodup_map ready.attackers hc hd equal) entries live attacker blocker actions menu model member (Changed g)
  intro i c k v selected identity blockSelected index increment bounded
  apply SharedDamageStage.advance decks g before combat assigned live positive point phase
    i c selected (c.assigned.set k v) c.assigned_player
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) bounded
  apply increments g i c (c.assigned.set k v) c.assigned_player selected
  have added := CombatIncrement.total_increment c.assigned.val k.val v index
    (by simpa only [_root_.getElem!_pos c.assigned.val k.val index] using increment)
  simpa only [alloc.vec.Vec.set_val_eq,added,Nat.add_assoc]

@[step] theorem player (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Changed g r.2 ⦄ := by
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
    (fun c hc => (bounds c hc).2) live attacker actions menu model member (Changed g)
  intro i c v selected identity permitted increment bounded
  apply SharedDamageStage.advance decks g before combat assigned live positive point phase
    i c selected c.assigned v rfl bounded
  apply increments g i c c.assigned v selected
  omega


#print axioms increments
#print axioms blocker
#print axioms player
end SharedAssignmentProgress
