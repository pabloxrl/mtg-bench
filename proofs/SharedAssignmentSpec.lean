import SharedAssignmentCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedAssignmentSpec

/-- One point is assigned to the selected blocker, then the actual shared
combat transition runs and captured trigger ownership selects the next actor. -/
def Blocker (g : Game) (attacker blocker : U8) (r : Game) : Prop :=
  ∃ (i : Usize) (c : Combat) (k : Usize) (v : U16) (after : Game),
    g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧ c.blockers.val[k.val]? = some blocker ∧
    k.val < c.assigned.val.length ∧ v.val = c.assigned.val[k.val]!.val + 1 ∧
    SharedCombatAdvance.Transition (SharedAllocationFrame.allocated g i c (c.assigned.set k v) c.assigned_player) after ∧
    r = SharedActionNormalize.state after

/-- Trample/player allocation retains all other assignments and uses the
current independently computed assignment-permission relation. -/
def Player (g : Game) (attacker : U8) (r : Game) : Prop :=
  ∃ (i : Usize) (c : Combat) (v : U16) (after : Game),
    g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧ SharedTrample.permitted g c = true ∧
    v.val = c.assigned_player.val + 1 ∧
    SharedCombatAdvance.Transition (SharedAllocationFrame.allocated g i c c.assigned v) after ∧
    r = SharedActionNormalize.state after

@[step] theorem advance (decks : mtg_engine.Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (bounded : face.val + CombatAllocation.total xs.val ≤ SharedCombatBudget.potential g g.active c.attacker) :
    Game.advance_damage (SharedAllocationFrame.allocated g i c xs face)
      ⦃ r => SharedCombatAdvance.Transition (SharedAllocationFrame.allocated g i c xs face) r ⦄ := by
  have core := SharedAllocationFrame.core decks g before i c xs face
  have membership := SharedAllocationFrame.membership g combat i c selected xs face length
  have allocations := SharedAllocationFrame.allocations g assigned i c selected xs face length bounded
  have ready := SharedDamageReadiness.ready decks _ core membership live positive point allocations
  apply WP.spec_mono (SharedCombatAdvance.advance decks _ core.toDefined ready)
  exact fun r h => h.1

@[step] theorem blocker (decks : mtg_engine.Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker blocker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Assign attacker blocker ∈ actions.val) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Blocker g attacker blocker r.2 ⦄ := by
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
    (fun c hc d hd equal => List.inj_on_of_nodup_map ready.attackers hc hd equal) entries live attacker blocker actions menu model member (Blocker g attacker blocker)
  intro i c k v selected identity blockSelected index increment bounded
  apply WP.spec_mono (advance decks g before combat assigned live positive point phase
    i c selected (c.assigned.set k v) c.assigned_player
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) bounded)
  exact fun after effect => ⟨i,c,k,v,after,selected,identity,blockSelected,index,increment,effect,rfl⟩

@[step] theorem player (decks : mtg_engine.Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g) (flow : ActivatedFlow.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active)
    (attacker : U8) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.AssignPlayer attacker ∈ actions.val) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Player g attacker r.2 ⦄ := by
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
    (fun c hc => (bounds c hc).2) live attacker actions menu model member (Player g attacker)
  intro i c v selected identity permitted increment bounded
  apply WP.spec_mono (advance decks g before combat assigned live positive point phase
    i c selected c.assigned v rfl bounded)
  exact fun after effect => ⟨i,c,v,after,selected,identity,permitted,increment,effect,rfl⟩

#print axioms advance
#print axioms blocker
#print axioms player
end SharedAssignmentSpec
