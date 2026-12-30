import ActivatedAllocationFrame
import TriggerLegacyCombat
import CombatIncrement

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAssignBlocker
open CombatAllocation CombatSnapshot CombatIncrement

/-- Actual point assignment, with the following damage transition kept as an
    explicit composition obligation until damage-result preservation is proved. -/
@[step] theorem assign_detailed (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (allocations : ActivatedResolverDomain.Allocations g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) (P : Game → Prop)
    (advance : ∀ (i : Usize) (c : Combat) (k : Usize) (v : U16),
      g.combat.val[i.val]? = some c → c.attacker = attacker → c.blockers.val[k.val]? = some blocker →
      k.val < c.assigned.val.length → v.val = c.assigned.val[k.val]!.val + 1 →
      c.assigned_player.val + CombatAllocation.total (c.assigned.set k v).val ≤ CombatPending.attackPower g c.attacker →
      Game.advance_damage {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} ⦃ r => P r ⦄) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ P r.2 ⦄ := by
  have hs := ActivatedAssignmentDomain.snapshot decks g domain ho allocations
  have chosen : ∃ c ∈ g.combat.val, c.attacker = attacker ∧
      blocker ∈ c.blockers.val ∧ CombatPending.Pending g c := by
    rcases hm with ⟨_,rfl⟩ | ⟨i,c,hn,hc,rfl⟩
    · simp at ha
    · have hmem := (CombatAssignMenu.assign_mem g c attacker blocker).mp ha
      obtain ⟨_,d,hd,hpend,_⟩ := hn
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      exact ⟨c,List.mem_of_getElem? hc,hmem.1,hmem.2,he ▸ hpend⟩
  obtain ⟨c,hc,hatt,hblock,hpending⟩ := chosen
  unfold Game.apply
  simp only [ho,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  step with CombatAssignMenu.menu g hs hp ho point domain.live.combat.turn.state.core.structural.triggers_empty as ⟨available,havailable⟩
  have havail : Action.Assign attacker blocker ∈ available.val := by
    rw [← CombatAssignMenu.unique hm havailable]
    exact ha
  rw [OpeningActions.contains_refines]
  simp only [alloc.vec.Vec.deref,Slice.from_val,havail,decide_true,↓reduceIte,bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  step with CombatLookup.combat_index g attacker hs.combat_bound ⟨c,hc,hatt⟩ as ⟨i,hi,hid⟩
  step as ⟨found,back,hfound,hback⟩
  have hfc : found = c := by
    apply ActivatedAssignmentDomain.unique g domain.live.combat.combat found c (by rw [hfound]; exact List.getElem_mem _) hc
    have he : found.attacker = attacker := by simpa [List.getElem?_eq_getElem hi,← hfound] using hid
    exact he.trans hatt.symm
  rw [hfc]
  have hic : g.combat.val[i.val]? = some c := by simp [List.getElem?_eq_getElem hi,← hfound,hfc]
  step with CombatAssignMenu.blocker_index c blocker (hs.references c hc).2.1 hblock as
    ⟨aid,bs,blocked,assigned,face,k,haid,hbs,hblocked,has,hface,hk,hkb⟩
  subst aid bs blocked assigned face
  have hka : k.val < c.assigned.val.length := by
    have he := (hs.references c hc).1
    change c.assigned.val.length = c.blockers.val.length at he
    omega
  step as ⟨old,backAssigned,hold,hbackAssigned⟩
  have holdbound : old.val ≤ 23 := by rw [hold]; exact assigned_point hs c hc k.val hka
  step as ⟨v,hv⟩
  have htotal : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
    rw [alloc.vec.Vec.set_val_eq]
    exact total_increment c.assigned.val k.val v hka (by simpa [hold] using hv)
  have hsum : c.assigned_player.val + total (c.assigned.set k v).val ≤ CombatPending.attackPower g c.attacker := by
    have hb := hpending.2.1
    omega
  simp only [hbackAssigned,hback]
  rw [← ho]
  have resolver := ActivatedAllocationFrame.resolver decks g domain ho allocations i c hic (c.assigned.set k v) c.assigned_player
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hsum
  have totals := ActivatedAllocationFrame.allocations_after decks g domain ho allocations i c hic (c.assigned.set k v) c.assigned_player
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hsum
  have capture := TriggerLegacyCombat.advance _ resolver (fun entry member => (totals entry member).1)
  change WP.spec (do let after ← Game.advance_damage {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}}; _) _
  step with WP.spec_and (advance i c k v hic hatt hkb hka (by simpa [getElem!_pos c.assigned.val k.val hka,hold] using hv) hsum) capture as ⟨after,preserved,captured⟩
  have pending : after.triggers.pending.val = [] := by
    rw [captured]
    exact domain.live.combat.turn.state.core.structural.triggers_empty
  simp only [TriggerPlacement.empty_actor_eq _ pending, bind_ok]
  split <;> simp only [WP.spec_ok]
  all_goals exact ⟨True.intro,preserved⟩

@[step] theorem assign (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (allocations : ActivatedResolverDomain.Allocations g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) (P : Game → Prop)
    (advance : ∀ (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16), g.combat.val[i.val]? = some c → xs.length = c.assigned.length →
      c.assigned_player.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker →
      Game.advance_damage {g with combat := g.combat.set i {c with assigned := xs}} ⦃ r => P r ⦄) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ P r.2 ⦄ := by
  apply assign_detailed decks g domain allocations hp point ho attacker blocker actions hm ha P
  intro i c k v selected _ _ _ _ bounded
  exact advance i c (c.assigned.set k v) selected (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) bounded

#print axioms assign_detailed
#print axioms assign
end ActivatedAssignBlocker
