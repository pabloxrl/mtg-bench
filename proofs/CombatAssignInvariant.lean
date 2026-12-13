import CombatFinishInvariant
import CombatAssign
import CombatAssignState

open Aeneas Aeneas.Std mtg_engine

namespace CombatInvariant
open CombatSnapshot CombatIncrement CombatResolutionInvariant CombatLandDamage CombatAllocation

theorem damage_actor {decks g} (h : Inv decks g) (hp : g.phase = .Damage) : g.actor = g.active := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h14,_,_,_,_,_,_,_⟩
  have he := (h14 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2
  have hn : TwoDeck.player g.actor = TwoDeck.player g.active := by
    simpa [TwoDeck.abstract,TwoDeck.phase,hp] using he
  cases ha : g.actor <;> cases hb : g.active <;> simp_all [TwoDeck.player]

theorem abstract_assign (g : Game) (i : Usize) (c : Combat) (assigned : alloc.vec.Vec U16) :
    TwoDeck.abstract {g with combat := g.combat.set i {c with assigned}} =
      CombatState.assign (TwoDeck.abstract g) i.val (TwoDeck.combat c) (assigned.val.map UScalar.val) := by
  simp [TwoDeck.abstract,CombatState.assign,alloc.vec.Vec.set_val_eq,List.map_set,TwoDeck.combat]

@[step] theorem assign_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have hd := domain h
  have hac := damage_actor h hp
  apply WP.spec_mono (CombatAssign.assign h hp ho attacker blocker actions hm ha)
  rintro ⟨ok,r⟩ ⟨hok,i,k,c,v,hic,hatt,hkb,hka,hv,hpower,he⟩
  have hc : c ∈ g.combat.val := List.mem_of_getElem? hic
  have htotal : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
    rw [alloc.vec.Vec.set_val_eq]
    exact total_increment c.assigned.val k.val v hka (by simpa [getElem!_pos c.assigned.val k.val hka] using hv)
  have hsum : total (c.assigned.set k v).val ≤ CombatPending.attackPower g c.attacker := by
    rw [htotal,hatt]; omega
  have hmid := domain_update hd i c hc (c.assigned.set k v)
    (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hsum
  have hprepared : {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} =
      prepare g (g.combat.set i {c with assigned := c.assigned.set k v}) := by
    simp only [prepare,hp,hac]
  refine ⟨hok,?_⟩
  rcases he with ⟨hn,he⟩ | ⟨n,hn,rfl⟩
  · rw [hprepared] at he hmid
    apply effect_valid h (Or.inr hp) ho _ hmid ?_ r he
    intro player p hp hl
    have hz := (land_excluded h player p hp hl).update i c hc (c.assigned.set k v)
    rw [hprepared] at hz
    exact hz
  · have hw := pending_witness hmid.toDomain hn
    have heq := abstract_assign g i c (c.assigned.set k v)
    refine ⟨?_,h.budget⟩
    rw [heq]
    apply CombatState.assign_valid h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,hp]) i.val (TwoDeck.combat c)
      (by simp [TwoDeck.abstract,List.getElem?_map,hic]) ((c.assigned.set k v).val.map UScalar.val)
    · have hlen := (hd.references c hc).1
      simpa [TwoDeck.combat,alloc.vec.Vec.set_val_eq] using hlen
    · intro a ha hid
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      have hid' : p.id = c.attacker := by change p.id.val = c.attacker.val at hid; scalar_tac
      have he := CombatPending.power_lookup_domain hd.toDomain p hp
      simpa only [← hid',he,total,TwoDeck.permanent] using hsum
    · rw [heq] at hw
      obtain ⟨d,hd,hb,a,ha,hid,hs⟩ := hw
      exact ⟨d,hd,a,ha,hid,hb,hs⟩

end CombatInvariant
