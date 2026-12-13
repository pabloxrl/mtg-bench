import CombatIncrement
import CombatFinish

open Aeneas Aeneas.Std mtg_engine

namespace CombatAssign
open CombatSnapshot CombatIncrement CombatFinish CombatAllocation

def Effect (g : Game) (attacker blocker : U8) (r : Game) : Prop :=
  ∃ (i k : Usize) (c : Combat) (v : U16),
    g.combat.val[i.val]? = some c ∧ c.attacker = attacker ∧
    c.blockers.val[k.val]? = some blocker ∧ k.val < c.assigned.val.length ∧
    v.val = c.assigned.val[k.val]!.val + 1 ∧
    total c.assigned.val < CombatPending.attackPower g attacker ∧
    Advance {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} r

@[step] theorem assign {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (attacker blocker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Effect g attacker blocker r.2 ⦄ := by
  have hs := domain h
  have chosen : ∃ c ∈ g.combat.val, c.attacker = attacker ∧ blocker ∈ c.blockers.val ∧
      CombatPending.Pending g c := by
    rcases hm with ⟨_,rfl⟩ | ⟨i,c,hn,hc,rfl⟩
    · simp at ha
    · have hmem : ∃ b ∈ c.blockers.val, c.attacker = attacker ∧ b = blocker := by simpa using ha
      obtain ⟨b,hb,hatt,rfl⟩ := hmem
      obtain ⟨hi,d,hd,hdpending,_⟩ := hn
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      exact ⟨c,List.mem_of_getElem? hc,hatt,hb,he ▸ hdpending⟩
  obtain ⟨c,hc,hatt,hblock,hpending⟩ := chosen
  unfold Game.apply
  simp only [ho, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with CombatAssignMenu.menu g hs hp ho as ⟨available,havailable⟩
  have havail : Action.Assign attacker blocker ∈ available.val := by
    rcases havailable with ⟨hn,_⟩ | ⟨i,d,hn,hd,he⟩
    · exact False.elim (hn c hc hpending)
    · obtain ⟨hi,e,he',hep,hefirst⟩ := hn
      have hce : c = e := by
        -- Both pending scans choose the first incomplete record.
        rcases hm with ⟨hn,_⟩ | ⟨j,f,hj,hf,hacts⟩
        · exact False.elim (hn c hc hpending)
        · obtain ⟨hjbound,f',hf',hfp,hffirst⟩ := hj
          have hfe : f = f' := Option.some.inj (hf.symm.trans hf')
          have hcf : c = f := by
            have hmem : ∃ b ∈ f.blockers.val, f.attacker = attacker ∧ b = blocker := by simpa [hacts] using ha
            exact combat_unique h c hc f (List.mem_of_getElem? hf) (hatt.trans hmem.choose_spec.2.1.symm)
          have hij : i.val = j.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hffirst i.val hlt e he' hep
            · exact hefirst j.val hgt f' hf' hfp
          have hef' : e = f' := Option.some.inj (he'.symm.trans (hij ▸ hf'))
          exact hcf.trans (hfe.trans hef'.symm)
      have hde : d = e := Option.some.inj (hd.symm.trans he')
      have hdc : d = c := hde.trans hce.symm
      simp [he, hdc, ← hatt, hblock]
  rw [OpeningActions.contains_refines]
  simp only [alloc.vec.Vec.deref, Slice.from_val, havail, decide_true, ↓reduceIte, bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  step with CombatLookup.combat_index g attacker hs.combat_bound ⟨c,hc,hatt⟩ as ⟨i,hi,hid⟩
  step as ⟨found,back,hfound,hback⟩
  have hfc : found = c := by
    apply combat_unique h found (by rw [hfound]; exact List.getElem_mem _) c hc
    have he : found.attacker = attacker := by simpa [List.getElem?_eq_getElem hi, ← hfound] using hid
    exact he.trans hatt.symm
  rw [hfc]
  have hic : g.combat.val[i.val]? = some c := by simp [List.getElem?_eq_getElem hi, ← hfound, hfc]
  step with CombatAssignMenu.blocker_index c blocker (hs.references c hc).2.1 hblock as
    ⟨aid,bs,blocked,assigned,k,haid,hbs,hblocked,has,hk,hkb⟩
  subst aid bs blocked assigned
  have hka : k.val < c.assigned.val.length := by
    have he := (hs.references c hc).1
    change c.assigned.val.length = c.blockers.val.length at he
    omega
  step as ⟨old,backAssigned,hold,hbackAssigned⟩
  have holdbound : old.val ≤ 5 := by rw [hold]; exact assigned_point hs c hc k.val hka
  step as ⟨v,hv⟩
  have htotal : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
    rw [alloc.vec.Vec.set_val_eq]
    exact total_increment c.assigned.val k.val v hka (by simpa [hold] using hv)
  have hmid : Domain {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} := by
    apply domain_update hs i c hc (c.assigned.set k v)
    · simp [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq]
    · rw [htotal]; exact hpending.2
  simp only [hbackAssigned,hback]
  rw [← ho]
  step with advance _ hmid as ⟨r,hr⟩
  refine ⟨i,k,c,v,hic,hatt,hkb,hka,?_,?_,hr⟩
  · simpa [hold, getElem!_pos c.assigned.val k.val hka] using hv
  · simpa [hatt] using hpending.2

end CombatAssign
