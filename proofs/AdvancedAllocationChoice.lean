import AdvancedAllocationProgress

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatAllocation AdvancedAllocationDomain

/-- One successful point choice advances the allocation measure before applying
    damage. The intermediate domain is established here, not assumed by callers. -/
def Progress (g : Game) (t : Target) (r : Game) : Prop := ∃ mid,
  Fits mid t ∧ CombatPending.Domain mid ∧ snapshot mid = snapshot g ∧
  assigned mid = assigned g + 1 ∧ mid.phase = g.phase ∧ mid.outcome = g.outcome ∧
  AdvancedAdvance.Transition mid r

theorem progress {decks g t r} (h : CombatInvariant.Inv decks g) (ht : Fits g t)
    (i : Usize) (c : Combat) (hc : g.combat.val[i.val]? = some c) (hne : Needs g c)
    (xs : alloc.vec.Vec U16) (player : U16) (hlen : xs.length = c.assigned.length)
    (hx : List.Forall₂ (· ≤ ·) (xs.val.map UScalar.val) (amounts t c))
    (hf : player.val ≤ face t c)
    (hv : player.val + total xs.val = c.assigned_player.val + total c.assigned.val + 1)
    (he : AdvancedAdvance.Transition (allocate g i c xs player) r) : Progress g t r := by
  have hcm := List.mem_of_getElem? hc
  have hxs := sum_le hx
  have hp := ht.power c hcm hne
  have hs : player.val + total xs.val ≤ CombatPending.attackPower g c.attacker := by
    change player.val + (xs.val.map UScalar.val).sum ≤ _
    omega
  have max : player.val + total xs.val ≤ 23 := by
    obtain ⟨p,hp,hid,hcard,_⟩ := CombatPending.attacker h c hcm
    have physical := (CombatSnapshot.domain h).physical g.active p hp
    have counters := (CombatSnapshot.domain h).counters g.active p hp
    have bound := DeploymentInvariant.temporary_at h g.active p hp
    have base := (CombatPending.power_facts p.card hcard).2
    rw [← hid,CombatPending.power_lookup h p hp] at hs
    simp only [SpellTemporaryBounds.Stats,TwoDeck.combatPower,TwoDeck.permanent,physical,counters,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at bound hs
    omega
  exact ⟨allocate g i c xs player,ht.update i c hcm hne xs player hx hf,
    pending_domain_update (CombatPending.domain h) i c hcm xs player hlen hs max,
    snapshot_update g i c hc xs player,assigned_update g i c hc xs player hv,rfl,rfl,he⟩

/-- Every unfinished legal target offers a real exported action that preserves
    the plan and advances by exactly one point, for either a blocker or player. -/
theorem choose {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t) :
    ∃ a : Action, Game.apply g g.actor a ⦃ r =>
      r.1 = .Ok () ∧ CombatInvariant.Inv decks r.2 ∧ Progress g t r.2 ⦄ := by
  obtain ⟨index,c,hn,hic⟩ := next_exists h hp point
  have hcm := List.mem_of_getElem? hic
  have hpend : CombatPending.Pending g c := by
    obtain ⟨_,d,hd,hpending,_⟩ := hn
    have he : c = d := Option.some.inj (hic.symm.trans hd)
    simpa [he] using hpending
  have hne : Needs g c := ⟨hpend.1,hpend.2.2⟩
  let actions := AdvancedMenus.choices g c
  have hm : CombatAssignMenu.Menu g actions := Or.inr ⟨index,c,hn,hic,rfl⟩
  rcases pick ht hcm hpend with ⟨k,hk,hdef⟩ | ⟨hpermit,hdef⟩
  · let blocker := c.blockers.val[k]
    have hbmem : blocker ∈ c.blockers.val := List.getElem_mem hk
    have ha : Action.Assign c.attacker blocker ∈ actions :=
      (CombatAssignMenu.assign_mem g c c.attacker blocker).mpr ⟨rfl,hbmem⟩
    refine ⟨.Assign c.attacker blocker,?_⟩
    apply WP.spec_mono (AdvancedAssignBlocker.assign h hp point holder ho c.attacker blocker actions hm ha)
    rintro ⟨result,r⟩ ⟨hok,hinv,i,j,d,v,hid,hatt,hjb,hja,hv,he⟩
    have hdc : d = c := CombatIncrement.combat_unique h d (List.mem_of_getElem? hid) c hcm hatt
    subst d
    have hj : j.val < c.blockers.val.length := (List.getElem?_eq_some_iff.mp hjb).1
    have hjk : j.val = k := by
      apply (blockers_nodup h c hcm).getElem_inj_iff.mp
      simpa only [List.getElem?_eq_getElem hj,Option.some.injEq,blocker] using hjb
    have htarget : v.val ≤ (amounts t c)[j.val]'(by simpa [amounts] using hj) := by
      have hd' : c.assigned.val[j.val]!.val < t c.attacker (some c.blockers.val[j.val]) := by
        simpa [hjk] using hdef
      simp only [amounts,List.getElem_map]
      omega
    have hx : List.Forall₂ (· ≤ ·) ((c.assigned.set j v).val.map UScalar.val) (amounts t c) := by
      simpa [alloc.vec.Vec.set_val_eq,List.map_set] using
        forall₂_set (ht.blockers c hcm) j.val v.val (by simpa [amounts] using hj) htarget
    have hs : total (c.assigned.set j v).val = total c.assigned.val + 1 := by
      rw [alloc.vec.Vec.set_val_eq]
      exact CombatIncrement.total_increment c.assigned.val j.val v hja
        (by simpa [getElem!_pos c.assigned.val j.val hja] using hv)
    refine ⟨hok,hinv,?_⟩
    exact progress h ht i c hid hne (c.assigned.set j v) c.assigned_player
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hx (ht.player c hcm)
      (by rw [hs]; omega) he
  · have ha : Action.AssignPlayer c.attacker ∈ actions :=
      (CombatAssignMenu.player_mem g c c.attacker).mpr ⟨rfl,hpermit⟩
    refine ⟨.AssignPlayer c.attacker,?_⟩
    apply WP.spec_mono (AdvancedAssignPlayer.assign h hp point holder ho c.attacker actions hm ha)
    rintro ⟨result,r⟩ ⟨hok,hinv,i,d,v,hid,hatt,_,hv,he⟩
    have hdc : d = c := CombatIncrement.combat_unique h d (List.mem_of_getElem? hid) c hcm hatt
    subst d
    refine ⟨hok,hinv,?_⟩
    exact progress h ht i c hid hne c.assigned v rfl (ht.blockers c hcm)
      (by omega) (by omega) he

end AdvancedAllocationTargets
