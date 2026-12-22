import ActivatedAllocationPlan

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open ActivatedGlobal AdvancedAllocationTargets CombatAllocation AdvancedAllocationDomain

theorem choose {decks g t} (h : State decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t) :
    ∃ a : Action, Game.apply g g.actor a ⦃ r =>
      r.1 = .Ok () ∧ State decks r.2 ∧ Progress g t r.2 ⦄ := by
  have live := h.1 ho
  obtain ⟨index,c,hn,hic⟩ := next_exists h hp point ho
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
    apply ActivatedAssignBlocker.assign_detailed (playerDecks decks) g live.state live.allocations hp point ho c.attacker blocker actions hm ha
      (fun r => State decks r ∧ Progress g t r)
    intro i d j v hid hatt hjb hja hv sum
    have hdc : d = c := ActivatedAssignmentDomain.unique g live.state.live.combat.combat d c (List.mem_of_getElem? hid) hcm hatt
    subst d
    have hj : j.val < c.blockers.val.length := (List.getElem?_eq_some_iff.mp hjb).1
    have hjk : j.val = k := by
      apply (blockers_nodup g live.state.live.combat.combat c hcm).getElem_inj_iff.mp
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
    have updated := ActivatedGlobalDamage.allocated decks g live ho hp point i c hid (c.assigned.set j v) c.assigned_player
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) sum
    apply WP.spec_mono (WP.spec_and (ActivatedGlobalDamage.advance decks _ updated ho hp point)
      (ActivatedAdvanceDamage.advance (playerDecks decks) _ updated.state ho updated.allocations hp point updated.flow.snapshot))
    rintro r ⟨preserved,step,clock⟩
    refine ⟨⟨preserved,ActivatedPendingHistory.transition _ r step⟩,?_⟩
    exact progress live ho ht i c hid hne (c.assigned.set j v) c.assigned_player
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hx (ht.player c hcm)
      (by rw [hs]; omega) step
  · have ha : Action.AssignPlayer c.attacker ∈ actions :=
      (CombatAssignMenu.player_mem g c c.attacker).mpr ⟨rfl,hpermit⟩
    refine ⟨.AssignPlayer c.attacker,?_⟩
    apply ActivatedAssignPlayer.assign_detailed (playerDecks decks) g live.state live.allocations hp point ho c.attacker actions hm ha
      (fun r => State decks r ∧ Progress g t r)
    intro i d v hid hatt permitted hv sum
    have hdc : d = c := ActivatedAssignmentDomain.unique g live.state.live.combat.combat d c (List.mem_of_getElem? hid) hcm hatt
    subst d
    have updated := ActivatedGlobalDamage.allocated decks g live ho hp point i c hid c.assigned v rfl sum
    apply WP.spec_mono (WP.spec_and (ActivatedGlobalDamage.advance decks _ updated ho hp point)
      (ActivatedAdvanceDamage.advance (playerDecks decks) _ updated.state ho updated.allocations hp point updated.flow.snapshot))
    rintro r ⟨preserved,step,clock⟩
    refine ⟨⟨preserved,ActivatedPendingHistory.transition _ r step⟩,?_⟩
    exact progress live ho ht i c hid hne c.assigned v rfl (ht.blockers c hcm)
      (by omega) (by omega) step

#print axioms choose
end ActivatedAllocationPlan
