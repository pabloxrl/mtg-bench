import AdvancedAllocationInvariant
import CombatIncrement

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAssignPlayer
open CombatAllocation CombatSnapshot CombatIncrement AdvancedAllocationDomain

/-- Player-directed trample damage is a checked point allocation, followed by
    the same simultaneous damage-step machinery as blocker assignments. -/
@[step] theorem assign {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (attacker : U8)
    (actions : List Action) (hm : CombatAssignMenu.Menu g actions)
    (ha : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧
      CombatInvariant.Inv decks r.2 ∧
      ∃ (i : Usize) (c : Combat) (v : U16), g.combat.val[i.val]? = some c ∧
        c.attacker = attacker ∧ AdvancedTrample.permitted g c = true ∧
        v.val = c.assigned_player.val + 1 ∧
        AdvancedAdvance.Transition (allocate g i c c.assigned v) r.2 ⦄ := by
  have hs := CombatSnapshot.domain h
  have chosen : ∃ c ∈ g.combat.val, c.attacker = attacker ∧
      AdvancedTrample.permitted g c = true ∧ CombatPending.Pending g c := by
    rcases hm with ⟨_,rfl⟩ | ⟨i,c,hn,hc,rfl⟩
    · simp at ha
    · have hmem := (CombatAssignMenu.player_mem g c attacker).mp ha
      obtain ⟨_,d,hd,hpend,_⟩ := hn
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      exact ⟨c,List.mem_of_getElem? hc,hmem.1,hmem.2,he ▸ hpend⟩
  obtain ⟨c,hc,hatt,hpermit,hpending⟩ := chosen
  unfold Game.apply
  simp only [ho,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  step with CombatAssignMenu.menu g hs hp ho point h.triggers_empty as ⟨available,havailable⟩
  have havail : Action.AssignPlayer attacker ∈ available.val := by
    rw [← CombatAssignMenu.unique hm havailable]
    exact ha
  rw [OpeningActions.contains_refines]
  simp only [alloc.vec.Vec.deref,Slice.from_val,havail,decide_true,↓reduceIte,bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  step with CombatLookup.combat_index g attacker hs.combat_bound ⟨c,hc,hatt⟩ as ⟨i,hi,hid⟩
  step as ⟨found,back,hfound,hback⟩
  have hfc : found = c := by
    apply combat_unique h found (by rw [hfound]; exact List.getElem_mem _) c hc
    have he : found.attacker = attacker := by simpa [List.getElem?_eq_getElem hi,← hfound] using hid
    exact he.trans hatt.symm
  rw [hfc]
  have hic : g.combat.val[i.val]? = some c := by simp [List.getElem?_eq_getElem hi,← hfound,hfc]
  have hfBound : c.assigned_player.val ≤ 23 := by
    have hb := (hs.assignments c hc).2
    omega
  step as ⟨v,hv⟩
  have htotal : v.val + total c.assigned.val ≤ CombatPending.attackPower g c.attacker := by
    have hb := hpending.2.1
    omega
  simp only [hback]
  rw [← ho]
  change WP.spec (do let after ← Game.advance_damage (AdvancedAllocationDomain.allocate g i c _ _); _) _
  step with AdvancedAllocationInvariant.advance h hp point holder ho i c hic c.assigned v rfl htotal as ⟨after,hinv,htrans⟩
  simp only [TriggerPlacement.empty_actor_eq _ hinv.triggers_empty, bind_ok]
  split <;> simp only [WP.spec_ok]
  all_goals exact ⟨True.intro,hinv,i,c,v,hic,hatt,hpermit,hv,htrans⟩

end AdvancedAssignPlayer
