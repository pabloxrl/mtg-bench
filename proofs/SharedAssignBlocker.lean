import SharedAssignmentSelection
import SharedActionNormalize
import CombatIncrement

open Aeneas Aeneas.Std mtg_engine
namespace SharedAssignBlocker
open CombatAllocation CombatIncrement

/-- Actual point assignment followed by actual damage advancement and the
captured-trigger epilogue. The callback is discharged by composition proofs. -/
@[step] theorem assign_detailed (g : Game)
    (combats : g.combat.length ≤ 240)
    (unique : ∀ c ∈ g.combat.val, ∀ d ∈ g.combat.val, c.attacker = d.attacker → c = d)
    (entries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧ c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + total c.assigned.val ≤ 41)
    (ho : g.outcome = none) (attacker blocker : U8)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (hm : SharedDamageMenu.Menu g actions.val)
    (ha : Action.Assign attacker blocker ∈ actions.val) (P : Game → Prop)
    (advance : ∀ (i : Usize) (c : Combat) (k : Usize) (v : U16),
      g.combat.val[i.val]? = some c → c.attacker = attacker → c.blockers.val[k.val]? = some blocker →
      k.val < c.assigned.val.length → v.val = c.assigned.val[k.val]!.val + 1 →
      c.assigned_player.val + total (c.assigned.set k v).val ≤ SharedCombatBudget.potential g g.active c.attacker →
      Game.advance_damage {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}}
        ⦃ r => P (SharedActionNormalize.state r) ⦄) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ P r.2 ⦄ := by
  have chosen : ∃ c ∈ g.combat.val, c.attacker = attacker ∧
      blocker ∈ c.blockers.val ∧ AdvancedPending.pending g c = true := by
    rcases hm with ⟨_,hmenu⟩ | ⟨i,c,hn,hc,hmenu⟩
    · simp [hmenu] at ha
    · rw [hmenu] at ha
      have hmem := (SharedAssignmentSelection.assign_mem g c attacker blocker).mp ha
      obtain ⟨_,d,hd,hpend,_⟩ := hn
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      exact ⟨c,List.mem_of_getElem? hc,hmem.1,hmem.2,he ▸ hpend⟩
  obtain ⟨c,hc,hatt,hblock,hpending⟩ := chosen
  unfold Game.apply
  simp only [ho,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  rw [menu]
  simp only [bind_ok]
  have havail := ha
  rw [OpeningActions.contains_refines]
  simp only [alloc.vec.Vec.deref,Slice.from_val,havail,decide_true,↓reduceIte,bind_ok]
  rw [Foundation.player_index_refines]
  simp only [bind_ok]
  step with SharedCombatLookup.combat_index g attacker combats ⟨c,hc,hatt⟩ as ⟨i,hi,hid⟩
  step as ⟨found,back,hfound,hback⟩
  have hfc : found = c := by
    apply unique found (by rw [hfound]; exact List.getElem_mem _) c hc
    have he : found.attacker = attacker := by simpa [List.getElem?_eq_getElem hi,← hfound] using hid
    exact he.trans hatt.symm
  rw [hfc]
  have hic : g.combat.val[i.val]? = some c := by simp [List.getElem?_eq_getElem hi,← hfound,hfc]
  step with SharedAssignmentSelection.blocker_index c blocker (entries c hc).1 hblock as
    ⟨aid,bs,blocked,assigned,face,k,haid,hbs,hblocked,has,hface,hk,hkb⟩
  subst aid bs blocked assigned face
  have hka : k.val < c.assigned.val.length := by
    have he := (entries c hc).2.1
    change c.assigned.val.length = c.blockers.val.length at he
    omega
  step as ⟨old,backAssigned,hold,hbackAssigned⟩
  have holdbound : old.val ≤ 41 := by
    have bound := (entries c hc).2.2
    have part : c.assigned.val[k.val].val ≤ total c.assigned.val := by
      unfold total
      exact List.single_le_sum (by intros; omega) _ (List.mem_map.mpr ⟨c.assigned.val[k.val],List.getElem_mem _,rfl⟩)
    rw [hold]
    omega
  step as ⟨v,hv⟩
  have htotal : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
    rw [alloc.vec.Vec.set_val_eq]
    exact total_increment c.assigned.val k.val v hka (by simpa [hold] using hv)
  have hsum : c.assigned_player.val + total (c.assigned.set k v).val ≤ SharedCombatBudget.potential g g.active c.attacker := by
    have hb := SharedAssignmentSelection.pending_bound g c hpending
    omega
  simp only [hbackAssigned,hback]
  rw [← ho]
  change WP.spec (do let after ← Game.advance_damage {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}}; _) _
  step with advance i c k v hic hatt hkb hka (by simpa [getElem!_pos c.assigned.val k.val hka,hold] using hv) hsum as ⟨after,preserved⟩
  apply WP.spec_mono (SharedActionNormalize.applies after)
  rintro result ⟨ok,state⟩
  exact ⟨ok,by rw [state]; exact preserved⟩

#print axioms assign_detailed
end SharedAssignBlocker
