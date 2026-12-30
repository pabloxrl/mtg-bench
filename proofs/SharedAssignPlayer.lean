import SharedAssignmentSelection
import SharedActionNormalize

open Aeneas Aeneas.Std mtg_engine
namespace SharedAssignPlayer
open CombatAllocation

@[step] theorem assign_detailed (g : Game)
    (combats : g.combat.length ≤ 240)
    (unique : ∀ c ∈ g.combat.val, ∀ d ∈ g.combat.val, c.attacker = d.attacker → c = d)
    (assigned : ∀ c ∈ g.combat.val, c.assigned_player.val + total c.assigned.val ≤ 41)
    (ho : g.outcome = none) (attacker : U8)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (hm : SharedDamageMenu.Menu g actions.val)
    (ha : Action.AssignPlayer attacker ∈ actions.val) (P : Game → Prop)
    (advance : ∀ (i : Usize) (c : Combat) (v : U16),
      g.combat.val[i.val]? = some c → c.attacker = attacker → SharedTrample.permitted g c = true →
      v.val = c.assigned_player.val + 1 →
      v.val + total c.assigned.val ≤ SharedCombatBudget.potential g g.active c.attacker →
      Game.advance_damage {g with combat := g.combat.set i {c with assigned_player := v}}
        ⦃ r => P (SharedActionNormalize.state r) ⦄) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ P r.2 ⦄ := by
  have chosen : ∃ c ∈ g.combat.val, c.attacker = attacker ∧
      SharedTrample.permitted g c = true ∧ AdvancedPending.pending g c = true := by
    rcases hm with ⟨_,hmenu⟩ | ⟨i,c,hn,hc,hmenu⟩
    · simp [hmenu] at ha
    · rw [hmenu] at ha
      have hmem := (SharedAssignmentSelection.player_mem g c attacker).mp ha
      obtain ⟨_,d,hd,hpend,_⟩ := hn
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      exact ⟨c,List.mem_of_getElem? hc,hmem.1,hmem.2,he ▸ hpend⟩
  obtain ⟨c,hc,hatt,hpermit,hpending⟩ := chosen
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
  have hfBound : c.assigned_player.val ≤ 41 := by
    have hb := assigned c hc
    omega
  step as ⟨v,hv⟩
  have htotal : v.val + total c.assigned.val ≤ SharedCombatBudget.potential g g.active c.attacker := by
    have hb := SharedAssignmentSelection.pending_bound g c hpending
    omega
  simp only [hback]
  rw [← ho]
  change WP.spec (do let after ← Game.advance_damage {g with combat := g.combat.set i {c with assigned_player := v}}; _) _
  step with advance i c v hic hatt hpermit hv htotal as ⟨after,preserved⟩
  apply WP.spec_mono (SharedActionNormalize.applies after)
  rintro result ⟨ok,state⟩
  exact ⟨ok,by rw [state]; exact preserved⟩

#print axioms assign_detailed
end SharedAssignPlayer
