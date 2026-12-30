import AdvancedTransitionInvariant
import AdvancedAllocationState

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationInvariant
open AdvancedAllocationDomain CombatAllocation

theorem abstract_allocate (g : Game) (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16) :
    TwoDeck.abstract (allocate g i c xs face) = AdvancedAllocationState.allocate (TwoDeck.abstract g)
      i.val (TwoDeck.combat c) (xs.val.map UScalar.val) face.val := by
  simp [allocate,AdvancedAllocationState.allocate,TwoDeck.abstract,alloc.vec.Vec.set_val_eq,
    List.map_set,TwoDeck.combat]

/-- Both forms of point allocation reuse the same complete transition proof.
    The chosen allocation must stay within the living attacker's power. -/
@[step] theorem advance {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (hlen : xs.length = c.assigned.length)
    (hsum : face.val + total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (allocate g i c xs face) ⦃ r => CombatInvariant.Inv decks r ∧ AdvancedAdvance.Transition (allocate g i c xs face) r ⦄ := by
  have hcm := List.mem_of_getElem? hc
  have hd := AdvancedGameDomain.domain h hp point
  obtain ⟨p,hpm,hid,hcard,_⟩ := CombatPending.attacker h c hcm
  have hpower : CombatPending.attackPower g c.attacker = TwoDeck.combatPower (TwoDeck.permanent p) := by
    rw [← hid,CombatPending.power_lookup h p hpm]
  have hmax : face.val + total xs.val ≤ 23 := by
    have base := (CombatPending.power_facts p.card hcard).2
    have physical := (CombatSnapshot.domain h).physical g.active p hpm
    have counters := (CombatSnapshot.domain h).counters g.active p hpm
    have temporary := DeploymentInvariant.temporary_at h g.active p hpm
    rw [hpower] at hsum
    simp only [TwoDeck.combatPower,TwoDeck.permanent,SpellTemporaryBounds.Stats,physical,counters,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at hsum temporary
    omega
  have hdomain := AdvancedAllocationDomain.domain hd i c hc xs face hlen hmax (by rw [AdvancedGameDomain.potential_attack h]; exact hsum)
  have hab := abstract_allocate g i c xs face
  have hcp : (TwoDeck.abstract g).combat[i.val]? = some (TwoDeck.combat c) := by
    simp [TwoDeck.abstract,List.getElem?_map,hc]
  have hlenp : (xs.val.map UScalar.val).length = (TwoDeck.combat c).blockers.length := by
    have hb := (hd.entries c hcm).2.1
    simp only [TwoDeck.combat,List.length_map]
    change xs.val.length = c.assigned.val.length at hlen
    change c.assigned.val.length = c.blockers.val.length at hb
    omega
  have hpure : ∀ a ∈ ((TwoDeck.abstract g).seats (TwoDeck.abstract g).active).board,
      a.id = (TwoDeck.combat c).attacker → face.val + (xs.val.map UScalar.val).sum ≤ TwoDeck.combatPower a := by
    intro a ha hai
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp ha
    have hrawid : raw.id = c.attacker := by
      change raw.id.val = c.attacker.val at hai
      scalar_tac
    have he := CombatPending.power_lookup h raw hraw
    rw [hrawid] at he
    change face.val + (xs.val.map UScalar.val).sum ≤ TwoDeck.combatPower (TwoDeck.permanent raw)
    rw [← he]
    exact hsum
  have he := AdvancedAllocationState.entries h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    i.val (TwoDeck.combat c) hcp (xs.val.map UScalar.val) face.val hlenp hpure
  have hna : ((TwoDeck.abstract g).combat.map TwoDeck.Combat.attacker).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩
    exact ha
  have hnb : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩
    exact hb
  have hdata := AdvancedCombatData.combat (AdvancedCombatData.current h hp point)
    (g.combat.set i {c with assigned := xs,assigned_player := face})
  apply WP.spec_mono (AdvancedAdvance.advance (allocate g i c xs face) hdomain)
  intro r hr
  refine ⟨?_,hr.1⟩
  apply AdvancedTransitionInvariant.preserved h (Or.inr hp) point holder ho hdomain hdata
    (allocation_basis g i c hc xs face) ho (AdvancedStart.alive (g := g) h ho) ?_ ?_ ?_ hr.1 hr.2
  · rw [hab]
    exact he
  · rw [hab,AdvancedAllocationState.attackers _ _ _ hcp]
    exact hna
  · rw [hab,AdvancedAllocationState.blockers _ _ _ hcp]
    exact hnb

end AdvancedAllocationInvariant
