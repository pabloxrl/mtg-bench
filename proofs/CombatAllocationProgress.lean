import CombatAllocationPlan

open Aeneas Aeneas.Std mtg_engine

namespace CombatAllocationPlan
open CombatAllocation CombatSnapshot CombatIncrement

theorem Fits.update {g t} (h : Fits g t) (i : Usize) (c : Combat) (hc : c ∈ g.combat.val)
    (k : Usize) (v : U16) (hk : k.val < (targetList t c).length)
    (hv : v.val ≤ (targetList t c)[k.val]) :
    Fits {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} t := by
  intro d hd
  simp only [alloc.vec.Vec.set_val_eq] at hd
  rcases List.mem_or_eq_of_mem_set hd with hd | rfl
  · exact h d hd
  · have hf := h c hc
    refine ⟨?_,hf.2⟩
    simpa [alloc.vec.Vec.set_val_eq,List.map_set,targetList] using forall₂_set hf.1 k.val v.val hk hv

theorem sum_map_increment {α : Type} (xs : List α) (f : α → Nat) (i : Nat) (a : α)
    (hi : i < xs.length) (ha : f a = f xs[i] + 1) :
    ((xs.set i a).map f).sum = (xs.map f).sum + 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp at ha ⊢; omega
    | succ i =>
      have he := ih i (by simpa using hi) (by simpa using ha)
      simpa [Nat.add_assoc] using congrArg (fun n => f x + n) he

theorem assigned_update (g : Game) (i : Usize) (c : Combat) (hic : g.combat.val[i.val]? = some c)
    (k : Usize) (v : U16) (hk : k.val < c.assigned.val.length)
    (hv : v.val = c.assigned.val[k.val]!.val + 1) :
    assigned {g with combat := g.combat.set i {c with assigned := c.assigned.set k v}} = assigned g + 1 := by
  obtain ⟨hi,hci⟩ := List.getElem?_eq_some_iff.mp hic
  unfold assigned
  rw [alloc.vec.Vec.set_val_eq]
  apply sum_map_increment _ _ i.val _ hi
  simp only [hci]
  rw [alloc.vec.Vec.set_val_eq]
  exact total_increment c.assigned.val k.val v hk (by simpa [getElem!_pos c.assigned.val k.val hk] using hv)

def snapshot (g : Game) :=
  (g.seats,g.active,g.turn,g.rng,g.next_id,g.land_played,g.kept,g.declarations,g.mulligans,g.bottom,g.outcome,
    g.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)))

theorem snapshot_update (g : Game) (i : Usize) (c : Combat) (hic : g.combat.val[i.val]? = some c)
    (assigned : alloc.vec.Vec U16) :
    snapshot {g with combat := g.combat.set i {c with assigned}} = snapshot g := by
  obtain ⟨hi,hci⟩ := List.getElem?_eq_some_iff.mp hic
  unfold snapshot
  simp only [alloc.vec.Vec.set_val_eq,List.map_set]
  have he : (g.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)))[i.val]'(by simpa using hi) =
      (c.attacker,c.blockers,c.blocked) := by simp [hci]
  rw [← he,List.set_getElem_self]

theorem pending_exists {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) :
    ∃ c ∈ g.combat.val, CombatPending.Pending g c := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h20,_⟩
  obtain ⟨c,hc,hb,a,ha,hid,hs⟩ := h20 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
  have hid' : p.id = raw.attacker := by change p.id.val = raw.attacker.val at hid; scalar_tac
  refine ⟨raw,hraw,?_,?_⟩
  · simpa [TwoDeck.combat] using hb
  · rw [← hid',CombatPending.power_lookup h p hp']
    exact hs

theorem pick {decks g t} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) (ht : Fits g t) :
    ∃ (i : Usize) (c : Combat) (k : Nat), CombatPending.Next g (some i) ∧
      g.combat.val[i.val]? = some c ∧ k < c.blockers.val.length ∧
      c.assigned.val[k]!.val < t c.attacker c.blockers.val[k]! := by
  obtain ⟨pending,hn⟩ := WP.spec_exists (CombatPending.pending_checked h)
  cases pending with
  | none =>
    obtain ⟨c,hc,hp⟩ := pending_exists h hp
    exact False.elim (hn c hc hp)
  | some i =>
    obtain ⟨hi,c,hc,hpending,hfirst⟩ := hn
    have hcm : c ∈ g.combat.val := List.mem_of_getElem? hc
    have hf := ht c hcm
    have hs : (c.assigned.val.map UScalar.val).sum < (targetList t c).sum := by
      rw [hf.2 hpending.1]; exact hpending.2
    obtain ⟨k,hka,hkb,hlt⟩ := deficit hf.1 hs
    have hka' : k < c.assigned.val.length := by simpa using hka
    have hkb' : k < c.blockers.val.length := by simpa [targetList] using hkb
    refine ⟨i,c,k,⟨hi,c,hc,hpending,hfirst⟩,hc,hkb',?_⟩
    simpa [targetList,getElem!_pos c.assigned.val k hka',getElem!_pos c.blockers.val k hkb'] using hlt

theorem blockers_nodup {decks g} (h : CombatInvariant.Inv decks g) (c : Combat) (hc : c ∈ g.combat.val) :
    c.blockers.val.Nodup := by
  have hn : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩; exact hn
  have he := (List.nodup_flatMap.mp hn).1 (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact List.Nodup.of_map UScalar.val he

end CombatAllocationPlan
