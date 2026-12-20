import AdvancedAllocationComplete
import AdvancedAllocationLegality

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationMatrix
open AdvancedAllocationTargets

def Point (g : Game) (attacker : U8) (target : Option U8) (v : Nat) : Prop :=
  ∃ c ∈ g.combat.val, c.attacker = attacker ∧
    match target with
    | none => v = c.assigned_player.val
    | some blocker => ∃ k : Nat, c.blockers.val[k]? = some blocker ∧ v = c.assigned.val[k]!.val

theorem point_unique {g a b x y}
    (ha : (g.combat.val.map Combat.attacker).Nodup)
    (hb : ∀ c ∈ g.combat.val, c.blockers.val.Nodup)
    (hx : Point g a b x) (hy : Point g a b y) : x = y := by
  obtain ⟨c,hc,hca,hx⟩ := hx
  obtain ⟨d,hd,hda,hy⟩ := hy
  have he : c = d := List.inj_on_of_nodup_map ha hc hd (hca.trans hda.symm)
  subst d
  cases b with
  | none => exact hx.trans hy.symm
  | some b =>
    obtain ⟨i,hi,hx⟩ := hx
    obtain ⟨j,hj,hy⟩ := hy
    obtain ⟨hib,hiv⟩ := List.getElem_of_getElem? hi
    obtain ⟨hjb,hjv⟩ := List.getElem_of_getElem? hj
    have hij : i = j := (hb c hc).getElem_inj_iff.mp (hiv.trans hjv.symm)
    rw [hx,hy,hij]

/-- Finite matrices include one player column per attacker. No choice of a
    matching target function is assumed in reverse-soundness arguments. -/
theorem target_exists (g : Game)
    (ha : (g.combat.val.map Combat.attacker).Nodup)
    (hb : ∀ c ∈ g.combat.val, c.blockers.val.Nodup)
    (hlen : ∀ c ∈ g.combat.val, c.assigned.val.length = c.blockers.val.length) :
    ∃ t : AdvancedAllocationTargets.Target, Full g t := by
  classical
  let t : AdvancedAllocationTargets.Target := fun a b => if h : ∃ v, Point g a b v then Classical.choose h else 0
  have value : ∀ a b v, Point g a b v → t a b = v := by
    intro a b v hv
    dsimp only [t]
    split_ifs with h
    · exact point_unique ha hb (Classical.choose_spec h) hv
    · exact False.elim (h ⟨v,hv⟩)
  refine ⟨t,?_⟩
  intro c hc
  constructor
  · apply List.ext_getElem
    · simp only [List.length_map,amounts]; exact hlen c hc
    · intro k hk hk'
      have hka : k < c.assigned.val.length := by simpa using hk
      have hkb : k < c.blockers.val.length := by simpa [amounts] using hk'
      have hx : Point g c.attacker (some c.blockers.val[k]) c.assigned.val[k]!.val :=
        ⟨c,hc,rfl,k,by simp [hkb],rfl⟩
      have ht := value _ _ _ hx
      simpa [amounts,List.getElem?_eq_getElem hka] using ht.symm
  · exact (value _ _ _ ⟨c,hc,rfl,rfl⟩).symm

theorem initialized_ids {decks g} (h : CombatInvariant.Inv decks g) :
    (g.combat.val.map Combat.attacker).Nodup ∧
      (∀ c ∈ g.combat.val, c.blockers.val.Nodup) := by
  constructor
  · have hn : (g.combat.val.map (fun c => c.attacker.val)).Nodup := by
      rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_,_⟩
      simpa [TwoDeck.abstract,TwoDeck.combat,List.map_map,Function.comp_def] using hn
    exact List.Nodup.of_map UScalar.val (by simpa [List.map_map,Function.comp_def] using hn)
  · exact AdvancedAllocationTargets.blockers_nodup h

theorem initialized_target {decks g} (h : CombatInvariant.Inv decks g) :
    ∃ t : AdvancedAllocationTargets.Target, Full g t := by
  have ids := initialized_ids h
  exact target_exists g ids.1 ids.2 (fun c hc => (CombatSnapshot.domain h).references c hc |>.1)

theorem scalar_list {ty} {xs ys : List (UScalar ty)}
    (he : xs.map UScalar.val = ys.map UScalar.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using he
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at he
      rw [UScalar.eq_of_val_eq he.1,ih he.2]

theorem forall₂_refl (xs : List Nat) : List.Forall₂ (· ≤ ·) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (Nat.le_refl _) ih

theorem target_legal {g t} (hd : CombatPending.Domain g) (ht : Full g t)
    (hn : AdvancedPending.Next g none) (hs : AdvancedAllocationLegality.PlayerSafe g) : Fits g t := by
  have hnext := (CombatPending.next_equiv hd none).mpr hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc
    rw [← (ht c hc).1]
    exact forall₂_refl _
  · intro c hc
    rw [(ht c hc).2]
  · intro c hc hneeds
    rw [← (ht c hc).1,← (ht c hc).2]
    exact CombatPending.none_full hd hnext c hc hneeds.1 hneeds.2
  · intro c hc _
    exact ht c hc
  · intro c hc hp d ha hb hdassign
    have hassigned : d.assigned = c.assigned := by
      apply alloc.vec.Vec.ext
      exact scalar_list (hdassign.trans (ht c hc).1.symm)
    have hp' : 0 < c.assigned_player.val := by rw [(ht c hc).2]; exact hp
    have hpermit := hs c hc hp'
    exact AdvancedAllocationLegality.permitted_mono g c d ha hb (by intro j; rw [hassigned]) hpermit

theorem forall₂_trans {xs ys zs : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (k : List.Forall₂ (· ≤ ·) ys zs) : List.Forall₂ (· ≤ ·) xs zs := by
  induction h generalizing zs with
  | nil => cases k; exact .nil
  | cons hxy hrest ih =>
    cases k with
    | cons hyz krest => exact .cons (Nat.le_trans hxy hyz) (ih krest)

theorem fits_backward {g t} (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (hne : Needs g c)
    (xs : alloc.vec.Vec U16) (player : U16)
    (hxs : List.Forall₂ (· ≤ ·) (c.assigned.val.map UScalar.val) (xs.val.map UScalar.val))
    (hface : c.assigned_player.val ≤ player.val)
    (hf : Fits (AdvancedAllocationDomain.allocate g i c xs player) t) : Fits g t := by
  let updated : Combat := {c with assigned := xs,assigned_player := player}
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have hu : updated ∈ (AdvancedAllocationDomain.allocate g i c xs player).combat.val := by
    simp only [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq]
    change updated ∈ (g.combat.val.set i.val updated)
    exact List.mem_of_getElem? (i := i.val) (by simp [List.getElem?_set,hi])
  have members : ∀ d ∈ g.combat.val, d = c ∨
      d ∈ (AdvancedAllocationDomain.allocate g i c xs player).combat.val := by
    intro d hd
    obtain ⟨j,hj,hjd⟩ := List.mem_iff_getElem.mp hd
    by_cases he : j = i.val
    · left
      subst j
      have hh := (List.getElem?_eq_some_iff.mp hc).2
      exact hjd.symm.trans hh
    · right
      apply List.mem_of_getElem? (i := j)
      simp [AdvancedAllocationDomain.allocate,alloc.vec.Vec.set_val_eq,List.getElem?_set,
        he,Ne.symm he,List.getElem?_eq_getElem hj,hjd]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d hd
    rcases members d hd with rfl | hm
    · exact forall₂_trans hxs (hf.blockers updated hu)
    · exact hf.blockers d hm
  · intro d hd
    rcases members d hd with rfl | hm
    · exact Nat.le_trans hface (hf.player updated hu)
    · exact hf.player d hm
  · intro d hd hdneeds
    rcases members d hd with rfl | hm
    · exact hf.power updated hu hdneeds
    · exact hf.power d hm hdneeds
  · intro d hd hnot
    rcases members d hd with rfl | hm
    · exact False.elim (hnot hne)
    · exact hf.inactive d hm hnot
  · intro d hd
    rcases members d hd with rfl | hm
    · exact hf.trample updated hu
    · exact hf.trample d hm

end AdvancedAllocationMatrix
