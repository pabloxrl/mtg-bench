import Diagnostics
import SharedStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedDiagnosticLoop
open Mana Diagnostics

 theorem land_refines (p : Permanent) (registered : p.card.val < 60) :
    Permanent.is_land p = .ok (SharedStable.land p) := by
  rw [Mana.expanded_permanent_land_refines p registered]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [SharedStable.land,Bool.or_eq_true,or_assoc]

@[step] theorem checked (board : alloc.vec.Vec Permanent) (initial : alloc.vec.Vec U8)
    (hb : board.length ≤ 240) (hsize : initial.length + board.length ≤ 240)
    (hn : (initial.val ++ board.val.map Permanent.id).Nodup)
    (hv : ∀ p ∈ board.val, p.id.val < 240 ∧ p.card.val < 60 ∧
      PermanentToughness.Bounds p ∧
      (SharedStable.land p = true ∨ (p.damage.val : Int) < PermanentToughness.effective p)) :
    Seat.check_invariants_loop board initial 0#usize ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = initial.val ++ board.val.map Permanent.id ⦄ := by
  unfold Seat.check_invariants_loop
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧
      x.1.val = initial.val ++ (board.val.take x.2.val).map Permanent.id)
  · rintro ⟨ids,i⟩ ⟨hi,hids⟩
    dsimp only at hi hids
    unfold Seat.check_invariants_loop.body
    by_cases hlt : i < alloc.vec.Vec.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨p,hp⟩
      have hgood := hv p (by rw [hp]; exact List.getElem_mem _)
      have hfresh : p.id ∉ ids.val := by rw [hids,hp]; exact fresh _ _ hn _ hidx
      have hidlen : ids.length < 240 := by
        have he := congrArg List.length hids
        simp only [List.length_append,List.length_map,List.length_take] at he
        change ids.length = _ at he
        simp only [alloc.vec.Vec.length] at *
        omega
      simp only [clone_permanent,bind_ok]
      step as ⟨index,hindex⟩
      have hid : ¬ index ≥ OBJECT_CAPACITY := by
        simp only [OBJECT_CAPACITY]
        scalar_tac
      simp only [hid,↓reduceIte]
      rw [CombatMenus.contains_ids]
      simp only [alloc.vec.Vec.deref,Slice.from_val,hfresh,decide_false,bind_ok,Bool.false_eq_true,↓reduceIte]
      step as ⟨next,hnext⟩
      rw [land_refines p hgood.2.1]
      simp only [bind_ok]
      by_cases hl : SharedStable.land p = true
      · simp only [hl,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
      · have hd : (p.damage.val : Int) < PermanentToughness.effective p := hgood.2.2.2.resolve_left hl
        simp only [hl,Bool.false_eq_true,↓reduceIte]
        step with PermanentToughness.lethal p hgood.2.1 hgood.2.2.1 as ⟨threshold,hthreshold⟩
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok,MtgSpec.lethal]
        have hdead : ¬ threshold.val ≤ p.damage.val := by omega
        simp only [hdead,decide_false,Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        simp only [hnext,hids,hj,List.take_succ_eq_append_getElem hidx,
          List.map_append,List.map_singleton,List.append_assoc,hp]
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have hend : i.val = board.val.length := by scalar_tac
      exact ⟨True.intro,by simpa [hend] using hids⟩
  · simp


#print axioms checked
end SharedDiagnosticLoop
