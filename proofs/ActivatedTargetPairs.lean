import ActivatedTargets

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTargetPairs
open InteractionTargetMenu

def seconds (first : Target) (targets : List Target) : List Targets :=
  targets.flatMap (fun second => if first = second then [] else [.Two first second])

theorem bound (first : Target) (targets : List Target) :
    (seconds first targets).length ≤ targets.length := by
  induction targets with
  | nil => simp [seconds]
  | cons t ts ih =>
    simp only [seconds,List.flatMap_cons,List.length_append,List.length_cons] at *
    split_ifs <;> simp_all <;> omega

theorem advance (first : Target) (targets : List Target) (i : Nat) (hi : i < targets.length) :
    seconds first (targets.take (i+1)) = seconds first (targets.take i) ++
      (if first = targets[i] then [] else [.Two first targets[i]]) := by
  rw [List.take_add_one,List.getElem?_eq_getElem hi]
  simp only [seconds,Option.toList_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

@[step] theorem inner (targets : Slice Target) (i : Usize) (initial : alloc.vec.Vec Targets)
    (hi : i.val < targets.length) (capacity : initial.length + targets.length < Usize.max) :
    activated.target_selections_loop1_loop0 targets initial i 0#usize ⦃ r =>
      r.val = initial.val ++ seconds targets.val[i.val] targets.val ⦄ := by
  unfold activated.target_selections_loop1_loop0
  apply loop.spec_decr_nat (fun x => targets.length - x.2.val)
    (fun x => x.2.val ≤ targets.length ∧
      x.1.val = initial.val ++ seconds targets.val[i.val] (targets.val.take x.2.val))
  · rintro ⟨cur,j⟩ ⟨hj,he⟩
    dsimp only at hj he
    have hb : cur.length ≤ initial.length + j.val := by
      change cur.val.length ≤ initial.val.length + j.val
      rw [he,List.length_append]
      have := (bound targets.val[i.val] (targets.val.take j.val)).trans (List.length_take_le _ _)
      omega
    unfold activated.target_selections_loop1_loop0.body
    by_cases hlt : j < Slice.len targets
    · have hidx : j.val < targets.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨first,hfirst⟩
      step as ⟨second,hsecond⟩
      rw [target_ne]
      simp only [bind_ok]
      by_cases different : first = second
      · simp only [different,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hn,advance _ _ _ hidx,← hfirst,← hsecond]
        simpa only [← hfirst,different,ite_true,List.append_nil] using he
      · simp only [ne_eq,different,not_false_eq_true,decide_true,↓reduceIte]
        step as ⟨added,ha⟩
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hn,advance _ _ _ hidx,← hfirst,← hsecond]
        simpa only [← hfirst,← hsecond,he,if_neg different,List.append_assoc] using ha
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have done : j.val = targets.length := by scalar_tac
      simpa [done] using he
  · simp [seconds]

def pairs (targets firsts : List Target) : List Targets :=
  firsts.flatMap (fun first => seconds first targets)

theorem pairs_bound (targets firsts : List Target) :
    (pairs targets firsts).length ≤ firsts.length * targets.length := by
  induction firsts with
  | nil => simp [pairs]
  | cons f fs ih =>
    have hb := bound f targets
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

@[step] theorem outer (targets : Slice Target) (initial : alloc.vec.Vec Targets)
    (capacity : initial.length + targets.length * targets.length + targets.length < Usize.max) :
    activated.target_selections_loop1 targets initial 0#usize ⦃ r =>
      r.val = initial.val ++ pairs targets.val targets.val ⦄ := by
  unfold activated.target_selections_loop1
  apply loop.spec_decr_nat (fun x => targets.length - x.2.val)
    (fun x => x.2.val ≤ targets.length ∧
      x.1.val = initial.val ++ pairs targets.val (targets.val.take x.2.val))
  · rintro ⟨cur,i⟩ ⟨hi,he⟩
    dsimp only at hi he
    have hb : cur.length ≤ initial.length + targets.length * targets.length := by
      change cur.val.length ≤ initial.val.length + targets.val.length * targets.val.length
      rw [he,List.length_append]
      have ht : (targets.val.take i.val).length ≤ targets.val.length := by simp
      have small := (pairs_bound targets.val (targets.val.take i.val)).trans
        (Nat.mul_le_mul_right targets.val.length ht)
      omega
    unfold activated.target_selections_loop1.body
    by_cases hlt : i < Slice.len targets
    · have hidx : i.val < targets.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step with inner targets i cur hidx (by scalar_tac) as ⟨added,ha⟩
      step as ⟨next,hn⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hn,List.take_add_one,List.getElem?_eq_getElem hidx]
      simpa only [pairs,List.flatMap_append,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,he,List.append_assoc] using ha
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have done : i.val = targets.length := by scalar_tac
      simpa [done] using he
  · simp [pairs]

/-- A bounded pure helper theorem, not playable support for two-target
    activations. The registry continues to admit only zero/one-target programs. -/
@[step] theorem bounded (n : Fin 83)
    (targets : Array Target (Usize.ofNat n.val (by scalar_tac))) :
    activated.target_selections_loop1 (Slice.from targets.val (by have := targets.property; scalar_tac)) (alloc.vec.Vec.new Targets) 0#usize
      ⦃ r => r.val = pairs targets.val targets.val ⦄ := by
  have size := targets.property
  apply WP.spec_mono (outer (Slice.from targets.val (by have := targets.property; scalar_tac)) (alloc.vec.Vec.new Targets) (by
    simp only [Slice.length,Slice.from_val,alloc.vec.Vec.length,alloc.vec.Vec.new,alloc.vec.Vec.from_val,List.length_nil,Nat.zero_add]
    have hn : n.val ≤ 82 := by omega
    have square : n.val * n.val ≤ 82 * 82 := Nat.mul_self_le_mul_self hn
    scalar_tac))
  intro r hr
  simpa [Slice.from_val,alloc.vec.Vec.new] using hr

#print axioms bounded
end ActivatedTargetPairs
