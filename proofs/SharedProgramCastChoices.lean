import SharedCastChoices

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgramCastChoices
open SharedCastChoices SharedCastTargets

def two : spells.TargetChoices → Bool
  | .TwoDistinct _ _ => true
  | _ => false

/-- The actual typed-program payment loop retains choice arity and payment
    order. Target filtering is a subsequent, separately checked operation. -/
@[step] theorem append_casts (actions : alloc.vec.Vec Action) (hand : Usize)
    (targets : Slice Target) (choice : spells.TargetChoices) (payments : alloc.vec.Vec interaction.ManaPool)
    (ht : targets.length ≤ 482)
    (hcap : actions.length + payments.length * 232806 < Usize.max) :
    add_card_casts_loop0 actions hand targets choice payments 0#usize ⦃ r =>
      r.val = actions.val ++ casts hand (two choice) targets.val payments.val ⦄ := by
  unfold add_card_casts_loop0
  apply loop.spec_decr_nat
    (fun x => payments.length - x.2.2.val)
    (fun x => x.2.1 = choice ∧ x.2.2.val ≤ payments.length ∧
      x.1.val = actions.val ++ casts hand (two choice) targets.val (payments.val.take x.2.2.val))
  · rintro ⟨cur,curChoice,i⟩ ⟨hchoice,hi,he⟩
    dsimp only at hchoice hi he
    subst curChoice
    have hb : cur.length ≤ actions.length + i.val * 232806 := by
      change cur.val.length ≤ actions.val.length + i.val * 232806
      rw [he,List.length_append]
      have bound := casts_bound hand (two choice) targets.val (payments.val.take i.val) ht
      have hl := List.length_take_le i.val payments.val
      omega
    unfold add_card_casts_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len payments
    · have hidx : i.val < payments.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨payment,hp⟩
      cases htc : choice <;> simp only [two,htc] at *
      all_goals
        step with target_choices cur hand payment _ targets (by scalar_tac) ht as ⟨next,hn⟩
        step as ⟨nextIndex,hnext⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hnext,casts_step hand _ targets.val payments.val i.val hidx,← hp]
        simpa only [he,List.append_assoc] using hn
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have hend : i.val = payments.length := by scalar_tac
      simpa [hend] using he
  · simp [casts]

/-- Single-target programs produce one action per target/payment pair. -/
theorem single_choices_length (hand : Usize) (payment : interaction.ManaPool) (targets firsts : List Target) :
    (choices hand payment false targets firsts).length = firsts.length := by
  induction firsts with
  | nil => simp [choices]
  | cons p ps ih => simpa [choices] using congrArg Nat.succ ih

theorem single_casts_length (hand : Usize) (targets : List Target) (payments : List interaction.ManaPool) :
    (casts hand false targets payments).length = payments.length * targets.length := by
  induction payments with
  | nil => simp [casts]
  | cons p ps ih =>
    simp only [casts,List.flatMap_cons,List.length_append,single_choices_length]
    change targets.length + (casts hand false targets ps).length = (ps.length + 1) * targets.length
    rw [ih]
    simp [Nat.add_mul,Nat.add_comm]

/-- Single-target programs use a linear menu bound, while reserving capacity
    for the existing inner target enumerator's conservative bound. -/
@[step] theorem append_single (actions : alloc.vec.Vec Action) (hand : Usize)
    (targets : Slice Target) (choice : spells.TargetChoices) (payments : alloc.vec.Vec interaction.ManaPool)
    (single : two choice = false) (ht : targets.length ≤ 482)
    (hcap : actions.length + payments.length * 482 + 232806 < Usize.max) :
    add_card_casts_loop0 actions hand targets choice payments 0#usize ⦃ r =>
      r.val = actions.val ++ casts hand false targets.val payments.val ⦄ := by
  unfold add_card_casts_loop0
  apply loop.spec_decr_nat
    (fun x => payments.length - x.2.2.val)
    (fun x => x.2.1 = choice ∧ x.2.2.val ≤ payments.length ∧
      x.1.val = actions.val ++ casts hand false targets.val (payments.val.take x.2.2.val))
  · rintro ⟨cur,curChoice,i⟩ ⟨hchoice,hi,he⟩
    dsimp only at hchoice hi he
    subst curChoice
    have hb : cur.length ≤ actions.length + i.val * 482 := by
      change cur.val.length ≤ actions.val.length + i.val * 482
      rw [he,List.length_append,single_casts_length]
      have hl := List.length_take_le i.val payments.val
      have htval : targets.val.length ≤ 482 := ht
      have hm := Nat.mul_le_mul hl htval
      omega
    unfold add_card_casts_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len payments
    · have hidx : i.val < payments.val.length := by scalar_tac
      simp only [hlt,↓reduceIte]
      step as ⟨payment,hp⟩
      cases htc : choice <;> simp only [two,htc] at single
      all_goals try contradiction
      all_goals
        step with target_choices cur hand payment false targets (by scalar_tac) ht as ⟨next,hn⟩
        step as ⟨nextIndex,hnext⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hnext,casts_step hand false targets.val payments.val i.val hidx,← hp]
        simpa only [he,List.append_assoc] using hn
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have hend : i.val = payments.length := by scalar_tac
      simpa [hend] using he
  · simp [casts]

#print axioms append_single
#print axioms append_casts
#print axioms single_casts_length
end SharedProgramCastChoices
