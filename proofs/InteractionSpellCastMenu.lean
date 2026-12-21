import InteractionPaidCastMenu
import InteractionTargetMenu

open Aeneas Aeneas.Std mtg_engine

namespace InteractionSpellCastMenu
open InteractionTargetMenu

def casts (hand : Usize) (two : Bool) (targets : List Target)
    (payments : List interaction.ManaPool) : List Action :=
  payments.flatMap (fun payment => choices hand payment two targets targets)

theorem casts_bound (hand : Usize) (two : Bool) (targets : List Target)
    (payments : List interaction.ManaPool) (ht : targets.length ≤ 82) :
    (casts hand two targets payments).length ≤ payments.length * 6806 := by
  induction payments with
  | nil => simp [casts]
  | cons p ps ih =>
    have hb := choices_bound hand p two targets targets ht
    simp only [casts, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

theorem casts_step (hand : Usize) (two : Bool) (targets : List Target)
    (payments : List interaction.ManaPool) (i : Nat) (hi : i < payments.length) :
    casts hand two targets (payments.take (i + 1)) =
      casts hand two targets (payments.take i) ++ choices hand payments[i] two targets targets := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [casts, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem append_targeted_casts (actions : alloc.vec.Vec Action) (hand : Usize)
    (targets : Slice Target) (second : U16) (payments : alloc.vec.Vec interaction.ManaPool)
    (ht : targets.length ≤ 82)
    (hcap : actions.length + payments.length * 6806 < Usize.max) :
    add_card_casts_loop1 actions hand targets second payments 0#usize ⦃ r =>
      r.val = actions.val ++ casts hand (second != 0#u16) targets.val payments.val ⦄ := by
  unfold add_card_casts_loop1
  apply loop.spec_decr_nat
    (fun x => payments.length - x.2.val)
    (fun x => x.2.val ≤ payments.length ∧
      x.1.val = actions.val ++ casts hand (second != 0#u16) targets.val (payments.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hb : cur.length ≤ actions.length + i.val * 6806 := by
      change cur.val.length ≤ actions.val.length + i.val * 6806
      rw [he, List.length_append]
      have hb := casts_bound hand (second != 0#u16) targets.val (payments.val.take i.val) ht
      have hl := List.length_take_le i.val payments.val
      omega
    unfold add_card_casts_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len payments
    · have hidx : i.val < payments.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨payment, hp⟩
      step with target_choices cur hand payment (second != 0#u16) targets
        (by scalar_tac) ht as ⟨next, hn⟩
      step as ⟨nextIndex, hnext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hnext, casts_step hand (second != 0#u16) targets.val payments.val i.val hidx, ← hp]
      simpa only [he, List.append_assoc] using hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = payments.length := by scalar_tac
      simpa [hend] using he
  · simp [casts]

end InteractionSpellCastMenu
