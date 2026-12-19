import InteractionPaymentExact

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaidCastMenu
open InteractionMana InteractionPaymentDomain InteractionPaymentSoundness InteractionPaymentComplete InteractionPaymentExact

@[step] theorem append_casts (actions : alloc.vec.Vec Action) (hand : Usize)
    (payments : alloc.vec.Vec interaction.ManaPool)
    (hcap : actions.length + payments.length < Usize.max) :
    add_paid_casts_loop actions hand payments 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.map (Action.CastPaid hand) ⦄ := by
  unfold add_paid_casts_loop
  apply loop.spec_decr_nat
    (fun x => payments.length - x.2.val)
    (fun x => x.2.val ≤ payments.length ∧
      x.1.val = actions.val ++ (payments.val.take x.2.val).map (Action.CastPaid hand))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hlen : cur.length = actions.length + i.val := by
      change cur.val.length = actions.val.length + i.val
      rw [he]
      simp [List.length_take, Nat.min_eq_left hi]
    unfold add_paid_casts_loop.body
    by_cases hlt : i < alloc.vec.Vec.len payments
    · have hidx : i.val < payments.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨payment, hp⟩
      step as ⟨next, hn⟩
      step as ⟨nextIndex, hnext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have htake : (payments.val.take (i.val + 1)).map (Action.CastPaid hand) =
          (payments.val.take i.val).map (Action.CastPaid hand) ++ [Action.CastPaid hand payment] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx]
        simp only [Option.toList_some, List.map_append, List.map_singleton, hp]
      rw [hn, he, hnext, htake, List.append_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = payments.length := by scalar_tac
      simpa [hend] using he
  · simp

/-- The non-targeted casting menu appends exactly one action per enumerated
    payment while preserving all preceding actions and enumeration order. -/
@[step] theorem paid_casts_refines (actions : alloc.vec.Vec Action)
    (pool : interaction.ManaPool) (cost : registry.ManaCost) (hand : Usize)
    (hg : cost.generic.val ≤ 6) (hcap : actions.length + 117649 < Usize.max) :
    add_paid_casts actions pool cost hand ⦃ r =>
      ∃ payments : List interaction.ManaPool, r.val = actions.val ++ payments.map (Action.CastPaid hand) ∧
        payments.length ≤ 117649 ∧ ∀ payment, payment ∈ payments ↔ Payable cost pool payment ⦄ := by
  unfold add_paid_casts
  step with payments_exact pool cost hg as ⟨payments, hbound, hsound⟩
  step with append_casts actions hand payments (by scalar_tac) as ⟨result, hresult⟩
  exact ⟨payments.val, hresult, hbound, hsound⟩

/-- A proposed paid cast appears precisely when it was already present or its
    payment is legal. The preexisting menu prefix is preserved verbatim. -/
theorem paid_cast_membership (actions : alloc.vec.Vec Action)
    (pool desired : interaction.ManaPool) (cost : registry.ManaCost) (hand : Usize)
    (hg : cost.generic.val ≤ 6) (hcap : actions.length + 117649 < Usize.max) :
    add_paid_casts actions pool cost hand ⦃ r =>
      Action.CastPaid hand desired ∈ r.val ↔
        Action.CastPaid hand desired ∈ actions.val ∨ Payable cost pool desired ⦄ := by
  unfold add_paid_casts
  step with WP.spec_and (payments_sound pool cost hg)
    (payments_membership_iff pool desired cost hg) as ⟨payments, hbound, hsound, hmember⟩
  step with append_casts actions hand payments (by scalar_tac) as ⟨result, hresult⟩
  rw [hresult]
  simpa using or_congr Iff.rfl hmember

end InteractionPaidCastMenu
