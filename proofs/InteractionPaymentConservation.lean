import InteractionPaymentDomain

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentConservation
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain

 theorem sum_set_add (xs : List Nat) (i n : Nat) (hi : i < xs.length) :
    (xs.set i (xs[i]! + n)).sum = xs.sum + n := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa [List.set, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        congrArg (x + ·) (ih i hi')

/-- Allocation moves mana from the remaining generic budget to the payment,
    preserving their sum; it cannot create or discard payment units. -/
theorem allocation_conserves (p : interaction.PartialPayment) (kind n : Nat)
    (hk : kind < 6) (hn : n ≤ p.remaining.val) :
    let s := allocation p.payment.amounts p.remaining kind n
    s.1.sum + s.2 = (amounts p.payment).sum + p.remaining.val := by
  dsimp [allocation]
  rw [sum_set_add _ kind n (by simpa [amounts] using hk)]
  change (amounts p.payment).sum + n + (p.remaining.val - n) = _
  omega

theorem expansions_conserve (pool : interaction.ManaPool) (kind total : Nat)
    (frontier : List interaction.PartialPayment) (hk : kind < 6)
    (hc : ∀ p ∈ frontier, (amounts p.payment).sum + p.remaining.val = total) :
    ∀ s ∈ expansions pool kind frontier, s.1.sum + s.2 = total := by
  intro s hs
  obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  have hn' : n ≤ p.remaining.val := by
    have := List.mem_range.mp hn
    have := Nat.min_le_right ((amounts pool)[kind]! - (amounts p.payment)[kind]!) p.remaining.val
    unfold allocationLimit at *
    omega
  exact (allocation_conserves p kind n hk hn').trans (hc p hp)

@[step] theorem expand_conserves (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment) (kind : Usize) (total : Nat)
    (hk : kind.val < 6)
    (hp : ∀ p ∈ frontier.val, (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hc : ∀ p ∈ frontier.val, (amounts p.payment).sum + p.remaining.val = total)
    (hcap : frontier.length * 65536 < Usize.max) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      ∀ p ∈ r.val, (amounts p.payment).sum + p.remaining.val = total ⦄ := by
  apply WP.spec_mono (expand_refines pool frontier kind hk hp hcap)
  intro r hr p hm
  have hs : signature p ∈ expansions pool kind.val frontier.val := by
    rw [← hr]
    exact List.mem_map_of_mem hm
  exact expansions_conserve pool kind.val total frontier.val hk hc _ hs

@[step] theorem six_kinds_conserve (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hp : ∀ p ∈ frontier.val, Valid pool p) (hlen : frontier.length ≤ 1) (total : Nat)
    (hc : ∀ p ∈ frontier.val, (amounts p.payment).sum + p.remaining.val = total) :
    interaction.payments_loop0_loop0 pool frontier 0#usize ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ 117649 ∧
      ∀ p ∈ r.val, (amounts p.payment).sum + p.remaining.val = total ⦄ := by
  unfold interaction.payments_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ (∀ p ∈ x.1.val, Valid pool p) ∧ x.1.length ≤ 7 ^ x.2.val ∧
      ∀ p ∈ x.1.val, (amounts p.payment).sum + p.remaining.val = total)
  · rintro ⟨cur, kind⟩ ⟨hk, hv, hl, hcon⟩
    dsimp only at hk hv hl hcon
    unfold interaction.payments_loop0_loop0.body
    by_cases h : kind < 6#usize
    · have hkind : kind.val < 6 := by scalar_tac
      have hpow : 7 ^ kind.val ≤ 16807 := by
        have he : kind.val ≤ 5 := by omega
        exact Nat.pow_le_pow_right (by decide) he
      have hsmall : cur.length ≤ 16807 := hl.trans hpow
      simp only [h, ↓reduceIte]
      step with expand_preserves pool cur kind hkind hv (by scalar_tac) as ⟨next, hn, hlen, hsig⟩
      step
      refine ⟨by scalar_tac, hn, ?_, ?_, by scalar_tac⟩
      · rw [kind1_post, Nat.pow_succ]
        exact hlen.trans (Nat.mul_le_mul_right 7 hl)
      · intro p hp
        apply expansions_conserve pool kind.val total cur.val hkind hcon (signature p)
        rw [← hsig]
        exact List.mem_map_of_mem hp
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : kind.val = 6 := by scalar_tac
      exact ⟨hv, (by simpa [he] using hl), hcon⟩
  · simpa using And.intro hp (And.intro hlen hc)

theorem complete_conserves (frontier : List interaction.PartialPayment) (total : Nat)
    (hc : ∀ p ∈ frontier, (amounts p.payment).sum + p.remaining.val = total) :
    ∀ payment ∈ complete frontier, (amounts payment).sum = total := by
  intro payment hm
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
  by_cases h : p.remaining = 0#u16
  · simp only [h, ↓reduceIte, List.mem_singleton] at hm
    subst payment
    simpa [h] using hc p hp
  · simp [h] at hm

end InteractionPaymentConservation
