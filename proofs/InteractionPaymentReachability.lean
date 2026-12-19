import InteractionPaymentCompleteness

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentReachability
open InteractionMana InteractionPaymentChoices InteractionPaymentCompleteness

theorem genericPaid_mono (cost : registry.ManaCost) (payment : interaction.ManaPool)
    (n m : Nat) (h : n ≤ m) : genericPaid cost payment n ≤ genericPaid cost payment m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn]
  | succ m ih =>
    by_cases he : n = m + 1
    · simp [he]
    · have hnm : n ≤ m := by omega
      rw [genericPaid_succ]
      exact (ih hnm).trans (Nat.le_add_right _ _)

/-- A legal final payment determines an affordable next allocation when the
    current prefix has already spent exactly its prescribed generic share. -/
theorem next_allocation_affordable (pool desired : interaction.ManaPool)
    (cost : registry.ManaCost) (p : interaction.PartialPayment) (kind : Nat)
    (hk : kind < 6) (hd : Payable cost pool desired)
    (hcurrent : (amounts p.payment)[kind]! = required cost kind)
    (hbudget : p.remaining.val + genericPaid cost desired kind = cost.generic.val) :
    (amounts desired)[kind]! - required cost kind ≤ allocationLimit pool p kind := by
  have hprefix := genericPaid_mono cost desired (kind + 1) 6 (by omega)
  rw [genericPaid_succ, hd.1] at hprefix
  have hdesired := hd.2 kind hk
  unfold allocationLimit
  rw [hcurrent]
  exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- The selected next allocation is present in the production expansion. -/
theorem legal_next_present (pool desired : interaction.ManaPool)
    (cost : registry.ManaCost) (frontier : alloc.vec.Vec interaction.PartialPayment)
    (kind : Usize) (hk : kind.val < 6)
    (ha : ∀ p ∈ frontier.val, (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hcap : frontier.length * 65536 < Usize.max)
    (hd : Payable cost pool desired) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      ∀ p ∈ frontier.val,
        (amounts p.payment)[kind.val]! = required cost kind.val →
        p.remaining.val + genericPaid cost desired kind.val = cost.generic.val →
        ∃ next ∈ r.val, signature next = allocation p.payment.amounts p.remaining kind.val
          ((amounts desired)[kind.val]! - required cost kind.val) ⦄ := by
  apply WP.spec_mono (expand_covers pool frontier kind hk ha hcap)
  intro r hr p hp hcurrent hbudget
  exact hr p hp _ (next_allocation_affordable pool desired cost p kind.val hk hd hcurrent hbudget)

end InteractionPaymentReachability
