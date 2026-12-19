import InteractionPaymentComplete

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentExact
open InteractionMana InteractionPaymentSoundness InteractionPaymentComplete

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

/-- One runtime enumeration simultaneously characterizes all proposed payments. -/
@[step] theorem payments_exact (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.length ≤ 117649 ∧ ∀ desired, desired ∈ r.val ↔ Payable cost pool desired ⦄ := by
  obtain ⟨r, he, hr⟩ := returns (payments_sound pool cost hg)
  rw [he]
  apply (WP.spec_ok r).mpr
  refine ⟨hr.1, ?_⟩
  intro desired
  have hm := payments_membership_iff pool desired cost hg
  rw [he] at hm
  exact (WP.spec_ok r).mp hm

end InteractionPaymentExact
