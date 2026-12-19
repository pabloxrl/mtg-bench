import InteractionPaymentConservation

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentFilter
open InteractionMana InteractionPaymentChoices InteractionPaymentConservation

/-- The production completion filter retains exactly fully allocated payments;
    their total equals the input allocation budget. -/
@[step] theorem complete_total (frontier : alloc.vec.Vec interaction.PartialPayment)
    (total : Nat) (hcap : frontier.length < Usize.max)
    (hc : ∀ p ∈ frontier.val, (amounts p.payment).sum + p.remaining.val = total) :
    interaction.payments_loop0_loop1 frontier (alloc.vec.Vec.new interaction.ManaPool) 0#usize ⦃ r =>
      r.val = complete frontier.val ∧ ∀ payment ∈ r.val, (amounts payment).sum = total ⦄ := by
  apply WP.spec_mono (complete_refines frontier hcap)
  intro r hr
  refine ⟨hr, ?_⟩
  rw [hr]
  exact complete_conserves frontier.val total hc

end InteractionPaymentFilter
