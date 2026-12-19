import InteractionPaymentBudget
import InteractionPaymentMinimum

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentSoundness
open InteractionMana InteractionPaymentDomain InteractionPaymentMinimum InteractionPaymentBudget

theorem payment_sum (payment : interaction.ManaPool) :
    ((List.range 6).map (fun j => (amounts payment)[j]!)).sum = (amounts payment).sum := by
  congr 1
  apply List.ext_getElem
  · simp [amounts]
  · intro j hj hj'
    have hj6 : j < 6 := by simpa [amounts] using hj'
    simp only [List.getElem_map, List.getElem_range]
    exact getElem!_pos (amounts payment) j hj'

theorem generic_sum (cost : registry.ManaCost) (payment : interaction.ManaPool)
    (hm : Minimum cost (amounts payment)) (n : Nat) (hn : n ≤ 6) :
    genericPaid cost payment n + ((List.range n).map (required cost)).sum =
      ((List.range n).map (fun j => (amounts payment)[j]!)).sum := by
  induction n with
  | zero => simp [genericPaid]
  | succ n ih =>
    have hn6 : n < 6 := by omega
    have ih := ih (by omega)
    have hmin := hm n hn6
    simp only [genericPaid_succ, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    omega

/-- Every payment emitted by the actual runtime enumeration is accepted by
    the actual payment semantics. Completeness is a separate obligation. -/
@[step] theorem payments_sound (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Payable cost pool payment ⦄ := by
  apply WP.spec_mono (WP.spec_and (payments_budget pool cost hg) (payments_minimum pool cost hg))
  intro r hr
  refine ⟨hr.1.1, ?_⟩
  intro payment hp
  obtain ⟨ha, hb⟩ := hr.1.2 payment hp
  have hm := (hr.2.2 payment hp).2
  refine ⟨?_, ?_⟩
  · have hs := generic_sum cost payment hm 6 (by omega)
    rw [payment_sum] at hs
    omega
  · intro j hj
    exact ⟨hm j hj, ha j hj⟩

theorem enumerated_payments_accepted (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      ∀ payment ∈ r.val, interaction.ManaPool.pay pool cost payment ⦃ result => result.isSome = true ⦄ ⦄ := by
  apply WP.spec_mono (payments_sound pool cost hg)
  intro r hr payment hp
  apply WP.spec_mono (pay_accepts_iff pool payment cost)
  intro result hresult
  exact hresult.mpr (hr.2 payment hp)

end InteractionPaymentSoundness
