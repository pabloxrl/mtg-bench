import ActivatedMana
import InteractionPaymentExact

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedZeroCost
open ActivatedMana InteractionMana

theorem required_zero (i : Nat) : required zeroCost i = 0 := by
  unfold required zeroCost
  split
  · rename_i bound
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

/-- A zero-cost mana ability has exactly one affordable payment: the empty pool. -/
theorem payable_only_zero (pool payment : interaction.ManaPool)
    (payable : Payable zeroCost pool payment) : payment = zeroPool := by
  have sum : ((List.range 6).map fun i => (amounts payment)[i]!).sum = 0 := by
    have h := payable.1
    simp only [genericPaid,required_zero,Nat.sub_zero] at h
    exact h
  have each : ∀ i, i < 6 → (amounts payment)[i]! = 0 := by
    intro i hi
    apply (List.sum_eq_zero_iff.mp sum)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  cases payment with
  | mk values =>
    unfold zeroPool
    congr 1
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have bound : i < 6 := by simpa using hi
      have h := each i bound
      simp [amounts,List.getElem?_eq_getElem hi] at h
      apply UScalar.eq_of_val_eq
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Array.repeat] using h

#print axioms payable_only_zero
end ActivatedZeroCost
