import generated.MtgKernel
import MtgSpec

open Aeneas Aeneas.Std

/-- Correspondence for the actual extracted Rust lethal-damage predicate.
    No claim about the full engine, simultaneous mutation, or the compiler. -/
theorem lethal_refines (toughness marked : Aeneas.Std.U16) :
    mtg_kernel.lethal toughness marked =
      Result.ok (MtgSpec.lethal toughness.val marked.val) := by
  simp [mtg_kernel.lethal, MtgSpec.lethal]

/-- Correspondence for the actual extracted Rust remaining-life primitive. -/
theorem lose_life_refines (life damage : Aeneas.Std.U16) :
    ∃ result, mtg_kernel.lose_life life damage = Result.ok result ∧
      result.val = MtgSpec.loseLife life.val damage.val := by
  refine ⟨_, rfl, ?_⟩
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, MtgSpec.loseLife,
    UScalar.val, Nat.zero_max, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) life.hBounds)

#print axioms lethal_refines
#print axioms lose_life_refines
