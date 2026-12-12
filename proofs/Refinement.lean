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
  simp [core.num.U16.saturating_sub, UScalar.saturating_sub, MtgSpec.loseLife]
