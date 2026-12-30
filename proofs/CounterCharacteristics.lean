import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace CounterCharacteristics

/-- Counter and temporary additions are distinct contributions. Bounds include
both Rust additions and both unsigned-to-signed casts; no wrapping is assumed
away. These premises must be proved for every admitted composition. -/
@[step] theorem power (p : Permanent) (base : cards.Facts)
    (lookup : Permanent.printed_power p = .ok base.power)
    (base_bound : base.power.val ≤ 32767)
    (counter_bound : p.plus_one_counters.val ≤ 32767)
    (temporary_bound : -32768 ≤ (base.power.val : Int) + p.temporary.power.val ∧
      (base.power.val : Int) + p.temporary.power.val ≤ 32767)
    (total_bound : -32768 ≤ (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ∧
      (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.power p ⦃ r =>
      r.val = (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ⦄ := by
  unfold Permanent.power
  rw [lookup]
  simp only [bind_ok]
  step with UScalar.hcast_inBounds_spec
  step
  step with UScalar.hcast_inBounds_spec
  step
  simp_all

@[step] theorem toughness (p : Permanent) (base : cards.Facts)
    (lookup : Permanent.printed_toughness p = .ok base.toughness)
    (base_bound : base.toughness.val ≤ 32767)
    (counter_bound : p.plus_one_counters.val ≤ 32767)
    (temporary_bound : -32768 ≤ (base.toughness.val : Int) + p.temporary.toughness.val ∧
      (base.toughness.val : Int) + p.temporary.toughness.val ≤ 32767)
    (total_bound : -32768 ≤ (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ∧
      (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.toughness p ⦃ r =>
      r.val = (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ⦄ := by
  unfold Permanent.toughness
  rw [lookup]
  simp only [bind_ok]
  step with UScalar.hcast_inBounds_spec
  step
  step with UScalar.hcast_inBounds_spec
  step
  simp_all

#print axioms power
#print axioms toughness
end CounterCharacteristics
