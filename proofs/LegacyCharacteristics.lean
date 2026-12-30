import PermanentPower
import PermanentToughness

open Aeneas Aeneas.Std mtg_engine
namespace LegacyCharacteristics

theorem power (p : Permanent) (physical : p.token = none)
    (counter : p.plus_one_counters.val = 0)
    (base : (Mana.facts p.card).power.val ≤ 32767)
    (temporary : -32768 ≤ ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ∧
      ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ≤ 32767) :
    PermanentPower.Bounds p := by
  constructor
  · simpa [PermanentPower.printed,physical] using base
  · omega
  · simpa [PermanentPower.printed,physical] using temporary
  · simpa [PermanentPower.effective,PermanentPower.printed,physical,counter] using temporary

theorem toughness (p : Permanent) (physical : p.token = none)
    (counter : p.plus_one_counters.val = 0)
    (base : (Mana.facts p.card).toughness.val ≤ 32767)
    (temporary : -32768 ≤ ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    PermanentToughness.Bounds p := by
  constructor
  · simpa [PermanentToughness.printed,physical] using base
  · omega
  · simpa [PermanentToughness.printed,physical] using temporary
  · simpa [PermanentToughness.effective,PermanentToughness.printed,physical,counter] using temporary

#print axioms power
#print axioms toughness
end LegacyCharacteristics
