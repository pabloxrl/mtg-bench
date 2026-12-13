import Aeneas

namespace ShuffleBits

def mix (z : BitVec 64) : BitVec 64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)
def next (s : BitVec 64) : BitVec 64 := s + 0x9e3779b97f4a7c15

def undo31 (z : BitVec 64) := z ^^^ (z >>> 31) ^^^ (z >>> 62)
def undo27 (z : BitVec 64) := z ^^^ (z >>> 27) ^^^ (z >>> 54)
def undo30 (z : BitVec 64) := z ^^^ (z >>> 30) ^^^ (z >>> 60)
def unmix (z : BitVec 64) : BitVec 64 :=
  undo30 (undo27 (undo31 z * 0x319642b2d24d8ec3) * 0x96de1b173f119089)

theorem undo31_xor (z : BitVec 64) : undo31 (z ^^^ (z >>> 31)) = z := by
  unfold undo31
  simp only [BitVec.ushiftRight_xor_distrib, ← BitVec.shiftRight_add]
  simp only [show 31 + 31 = 62 from rfl, show 31 + 62 = 93 from rfl]
  rw [BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 93)]
  ext i
  simp

theorem undo27_xor (z : BitVec 64) : undo27 (z ^^^ (z >>> 27)) = z := by
  unfold undo27
  simp only [BitVec.ushiftRight_xor_distrib, ← BitVec.shiftRight_add]
  simp only [show 27 + 27 = 54 from rfl, show 27 + 54 = 81 from rfl]
  rw [BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 81)]
  ext i
  simp

theorem undo30_xor (z : BitVec 64) : undo30 (z ^^^ (z >>> 30)) = z := by
  unfold undo30
  simp only [BitVec.ushiftRight_xor_distrib, ← BitVec.shiftRight_add]
  simp only [show 30 + 30 = 60 from rfl, show 30 + 60 = 90 from rfl]
  rw [BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 90)]
  ext i
  simp

theorem unmix_mix (z : BitVec 64) : unmix (mix z) = z := by
  simp only [unmix, mix, undo31_xor, BitVec.mul_assoc]
  have h1 : (0x94d049bb133111eb : BitVec 64) * 0x319642b2d24d8ec3 = 1 := by decide +kernel
  have h2 : (0xbf58476d1ce4e5b9 : BitVec 64) * 0x96de1b173f119089 = 1 := by decide +kernel
  rw [h1, mul_one, undo27_xor, BitVec.mul_assoc, h2, mul_one, undo30_xor]

/- For this engine's at-most-40-card piles, two consecutive rejections are
    impossible. This is exhaustive over the small output range, not over seeds. -/
set_option maxRecDepth 8192 in
theorem after_small (r : Fin 40) :
    40 ≤ (mix (next (unmix (BitVec.ofNat 64 r.val)))).toNat := by
  fin_cases r <;> decide +kernel

theorem no_consecutive_small (s : BitVec 64) (h : (mix s).toNat < 40) :
    40 ≤ (mix (next s)).toNat := by
  have eq : BitVec.ofNat 64 (mix s).toNat = mix s := by simp
  have hh := after_small ⟨(mix s).toNat, h⟩
  simpa only [eq, unmix_mix] using hh

end ShuffleBits
