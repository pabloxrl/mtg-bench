import Std

/- Hand-written executable specification, NOT extracted Rust. -/
namespace MtgSpec

def loseLife (life damage : Nat) : Nat := life - damage

def lethal (toughness marked : Nat) : Bool := toughness ≤ marked

theorem life_never_increases (life damage : Nat) : loseLife life damage ≤ life := by
  simp [loseLife]

theorem life_zero_iff (life damage : Nat) : loseLife life damage = 0 ↔ life ≤ damage := by
  simp [loseLife, Nat.sub_eq_zero_iff_le]

theorem sequential_damage (life a b : Nat) :
    loseLife (loseLife life a) b = loseLife life (a + b) := by
  simp [loseLife, Nat.sub_sub]

theorem lethal_iff (toughness marked : Nat) :
    lethal toughness marked = true ↔ toughness ≤ marked := by
  simp [lethal]

structure Creature where
  toughness : Nat
  damage : Nat
  deriving Repr, DecidableEq

def survivors (board : List Creature) : List Creature :=
  board.filter fun c => !lethal c.toughness c.damage

theorem survivors_are_not_lethal (board : List Creature) (c : Creature)
    (h : c ∈ survivors board) : c.damage < c.toughness := by
  simp [survivors, lethal] at h
  omega

-- Executable checks supplement, rather than replace, universal proofs.
example : loseLife 20 24 = 0 := by decide
example : survivors [⟨2, 2⟩, ⟨4, 3⟩] = [⟨4, 3⟩] := by decide
end MtgSpec
