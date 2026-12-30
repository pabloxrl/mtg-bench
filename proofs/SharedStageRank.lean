import SharedGlobal

open Aeneas Aeneas.Std mtg_engine
namespace SharedStageRank

/-- Priority windows and declaration/allocation phases follow this order.
The two strike rounds are separate stages even though both use Phase.Damage. -/
def stage (g : Game) : Nat :=
  match g.priority_point with
  | some .Upkeep => 17
  | some .Draw => 16
  | some .BeginningCombat => 14
  | some .AfterAttackers => 12
  | some .AfterBlockers => 10
  | some .AfterFirstDamage => 8
  | some .AfterDamage => 6
  | some .EndCombat => 5
  | some .EndStep => 3
  | none => match g.phase with
    | .Mulligan => 20
    | .Bottom => 20
    | .Main1 => 15
    | .Attack => 13
    | .Block => 11
    | .Damage => if g.first_damage_step then 9 else 7
    | .Main2 => 4
    | .Cleanup => 2

def outer (g : Game) : Nat := 21 * (83 - g.turn.val) + stage g

theorem bounded (g : Game) : stage g ≤ 20 := by
  cases hp : g.priority_point with
  | none => cases phase : g.phase <;> simp [stage,hp,phase]; split <;> decide
  | some window => cases window <;> simp [stage,hp]

theorem same_turn (g r : Game) (turn : r.turn = g.turn) (next : stage r < stage g) : outer r < outer g := by
  simp only [outer,turn]; omega

theorem next_turn (g r : Game) (next : r.turn.val = g.turn.val + 1)
    (bound : r.turn.val ≤ 83) : outer r < outer g := by
  have stageBound := bounded r
  unfold outer
  omega

#print axioms bounded
#print axioms same_turn
#print axioms next_turn
end SharedStageRank
