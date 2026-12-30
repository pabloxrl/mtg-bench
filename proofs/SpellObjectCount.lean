import SpellPhysical

open Aeneas Aeneas.Std mtg_engine
namespace SpellObjectCount

/-- Token objects contribute to resource usage but not the physical inventory. -/
def tokens (board : List Permanent) : Nat :=
  (board.filter (fun p => !p.token.isNone)).length

theorem partition (board : List Permanent) :
    TokenInventory.count board + tokens board = board.length := by
  induction board with
  | nil => simp [TokenInventory.count,tokens]
  | cons p ps ih =>
    cases token : p.token <;>
      simp [TokenInventory.count,TokenInventory.physical,tokens,token] at ih ⊢ <;> omega

theorem retained (g after : Game) (h : SpellPhysical.Retained g after) (i : Fin 2) :
    tokens after.seats.val[i.val].board.val ≤ tokens g.seats.val[i.val].board.val := by
  have sub := (h i).filter (fun b => !b)
  have size := sub.length_le
  simpa [List.filter_map,Function.comp_def,SpellPhysical.key,tokens] using size

/-- Nonallocating programs may delete tokens. Thus the total zone/object count
is nonincreasing, while the separate physical-card inventory is conserved. -/
theorem zone_total_le (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : SpellNoAllocation.Program program)
    (effect : SpellProgram.Executed g after spell program first second failed) (i : Fin 2) :
    after.seats.val[i.val].hand.length + after.seats.val[i.val].library.length +
      after.seats.val[i.val].graveyard.length + after.seats.val[i.val].board.length ≤
    g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length := by
  have physical := SpellConservation.zone_total g after
    (SpellConservation.executed g after spell program first second failed effect) i
  have objects := retained g after
    (SpellPhysical.executed g after spell program first second failed domain effect) i
  have beforePartition := partition g.seats.val[i.val].board.val
  have afterPartition := partition after.seats.val[i.val].board.val
  simp only [alloc.vec.Vec.length] at *
  omega

theorem zone_bounds (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : SpellNoAllocation.Program program)
    (effect : SpellProgram.Executed g after spell program first second failed) (i : Fin 2)
    (bound : g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length + g.seats.val[i.val].board.length ≤ 40) :
    after.seats.val[i.val].hand.length + after.seats.val[i.val].library.length ≤ 40 ∧
      after.seats.val[i.val].graveyard.length ≤ 40 ∧ after.seats.val[i.val].board.length ≤ 40 := by
  have total := zone_total_le g after spell program first second failed domain effect i
  omega

#print axioms zone_total_le
#print axioms zone_bounds
end SpellObjectCount
