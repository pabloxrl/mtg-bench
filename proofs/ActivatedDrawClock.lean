import ActivatedOpening

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDrawClock
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Upkeep has one pending mandatory draw. All other live boundaries have
    consumed that turn's draw, except the initial turn which is skipped. -/
def allowance (point : Option PriorityPoint) : Nat := if point = some .Upkeep then 1 else 0
def libraries (g : Game) : Nat := g.seats.val[0].library.length + g.seats.val[1].library.length
def Bounded (g : Game) : Prop := g.outcome = none → libraries g + g.turn.val ≤ 81 + allowance g.priority_point

theorem turn_bound (g : Game) (clock : Bounded g) (live : g.outcome = none) : g.turn.val < 83 := by
  have bound := clock live
  unfold allowance at bound
  split at bound <;> omega

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Bounded g := by
  intro live
  have one := (h.seats 0).total
  have two := (h.seats 1).total
  change g.seats.val[0].hand.length + g.seats.val[0].library.length = 40 at one
  change g.seats.val[1].hand.length + g.seats.val[1].library.length = 40 at two
  simp only [libraries,h.turn]
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Bounded g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => opening (OpeningRound.get decks) g h

/-- Paying costs and resolving optional draws cannot replenish a library. -/
theorem retained (g r : Game) (clock : Bounded g) (live : g.outcome = none)
    (turn : r.turn = g.turn) (point : r.priority_point = g.priority_point)
    (remaining : libraries r ≤ libraries g) : Bounded r := by
  intro _
  have before := clock live
  rw [turn,point]
  omega

/-- Non-upkeep windows can change without consuming pending draw credit. -/
theorem window (g r : Game) (clock : Bounded g) (live : g.outcome = none)
    (turn : r.turn = g.turn) (remaining : libraries r ≤ libraries g)
    (old : g.priority_point ≠ some .Upkeep) : Bounded r := by
  intro _
  have before := clock live
  simp only [allowance,if_neg old] at before
  rw [turn]
  omega

/-- Cleanup increments the turn and creates exactly one pending-draw credit. -/
theorem cleanup (g r : Game) (clock : Bounded g) (live : g.outcome = none)
    (turn : r.turn.val = g.turn.val + 1) (remaining : libraries r ≤ libraries g)
    (old : g.priority_point ≠ some .Upkeep) (point : r.priority_point = some .Upkeep) : Bounded r := by
  intro _
  have before := clock live
  simp only [allowance,if_neg old] at before
  simp only [point,allowance,↓reduceIte]
  omega

/-- A successful upkeep draw consumes the pending credit; exhaustion instead
    terminates the game and needs no live turn bound. -/
theorem drawn (g r : Game) (clock : Bounded g) (live : g.outcome = none)
    (turn : r.turn = g.turn) (remaining : libraries r + 1 = libraries g)
    (point : g.priority_point = some .Upkeep) : Bounded r := by
  intro _
  have before := clock live
  simp only [point,allowance,↓reduceIte] at before
  rw [turn]
  omega

#print axioms initialized
#print axioms turn_bound
#print axioms retained
#print axioms window
#print axioms cleanup
#print axioms drawn
end
end ActivatedDrawClock
