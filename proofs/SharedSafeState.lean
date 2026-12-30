import SharedGlobal
import ActivatedDiagnosticBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeState

/-- The arithmetic and physical diagnostic domain applies to terminal states
as well as live decisions. It does not assume the runtime diagnostic succeeds. -/
structure Valid (decks : Player → cards.Deck) (g : Game) : Prop where
  core : SharedSpendingCore.Core decks g
  bounds : ActivatedDiagnosticBounds.Valid g

 theorem clock (g : Game) (life : SharedExactClock.WindowValid g)
    (positive : 1 ≤ g.turn.val) (turn : g.turn.val ≤ 83) : ActivatedDiagnosticBounds.Valid g := by
  have ceiling : SharedExactClock.windowCeiling g ≤ 20 + 400 * g.turn.val := by
    have ordinary := SharedExactClock.ceiling_bound g positive
    unfold SharedExactClock.windowCeiling
    split <;> omega
  refine ⟨turn,?_⟩
  intro i
  fin_cases i
  · exact Nat.le_trans (life .One) ceiling
  · exact Nat.le_trans (life .Two) ceiling

 theorem fromCore (decks : Player → cards.Deck) (g : Game) (h : SharedTurnCore.Core decks g)
    (positive : 1 ≤ g.turn.val) (turn : g.turn.val ≤ 83) : Valid decks g :=
  ⟨h.toSpending,clock g h.clock positive turn⟩

 theorem live (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g)
    (live : g.outcome = none) : Valid (SharedGlobal.playerDecks decks) g :=
  fromCore _ g h.state h.flow.positive (Nat.le_of_lt (ActivatedDrawClock.turn_bound g h.state.drawClock live))

 theorem actor (decks : Player → cards.Deck) (g : Game) (p : Player) (before : Valid decks g) :
    Valid decks {g with actor := p} :=
  ⟨⟨SharedExactFrame.preserves decks g _ before.core.toExact rfl rfl rfl rfl,before.core.spending⟩,⟨before.bounds.turn,before.bounds.life⟩⟩

 theorem frame (decks : Player → cards.Deck) (g r : Game) (before : Valid decks g)
    (core : SharedSpendingCore.Core decks r) (retained : ActivatedLifeFrames.Retained g r) : Valid decks r :=
  ⟨core,ActivatedDiagnosticBounds.frame g r before.bounds (congrArg Prod.fst retained.shape) retained.life⟩

 theorem outcome (decks : Player → cards.Deck) (g : Game) (o : Option Outcome) (before : Valid decks g) :
    Valid decks {g with outcome := o} :=
  ⟨⟨SharedExactFrame.preserves decks g _ before.core.toExact rfl rfl rfl rfl,before.core.spending⟩,
    ⟨before.bounds.turn,before.bounds.life⟩⟩

#print axioms clock
#print axioms live
end SharedSafeState
