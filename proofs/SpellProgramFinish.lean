import SpellProgramStructural

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramFinish
open SpellProgramStructural

theorem frame (g : Game) (controller : Player) (failed : Bool) :
    closed (SpellProgram.finish g controller failed) =
      {g with actor := g.active,outcome := (SpellProgram.finish g controller failed).outcome} := by
  unfold SpellProgram.finish
  dsimp only
  split <;> rfl

/-- Selected draw/removal/growth programs preserve life totals. A failed draw
    therefore produces the controller's deck-out, in its actual priority phase. -/
theorem valid {decks g} (h : TwoDeck.Valid decks (TwoDeck.abstract (closed g)))
    (health : ∀ p : TwoDeck.Player, 0 < ((TwoDeck.abstract g).seats p).life)
    (controller : Player) (failed : Bool)
    (empty : failed = true → (TwoDeck.atPlayer g.seats (TwoDeck.player controller)).library.val = []) :
    TwoDeck.Valid decks (TwoDeck.abstract (closed (SpellProgram.finish g controller failed))) := by
  have zero : g.seats.val[0].life ≠ 0#u16 := by
    have pos := health .one
    change 0 < g.seats.val[0].life.val at pos
    intro eq
    rw [eq] at pos
    simp at pos
  have one : g.seats.val[1].life ≠ 0#u16 := by
    have pos := health .two
    change 0 < g.seats.val[1].life.val at pos
    intro eq
    rw [eq] at pos
    simp at pos
  cases failed
  · simpa [SpellProgram.finish,SpellProgram.loses,TwoDeck.atPlayer,TwoDeck.player,zero,one] using h
  · have lib := empty rfl
    cases controller
    · have outcome : SpellResultState.OutcomeValid (TwoDeck.abstract (closed g)) (some (some .two,.emptyLibrary)) := by
        refine ⟨?_,health⟩
        simp [TwoDeck.abstract,closed,TwoDeck.other,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.player] at lib ⊢
        rw [lib]
      simpa [SpellProgram.finish,SpellProgram.loses,TwoDeck.atPlayer,TwoDeck.player,zero,one,
        closed,TwoDeck.abstract,TwoDeck.loss] using SpellResultState.outcome_valid h _ outcome
    · have outcome : SpellResultState.OutcomeValid (TwoDeck.abstract (closed g)) (some (some .one,.emptyLibrary)) := by
        refine ⟨?_,health⟩
        simp [TwoDeck.abstract,closed,TwoDeck.other,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.player] at lib ⊢
        rw [lib]
      simpa [SpellProgram.finish,SpellProgram.loses,TwoDeck.atPlayer,TwoDeck.player,zero,one,
        closed,TwoDeck.abstract,TwoDeck.loss] using SpellResultState.outcome_valid h _ outcome

end SpellProgramFinish
