import SharedStateCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedStateFrame

theorem boards (g r : Game) (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (same : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board) :
    SharedStable.Stable r ∧ SharedStable.LandsZero r := by
  constructor
  · intro i p member
    rw [same i] at member
    exact stable i p member
  · intro i p member
    rw [same i] at member
    exact lands i p member

theorem core (decks : Player → cards.Deck) (g r : Game) (before : SharedStateCore.Core decks g)
    (objects : SharedObjectCore.Core decks r)
    (same : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board) : SharedStateCore.Core decks r :=
  ⟨objects,(boards g r before.stable before.lands same).1,(boards g r before.stable before.lands same).2⟩

#print axioms core
end SharedStateFrame
