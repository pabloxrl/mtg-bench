import SharedOpeningMeasure
import SharedGlobalProgressHelpers
import SharedGlobalOpening

open Aeneas Aeneas.Std mtg_engine
namespace SharedOpeningProgress
open OpeningTransition OpeningRound Mulligan SharedGameRank SharedStageRank SharedOpeningMeasure
noncomputable section

theorem bottom_score (g : Game) (hand library : alloc.vec.Vec cards.Card) (b : U8)
    (less : b.val + 1 = (OpeningRound.get g.bottom (OpeningTransition.actorFin g.actor)).val) :
    score {g with seats := g.seats.set (actorIndex g.actor) {(OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)) with hand := hand, library := library}, bottom := g.bottom.set (actorIndex g.actor) b} + 1 = score g := by
  cases actor : g.actor <;> simp [score,actorIndex,actor,OpeningTransition.actorFin,OpeningRound.get,Array.set] at less ⊢ <;> omega

theorem declared_score (g : Game) (m : Bool)
    (empty : OpeningRound.get g.declarations (OpeningTransition.actorFin g.actor) = none) :
    score (declared g m) + 1 = score g := by
  cases actor : g.actor <;>
    simp [score,declared,actorIndex,actor,OpeningTransition.actorFin,OpeningRound.get,Array.set] at empty ⊢
  all_goals simp [empty] <;> omega

theorem advances (decks : Fin 2 → cards.Deck) (g r : Game) (before : OpeningInvariant.Inv decks g)
    (phase : g.phase = .Mulligan ∨ g.phase = .Bottom) (after : SharedGlobal.Live decks r)
    (turn : r.turn = g.turn) (changed : stage r < 20 ∨ (stage r = 20 ∧ decision r < score g)) :
    rank r < rank g := by
  have point : g.priority_point = none := by
    rcases phase with phase | phase <;> simpa [phase] using before.point
  have stageBefore : stage g = 20 := by
    rcases phase with phase | phase <;> simp [stage,point,phase]
  rcases changed with next | ⟨equal,decreased⟩
  · apply outer_decreases g r _ (SharedGameRankBound.decision_bound decks r after)
    exact same_turn g r turn (by omega)
  · rw [← decision_open g phase point] at decreased
    simp only [rank,outer,turn,equal,stageBefore]
    omega

theorem bottom (decks : Fin 2 → cards.Deck) (g r : Game) (index : Usize)
    (before : OpeningInvariant.Inv decks g) (phase : g.phase = .Bottom)
    (after : SharedGlobal.Live decks r) (effect : BottomEffect g index r) : rank r < rank g := by
  obtain ⟨hand,library,b,hh,hl,less,rfl⟩ := effect
  have point : g.priority_point = none := by simpa [phase] using before.point
  apply advances decks g _ before (Or.inr phase) after (advance_turn _)
  rcases advance_open {g with seats := g.seats.set (actorIndex g.actor) {(OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)) with hand := hand, library := library}, bottom := g.bottom.set (actorIndex g.actor) b} point with ⟨stage,decision⟩ | next
  · exact Or.inr ⟨stage,by rw [decision]; have := bottom_score g hand library b less; omega⟩
  · exact Or.inl next

#print axioms bottom_score
#print axioms declared_score
#print axioms advances
#print axioms bottom
end
end SharedOpeningProgress
