import SharedAcceptedProgress
import SharedGlobalReplay

open Aeneas Aeneas.Std mtg_engine
namespace SharedAcceptedHistory
open SharedGlobal SharedGameRank
noncomputable section

/-- Actual successful calls; the rank and invariant are not step premises.
Rejected calls may stutter and are deliberately outside accepted-play progress. -/
def Step (g r : Game) : Prop :=
  ∃ action, action ≠ .Concede ∧ g.outcome = none ∧ r.outcome = none ∧
    Game.apply g g.actor action = .ok (.Ok (),r)

theorem step (decks : Fin 2 → cards.Deck) (g r : Game) (before : Inv decks g) (edge : Step g r) :
    Inv decks r ∧ rank r < rank g := by
  obtain ⟨action,concession,live,alive,actual⟩ := edge
  have api := SharedGlobalAPI.applies decks g before g.actor action
  rw [actual,WP.spec_ok] at api
  obtain ⟨_,_,xs,specified,member⟩ := api.1.mp rfl
  obtain ⟨actions,menu,ordered⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total decks g before)
  have equal := SharedInterfaceUnique.menu_unique specified ordered
  have decrease := SharedAcceptedProgress.accepted decks g (before live) live action actions menu ordered
    (by simpa only [equal] using member) concession
  rw [actual,WP.spec_ok] at decrease
  exact ⟨api.2.2,decrease alive⟩

inductive History : Game → Nat → Game → Prop
  | nil (g : Game) : History g 0 g
  | cons {g middle last : Game} {n : Nat} : Step g middle → History middle n last → History g (n+1) last

theorem length_bound (decks : Fin 2 → cards.Deck) {g r : Game} {n : Nat}
    (before : Inv decks g) (history : History g n r) : Inv decks r ∧ n + rank r ≤ rank g := by
  induction history with
  | nil g => exact ⟨before,by omega⟩
  | cons edge tail ih =>
    have middle := step decks _ _ before edge
    have after := ih middle.1
    exact ⟨after.1,by omega⟩

/-- Every live accepted prefix has fewer than this many decisions. A terminal
last decision may follow; this is a proof bound, not a runtime cutoff. -/
theorem bounded (decks : Fin 2 → cards.Deck) {g r : Game} {n : Nat}
    (before : Live decks g) (history : History g n r) : n < 105840000 := by
  have length := (length_bound decks (fun _ => before) history).2
  have bound := SharedGameRankBound.bounded decks g before
  omega

#print axioms step
#print axioms length_bound
#print axioms bounded
end
end SharedAcceptedHistory
