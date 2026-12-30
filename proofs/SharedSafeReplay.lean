import SharedSafeAPI
import SharedDiagnostics
import SharedGlobalReplay

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeReplay

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedSafeAPI.Inv decks g)
    (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ r => SharedGlobalReplay.History g xs r ∧ SharedSafeAPI.Inv decks r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (SharedGlobalReplay.History.nil g) h
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with SharedSafeAPI.applies decks g h x.1 x.2 as ⟨result,middle,legal,atomic,preserved⟩
    apply WP.spec_mono (ih middle preserved)
    intro last tail
    exact ⟨SharedGlobalReplay.History.cons ⟨legal,atomic⟩ tail.1,tail.2⟩

/-- The actual diagnostic succeeds after every finite API history, including
histories that reach a terminal outcome or contain rejected calls. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks
        let last ← InterfaceReplay.replay g xs
        Game.check_invariants last) ⦃ result => result = .Ok () ⦄ := by
  step with SharedSafeAPI.initialized seed decks as ⟨g,opened⟩
  step with history (OpeningRound.get decks) g opened xs as ⟨last,trace,closed⟩
  exact SharedDiagnostics.game_checked ⟨closed.safe.core,closed.safe.bounds⟩

#print axioms history
#print axioms initialized
end SharedSafeReplay
