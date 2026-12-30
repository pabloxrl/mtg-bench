import SharedReadyAPI
import SharedGlobalReplay

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyReplay

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedReadyAPI.Inv decks g)
    (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ r => SharedGlobalReplay.History g xs r ∧ SharedReadyAPI.Inv decks r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (SharedGlobalReplay.History.nil g) h
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with SharedReadyAPI.applies decks g h x.1 x.2 as ⟨result,middle,legal,atomic,preserved⟩
    apply WP.spec_mono (ih middle preserved)
    intro last tail
    exact ⟨SharedGlobalReplay.History.cons ⟨legal,atomic⟩ tail.1,tail.2⟩

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs)
      ⦃ r => SharedReadyAPI.Inv (OpeningRound.get decks) r ⦄ := by
  step with SharedReadyAPI.initialized seed decks as ⟨g,opened⟩
  apply WP.spec_mono (history (OpeningRound.get decks) g opened xs)
  exact fun r h => h.2

#print axioms history
#print axioms initialized
end SharedReadyReplay
