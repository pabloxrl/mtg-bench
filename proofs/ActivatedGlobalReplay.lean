import ActivatedGlobalAPI
import InterfaceReplaySpec

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalReplay
open ActivatedGlobal

/-- Each typed result is retained; unsuccessful requests preserve the whole
    game. Legality is the independent phase, menu and actor relation. -/
def Step (g : Game) (p : Player) (a : Action)
    (result : core.result.Result Unit errors.ActionError) (after : Game) : Prop :=
  (result = .Ok () ↔ ActivatedGlobalAPI.Legal g p a) ∧
  (∀ error, result = .Err error → after = g)

inductive History : Game → List (Player × Action) → Game → Prop where
  | nil (g) : History g [] g
  | cons {g p a result middle xs last} : Step g p a result middle →
      History middle xs last → History g ((p,a)::xs) last

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game) (h : Inv decks g)
    (xs : List (Player × Action)) :
    InterfaceReplay.replay g xs ⦃ r => History g xs r ∧ Inv decks r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro (History.nil g) h
  | cons x xs ih =>
    unfold InterfaceReplay.replay
    step with ActivatedGlobalAPI.applies decks g h x.1 x.2 as ⟨result,middle,legal,atomic,preserved⟩
    apply WP.spec_mono (ih middle preserved)
    intro last tail
    exact ⟨History.cons ⟨legal,atomic⟩ tail.1,tail.2⟩

/-- Every finite history of actual API calls is total for every seed and
    supported ordered deck pair; no decision-state invariant is an input. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (xs : List (Player × Action))
    (legacy : LegacyRegistry.Decks (playerDecks (OpeningRound.get decks))) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g xs) ⦃ last =>
      ∃ initial, OpeningInvariant.Inv (OpeningRound.get decks) initial ∧
        History initial xs last ∧ Inv (OpeningRound.get decks) last ⦄ := by
  step with OpeningInvariant.initialized seed decks as ⟨g,opened⟩
  apply WP.spec_mono (history (OpeningRound.get decks) g (fun _ => ActivatedGlobal.opening _ _ opened legacy) xs)
  intro last tail
  exact ⟨g,opened,tail⟩

#print axioms history
#print axioms initialized
end ActivatedGlobalReplay
