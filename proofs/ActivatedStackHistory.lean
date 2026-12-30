import ActivatedStackTyping

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedStackHistory
open ActivatedGlobal ActivatedStackTyping

@[step] theorem initialized_typing (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => ActivatedStackTyping.opening _ g h

@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Inv decks g) (typing : Valid g) (p : Player) (action : Action) :
    Game.apply g p action ⦃ r => Inv decks r.2 ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (Composition.step_refines h p action)
  rintro ⟨result,r⟩ ⟨step,preserved⟩
  refine ⟨preserved,?_⟩
  cases result with
  | Err error => rw [step.2.1 error rfl]; exact typing
  | Ok unit =>
    cases unit
    obtain ⟨live,actor,actions,menu,member⟩ := step.1.mp rfl
    exact effects typing (selected h menu member) (step.2.2 rfl)

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Inv decks g) (typing : Valid g) (calls : List (Player × Action)) :
    InterfaceReplay.replay g calls ⦃ r => Inv decks r ∧ Valid r ⦄ := by
  induction calls generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro h typing
  | cons call calls ih =>
    unfold InterfaceReplay.replay
    step with applies decks g h typing call.1 call.2 as ⟨result,middle,domain,physical⟩
    exact ih middle domain physical

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (playerDecks (OpeningRound.get decks)))
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => Inv (OpeningRound.get decks) g ∧ Valid g ⦄ := by
  step with WP.spec_and (ActivatedGlobal.initialized seed decks legacy) (initialized_typing seed decks)
    as ⟨g,domain,physical⟩
  exact history (OpeningRound.get decks) g domain physical calls

#print axioms initialized
end ActivatedStackHistory
