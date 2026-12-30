import ActivatedCoreAccepted
import InterfaceReplaySpec

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCoreHistory
open ActivatedGlobal

/-- The arithmetic/physical contract is retained even after a terminal outcome. -/
@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Inv decks g) (core : ActivatedInvariant.Domain (playerDecks decks) g)
    (p : Player) (action : Action) :
    Game.apply g p action ⦃ r => Inv decks r.2 ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  obtain ⟨r,actual,specified⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalAPI.applies decks g h p action)
  rw [actual,WP.spec_ok]
  refine ⟨specified.2.2,?_⟩
  cases result : r.1 with
  | Err error =>
    rw [specified.2.1 error result]
    exact core
  | Ok unit =>
    cases unit
    obtain ⟨live,actor,actions,menu,member⟩ := specified.1.mp result
    subst p
    obtain ⟨available,returned,ordered⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
    have checked := ActivatedCoreAccepted.accepted decks g (h live) live action available returned ordered
      (by simpa only [InterfaceMenu.unique menu ordered] using member)
    rw [actual,WP.spec_ok] at checked
    exact checked.2

@[step] theorem history (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Inv decks g) (core : ActivatedInvariant.Domain (playerDecks decks) g)
    (calls : List (Player × Action)) :
    InterfaceReplay.replay g calls ⦃ r => Inv decks r ∧ ActivatedInvariant.Domain (playerDecks decks) r ⦄ := by
  induction calls generalizing g with
  | nil => simpa [InterfaceReplay.replay] using And.intro h core
  | cons call calls ih =>
    unfold InterfaceReplay.replay
    step with applies decks g h core call.1 call.2 as ⟨result,middle,domain,physical⟩
    exact ih middle domain physical

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (playerDecks (OpeningRound.get decks)))
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => Inv (OpeningRound.get decks) g ∧ ActivatedInvariant.Domain (playerDecks (OpeningRound.get decks)) g ⦄ := by
  step with WP.spec_and (ActivatedGlobal.initialized seed decks legacy) (ActivatedInvariant.initialized seed decks legacy)
    as ⟨g,domain,physical⟩
  exact history (OpeningRound.get decks) g domain physical calls

#print axioms applies
#print axioms history
#print axioms initialized
end ActivatedCoreHistory
