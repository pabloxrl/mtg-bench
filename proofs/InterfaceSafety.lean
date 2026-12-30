import ActivatedGlobalAPI

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceSafety

/-- The public domain uses physical-card inventory independently of captured
    ability snapshots and initializes all resource, combat and control bounds. -/
abbrev Domain := ActivatedGlobal.Inv

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ g => Domain (OpeningRound.get decks) g ⦄ :=
  ActivatedGlobal.initialized seed decks legacy

@[step] theorem accepted {decks g} (h : Domain decks g) (live : g.outcome = none)
    (actions : List Action) (menu : InterfaceMenu.Menu g actions) (action : Action) (member : action ∈ actions) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨actual,returned,specified⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
  exact ActivatedGlobalAccepted.accepted decks g (h live) live action actual returned specified
    (by simpa only [InterfaceMenu.unique menu specified] using member)

end InterfaceSafety
