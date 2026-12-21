import Composition

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceHistory

/-- The selected physical spell inventory bounds temporary characteristics after
    every actual typed history, without a caller-supplied resource invariant. -/
theorem bounded (seed : U64) (decks : Array cards.Deck 2#usize)
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => SpellTemporaryBounds.Bounded 18 g ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks calls)
  rintro g ⟨initial,initialized,history,domain⟩
  exact SpellResource.bounded _ g (SpellInventoryBridge.conserved domain.state.valid) domain.state.resources

/-- Aggregate power is initialized and preserved through actual spell, combat,
    cleanup and rejection transitions for every supported deck composition. -/
theorem board_effective_power (seed : U64) (decks : Array cards.Deck 2#usize)
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => ∀ player : Player,
        ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
          (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum ≤ 138 ⦄ := by
  apply WP.spec_mono (Composition.initialized_history seed decks calls)
  rintro g ⟨initial,initialized,history,domain⟩ player
  exact SpellResource.board_effective_power _ g (SpellInventoryBridge.conserved domain.state.valid)
    domain.state.resources player

end SpellResourceHistory
