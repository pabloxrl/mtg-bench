import Composition
import ActivatedCoreHistory

open Aeneas Aeneas.Std mtg_engine
namespace SpellResourceHistory

/-- The selected physical spell inventory bounds temporary characteristics after
    every actual typed history, without a caller-supplied resource invariant. -/
theorem bounded (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => SpellTemporaryBounds.Bounded 18 g ⦄ := by
  apply WP.spec_mono (ActivatedCoreHistory.initialized seed decks legacy calls)
  rintro g ⟨_,domain⟩
  exact ActivatedResource.bounded _ g domain.structural.inventory domain.resource

/-- Aggregate power is initialized and preserved through actual spell, combat,
    cleanup and rejection transitions for every supported deck composition. -/
theorem board_effective_power (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (calls : List (Player × Action)) :
    (do let initial ← Game.new seed decks; InterfaceReplay.replay initial calls)
      ⦃ g => ∀ player : Player,
        ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
          (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum ≤ 138 ⦄ := by
  apply WP.spec_mono (ActivatedCoreHistory.initialized seed decks legacy calls)
  rintro g ⟨_,domain⟩ player
  exact ActivatedResource.board_effective_power _ g domain.structural.inventory domain.resource player

#print axioms bounded
#print axioms board_effective_power
end SpellResourceHistory
