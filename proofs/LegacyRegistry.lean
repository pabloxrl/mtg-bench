import Mana

open Aeneas Aeneas.Std mtg_engine
namespace LegacyRegistry

/-- The prior twelve-recipe proof family excludes the new event/token recipes.
This explicit boundary is not a claim that those new compositions are proved. -/
def Deck (deck : cards.Deck) : Prop :=
  deck ≠ .TriggeredFixture ∧ deck ≠ .EffectsFixture

def Decks (decks : Player → cards.Deck) : Prop := ∀ player, Deck (decks player)

theorem card_bound (deck : cards.Deck) (legacy : Deck deck) :
    ∀ c ∈ Foundation.deckList deck, c.val < 52 := by
  cases deck <;> simp [Deck] at legacy <;> decide +kernel

theorem abstract_card_bound (deck : cards.Deck) (legacy : Deck deck) :
    ∀ c ∈ TwoDeck.deck deck, c < 52 := by
  cases deck <;> simp [Deck] at legacy <;> decide +kernel

#print axioms card_bound
end LegacyRegistry
