import Foundation

open Aeneas Aeneas.Std mtg_engine

namespace Catalog


/-- Derived comparisons are exact equality on the two closed enums. -/
theorem color_eq (a b : cards.Color) :
    ∃ result, cards.Color.Insts.CoreCmpPartialEqColor.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [cards.Color.Insts.CoreCmpPartialEqColor.eq,cards.Color.read_discriminant]

theorem deck_eq (a b : cards.Deck) :
    ∃ result, cards.Deck.Insts.CoreCmpPartialEqDeck.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [cards.Deck.Insts.CoreCmpPartialEqDeck.eq,cards.Deck.read_discriminant]

theorem card_clone (c : cards.Card) : cards.Card.Insts.CoreCloneClone.clone c = .ok c := by
  rfl

/-- Audit the actual extracted constant as well as its lookup function. -/
theorem table :
    cards.CATALOG.val.length = 14 ∧
    cards.CATALOG.val.map (fun (f : cards.Facts) =>
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val)) = Foundation.numericFacts := by
  decide +kernel

/-- Closed-index facts and land classification, with exact numeric facts, names
and colors. Fin 14 is the public supported card domain, not a per-move premise. -/
theorem card (id : Fin 14) :
    (∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val) = Foundation.numericFacts[id.val]!) ∧
    (∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      f.name = toStr Foundation.cardNames[id.val]!
        (by fin_cases id <;> rw [U32.max_eq] <;> decide +kernel) ∧
      f.color = (if id.val < 7 then .Green else .White)) ∧
    cards.Card.is_land (Usize.ofNat id.val (by scalar_tac)) = .ok (id.val = 0 || id.val = 7) := by
  exact ⟨Foundation.catalog_refines id,Foundation.catalog_identity_refines id,Foundation.land_refines id⟩

/-- All supported deck constructors return the exact 40-card ordered multiset,
with sixteen lands and twenty-four creatures. -/
theorem deck (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧ v.val = Foundation.deckList d ∧
      v.val.length = 40 ∧
      (v.val.filter (fun c => c.val = 0 || c.val = 7)).length = 16 ∧
      (v.val.filter (fun c => !(c.val = 0 || c.val = 7))).length = 24 := by
  obtain ⟨v,hv,he⟩ := Foundation.deck_refines d
  obtain ⟨w,hw,hsize⟩ := Foundation.deck_size_and_lands d
  have hwv : w = v := by rw [hv] at hw; exact (Result.ok_injective hw).symm
  subst w
  exact ⟨v,hv,he,hsize⟩

end Catalog
