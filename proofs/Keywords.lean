import Foundation

open Aeneas Aeneas.Std mtg_engine
namespace Keywords

/-- Independent intrinsic-keyword interpretation for the revision-bound registry. -/
abbrev flying := TwoDeck.flying
abbrev reach := TwoDeck.reach
abbrev vigilance := TwoDeck.vigilance
abbrev haste := TwoDeck.haste

def characteristics (id : Nat) : keywords.Keywords :=
  ⟨flying id, reach id, vigilance id, haste id, TwoDeck.firstStrike id, TwoDeck.doubleStrike id, TwoDeck.trample id, TwoDeck.deathtouch id, TwoDeck.lifelink id⟩

@[simp] theorem characteristics_all_refines (id : cards.Card) (h : id.val < 34) :
    cards.Card.keywords id = .ok (characteristics id.val) := by
  have all : ∀ i : Fin 34,
      cards.Card.keywords (Usize.ofNat i.val (by scalar_tac)) = .ok (characteristics i.val) := by
    intro i
    fin_cases i <;> simp [cards.Card.keywords, cards.Card.facts, cards.CATALOG,
      Array.index_usize, characteristics, flying, reach, vigilance, haste, keywords.Keywords.NONE, TwoDeck.flying, TwoDeck.reach, TwoDeck.vigilance, TwoDeck.haste, TwoDeck.firstStrike, TwoDeck.doubleStrike, TwoDeck.trample, TwoDeck.deathtouch, TwoDeck.lifelink]
  exact all ⟨id.val, h⟩

@[simp] theorem catalog_characteristics_refines (id : cards.Card) (h : id.val < 52) :
    cards.Card.keywords id = .ok (characteristics id.val) := by
  have all : ∀ i : Fin 52,
      cards.Card.keywords (Usize.ofNat i.val (by scalar_tac)) = .ok (characteristics i.val) := by
    intro i
    fin_cases i <;> simp [cards.Card.keywords, cards.Card.facts, cards.CATALOG,
      Array.index_usize, characteristics, flying, reach, vigilance, haste, keywords.Keywords.NONE, TwoDeck.flying, TwoDeck.reach, TwoDeck.vigilance, TwoDeck.haste, TwoDeck.firstStrike, TwoDeck.doubleStrike, TwoDeck.trample, TwoDeck.deathtouch, TwoDeck.lifelink]
  exact all ⟨id.val, h⟩

@[simp] theorem expanded_characteristics_refines (id : cards.Card) (h : id.val < 60) :
    cards.Card.keywords id = .ok (characteristics id.val) := by
  have all : ∀ i : Fin 60,
      cards.Card.keywords (Usize.ofNat i.val (by scalar_tac)) = .ok (characteristics i.val) := by
    intro i
    fin_cases i <;> simp [cards.Card.keywords, cards.Card.facts, cards.CATALOG,
      Array.index_usize, characteristics, flying, reach, vigilance, haste, keywords.Keywords.NONE, TwoDeck.flying, TwoDeck.reach, TwoDeck.vigilance, TwoDeck.haste, TwoDeck.firstStrike, TwoDeck.doubleStrike, TwoDeck.trample, TwoDeck.deathtouch, TwoDeck.lifelink]
  exact all ⟨id.val, h⟩

@[simp] theorem characteristics_refines (id : cards.Card) (h : id.val < 34) :
    cards.Card.keywords id = .ok (characteristics id.val) :=
  characteristics_all_refines id (by omega)

@[simp] theorem control_refines (k : keywords.Keywords) (sick : Bool) :
    keywords.Keywords.control_eligible k sick = .ok (!sick || k.haste) := by
  cases sick <;> simp [keywords.Keywords.control_eligible]

@[simp] theorem block_refines (blocker attacker : keywords.Keywords) :
    keywords.Keywords.can_block_flying blocker attacker =
      .ok (!attacker.flying || blocker.flying || blocker.reach) := by
  cases hf : attacker.flying <;> cases hb : blocker.flying <;>
    simp [keywords.Keywords.can_block_flying, hf, hb]

@[simp] theorem tapping_refines (k : keywords.Keywords) :
    keywords.Keywords.taps_to_attack k = .ok (!k.vigilance) := by rfl

/-- Haste preserves the control-history input and changes only this restriction. -/
theorem haste_control_only (k : keywords.Keywords) (h : k.haste = true) (sick : Bool) :
    keywords.Keywords.control_eligible k sick = .ok true := by simp [h]

/-- Reach on an attacker does not require the blocker to have flying/reach. -/
theorem reach_is_not_evasion (b a : keywords.Keywords) (h : a.flying = false) :
    keywords.Keywords.can_block_flying b a = .ok true := by simp [h]

end Keywords

namespace Keywords
open Aeneas Aeneas.Std mtg_engine

@[simp] theorem tap_symbol_refines (k : keywords.Keywords) (creature sick tapped : Bool) :
    keywords.Keywords.tap_symbol_eligible k creature sick tapped =
      .ok (!tapped && (!creature || !sick || k.haste)) := by
  cases creature <;> cases sick <;> cases tapped <;>
    simp [keywords.Keywords.tap_symbol_eligible, keywords.Keywords.control_eligible]

theorem haste_never_untaps (k : keywords.Keywords) (creature sick : Bool) :
    keywords.Keywords.tap_symbol_eligible k creature sick true = .ok false := by simp

end Keywords
