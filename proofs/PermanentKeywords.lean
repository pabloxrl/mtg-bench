import Keywords
import SpellCharacteristics

open Aeneas Aeneas.Std mtg_engine
namespace PermanentKeywords

def intrinsic (p : Permanent) : keywords.Keywords :=
  match p.token with
  | none => Keywords.characteristics p.card.val
  | some .Spirit => {keywords.Keywords.NONE with flying := true}
  | some .Soldier | some .Goblin => keywords.Keywords.NONE

@[simp] theorem refines (p : Permanent) (registered : p.card.val < 52) :
    Permanent.keywords p = .ok (SpellCharacteristics.grants (intrinsic p) p.temporary.grants) := by
  cases token : p.token with
  | none =>
    simpa [intrinsic,token] using SpellCharacteristics.permanent_keywords_refines p _
      (Keywords.catalog_characteristics_refines p.card registered) token
  | some definition =>
    cases definition <;> simp [Permanent.keywords,token,tokens.Definition.keywords,
      intrinsic,SpellCharacteristics.union_refines]

/-- Intrinsic characteristics for every registered physical card and typed token. -/
theorem expanded_refines (p : Permanent) (registered : p.card.val < 60) :
    Permanent.keywords p = .ok (SpellCharacteristics.grants (intrinsic p) p.temporary.grants) := by
  cases token : p.token with
  | none =>
    simpa [intrinsic,token] using SpellCharacteristics.permanent_keywords_refines p _
      (Keywords.expanded_characteristics_refines p.card registered) token
  | some definition =>
    cases definition <;> simp [Permanent.keywords,token,tokens.Definition.keywords,
      intrinsic,SpellCharacteristics.union_refines]

theorem first (p : Permanent) : (intrinsic p).first_strike = (p.token.isNone && TwoDeck.firstStrike p.card.val) := by
  cases token : p.token with
  | none => simp [intrinsic,token,Keywords.characteristics]
  | some definition => cases definition <;> simp [intrinsic,token,keywords.Keywords.NONE]

theorem double (p : Permanent) : (intrinsic p).double_strike = (p.token.isNone && TwoDeck.doubleStrike p.card.val) := by
  cases token : p.token with
  | none => simp [intrinsic,token,Keywords.characteristics]
  | some definition => cases definition <;> simp [intrinsic,token,keywords.Keywords.NONE]

#print axioms refines
end PermanentKeywords
