import Mana
import PreventionSemantics

open Aeneas Aeneas.Std mtg_engine
namespace PreventionLegacy

theorem catalog (card : cards.Card) (registered : card.val < 52) (amount : U16) :
    PreventionSemantics.dealt (Mana.facts card).ability amount = amount := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
        PreventionSemantics.dealt facts.ability amount = amount := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> rfl
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.catalog_facts_refines card registered)

/-- The prior catalog has no prevention. Tokens likewise have no intrinsic
prevention; the expanded Dawn Elemental path uses PreventionSemantics.target. -/
theorem target (p : Permanent) (amount : U16) (registered : p.card.val < 52) :
    Permanent.damage_after_prevention p amount = .ok amount := by
  cases token : p.token with
  | none =>
    simpa only [catalog p.card registered amount] using
      PreventionSemantics.target p (Mana.facts p.card) amount token (Mana.catalog_facts_refines p.card registered)
  | some definition =>
    simp [Permanent.damage_after_prevention,Permanent.intrinsic_ability,token,core.option.Option.is_some]

#print axioms target
end PreventionLegacy
