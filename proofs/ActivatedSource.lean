import SpellTargets

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSource

noncomputable def snapshot (source : Permanent) : activated.Source :=
  { creature := match (Mana.facts source.card).card_type with | .Creature => true | _ => false
    tapped := source.tapped
    sick := source.sick
    haste := (SpellCharacteristics.grants (SpellTargets.baseKeywords (Mana.facts source.card).ability)
      source.temporary.grants).haste }

/-- The runtime cost snapshot uses the current creature type, sickness, tap state
    and effective haste, including supported temporary keyword grants. -/
theorem refines (source : Permanent) (registered : source.card.val < 52) :
    Permanent.activation_source source = .ok (snapshot source) := by
  have keywords := SpellCharacteristics.permanent_keywords_refines source
    (SpellTargets.baseKeywords (Mana.facts source.card).ability)
    (SpellTargets.keywords_refines source.card registered)
  unfold Permanent.activation_source snapshot
  rw [Mana.catalog_facts_refines source.card registered]
  simp only [bind_ok]
  cases (Mana.facts source.card).card_type <;> simp [keywords]

#print axioms refines
end ActivatedSource
