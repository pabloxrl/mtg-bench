import SpellTargets

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSource

noncomputable def snapshot (source : Permanent) : activated.Source :=
  { creature := !SpellTargets.permanentLand source
    tapped := source.tapped
    sick := source.sick
    haste := (SpellCharacteristics.grants (SpellTargets.intrinsicKeywords source)
      source.temporary.grants).haste }

/-- The runtime cost snapshot uses the current creature type, sickness, tap state
    and effective haste, including supported temporary keyword grants. -/
theorem refines (source : Permanent) (registered : source.card.val < 52) :
    Permanent.activation_source source = .ok (snapshot source) := by
  unfold Permanent.activation_source snapshot
  rw [SpellTargets.permanent_land source registered,SpellTargets.permanent_keywords source registered]
  simp only [bind_ok]
  cases SpellTargets.permanentLand source <;> rfl

#print axioms refines
end ActivatedSource
