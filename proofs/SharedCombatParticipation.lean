import AdvancedParticipation
import PermanentKeywords

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatParticipation

/-- Both damage steps use the captured participant identities and current
double-strike grants, including typed tokens and the expanded registry. -/
theorem deals_damage (g : Game) (p : Permanent) (registered : p.card.val < 60) :
    Game.deals_damage g p = .ok (AdvancedParticipation.eligible g p) := by
  unfold Game.deals_damage
  rw [PermanentKeywords.expanded_refines p registered]
  simp only [bind_ok,CombatMenus.contains_ids,alloc.vec.Vec.deref,Slice.from_val]
  rw [AdvancedKeywords.participation_refines]
  simp [AdvancedParticipation.eligible,AdvancedKeywords.participates,
    SpellCharacteristics.grants,PermanentKeywords.double]

#print axioms deals_damage
end SharedCombatParticipation
