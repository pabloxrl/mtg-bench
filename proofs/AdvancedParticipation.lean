import SpellCharacteristics
import Keywords
import AdvancedKeywords
import CombatSupport

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedParticipation

/-- Participation depends on the snapshot, not damage dealt in the prior step. -/
def eligible (g : Game) (p : Permanent) : Bool :=
  if g.first_damage_step then decide (p.id ∈ g.early_participants.val)
  else !decide (p.id ∈ g.early_participants.val) || ((p.token.isNone && TwoDeck.doubleStrike p.card.val) || p.temporary.grants.double_strike)

@[simp] theorem deals_damage (g : Game) (p : Permanent) (hc : p.card.val < 52) :
    Game.deals_damage g p = .ok (eligible g p) := by
  cases token : p.token with
  | none =>
    unfold Game.deals_damage
    rw [SpellCharacteristics.permanent_keywords_refines p _
      (Keywords.catalog_characteristics_refines p.card hc) token]
    simp only [bind_ok, CombatMenus.contains_ids, alloc.vec.Vec.deref, Slice.from_val]
    rw [AdvancedKeywords.participation_refines]
    simp [eligible,token,AdvancedKeywords.participates,SpellCharacteristics.grants,Keywords.characteristics]
  | some definition =>
    cases definition <;>
      simp [Game.deals_damage,Permanent.keywords,token,tokens.Definition.keywords,
        SpellCharacteristics.union_refines,AdvancedKeywords.participation_refines,
        CombatMenus.contains_ids,alloc.vec.Vec.deref,Slice.from_val,eligible,
        AdvancedKeywords.participates,SpellCharacteristics.grants,keywords.Keywords.NONE]

theorem eligible_abstract (g : Game) (p : Permanent) :
    eligible g p = TwoDeck.dealsDamage (TwoDeck.abstract g) (TwoDeck.permanent p) := by
  have hm : p.id.val ∈ g.early_participants.val.map UScalar.val ↔ p.id ∈ g.early_participants.val := by
    constructor
    · intro hh
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hh
      have eq : q = p.id := by scalar_tac
      simpa [eq] using hq
    · intro hp
      exact List.mem_map.mpr ⟨p.id,hp,rfl⟩
  simp only [eligible, TwoDeck.dealsDamage, TwoDeck.abstract, TwoDeck.permanent, hm]

end AdvancedParticipation
