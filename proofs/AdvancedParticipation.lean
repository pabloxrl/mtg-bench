import Keywords
import AdvancedKeywords
import CombatSupport

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedParticipation

/-- Participation depends on the snapshot, not damage dealt in the prior step. -/
def eligible (g : Game) (p : Permanent) : Bool :=
  if g.first_damage_step then decide (p.id ∈ g.early_participants.val)
  else !decide (p.id ∈ g.early_participants.val) || TwoDeck.doubleStrike p.card.val

@[simp] theorem deals_damage (g : Game) (p : Permanent) (hc : p.card.val < 32) :
    Game.deals_damage g p = .ok (eligible g p) := by
  unfold Game.deals_damage
  rw [Keywords.characteristics_all_refines p.card hc]
  simp only [bind_ok, CombatMenus.contains_ids, alloc.vec.Vec.deref, Slice.from_val]
  rw [AdvancedKeywords.participation_refines]
  rfl

end AdvancedParticipation
