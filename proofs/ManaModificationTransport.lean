import ManaResolution
import ManaColorLand

open Aeneas Aeneas.Std mtg_engine
namespace ManaModificationTransport
open ManaObservation ManaView

theorem projected (change : spells.Modification) (p : Permanent) :
    ManaResolution.abstractPermanent (SpellModify.changed change p) =
      SpellModify.changed change (permanent p) := by
  unfold ManaResolution.abstractPermanent SpellModify.changed permanent ManaGame.land TwoDeck.permanent
  split <;> rfl

/-- The selected modification changes exact temporary fields while the source
    projection continues to erase only basic-land tap identity. -/
theorem board {a b x y : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (same : ManaObservation.board a.val = ManaObservation.board b.val)
    (left : SpellModify.BoardResult a x change id) (right : SpellModify.BoardResult b y change id) :
    ManaObservation.board x.val = ManaObservation.board y.val := by
  apply ManaResolution.map_injective
  have la := congrArg (List.map ManaResolution.abstractPermanent) left
  have rb := congrArg (List.map ManaResolution.abstractPermanent) right
  have base := congrArg (List.map (fun p => if p.id = id then SpellModify.changed change p else TwoDeck.permanent p)) same
  simp only [ManaObservation.board,List.map_map,Function.comp_def,ManaObservation.id] at base ⊢
  simp only [List.map_map,Function.comp_def,apply_ite,ManaResolution.abstract_project,projected] at la rb
  exact la.trans (base.trans rb.symm)

theorem colors {a b x y : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (same : ManaColorResources.Equivalent a.val b.val)
    (left : SpellModify.BoardResult a x change id) (right : SpellModify.BoardResult b y change id) :
    ManaColorResources.Equivalent x.val y.val := by
  have la := ManaColorLand.counts (SpellLandPreservation.modified_board left)
  have rb := ManaColorLand.counts (SpellLandPreservation.modified_board right)
  exact ⟨la.1.trans (same.1.trans rb.1.symm),
    fun color => (la.2 color).trans ((same.2 color).trans (rb.2 color).symm)⟩

end ManaModificationTransport
