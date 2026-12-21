import ManaOrderResolution
import ManaColorLand

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderModificationTransport
open ManaObservation ManaOrder

theorem projected (change : spells.Modification) (p : Permanent) :
    ManaOrderResolution.abstractPermanent (SpellModify.changed change p) =
      SpellModify.changed change (permanent p) := by
  unfold ManaOrderResolution.abstractPermanent SpellModify.changed permanent ManaGame.land TwoDeck.permanent
  split <;> rfl

/-- The selected modification changes exact temporary fields while the source
    projection continues to erase only basic-land tap identity. -/
theorem board {a b x y : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (same : ManaObservation.board a.val = ManaObservation.board b.val)
    (left : SpellModify.BoardResult a x change id) (right : SpellModify.BoardResult b y change id) :
    ManaObservation.board x.val = ManaObservation.board y.val := by
  apply ManaOrderResolution.map_injective
  have la := congrArg (List.map ManaOrderResolution.abstractPermanent) left
  have rb := congrArg (List.map ManaOrderResolution.abstractPermanent) right
  have base := congrArg (List.map (fun p => if p.id = id then SpellModify.changed change p else TwoDeck.permanent p)) same
  simp only [ManaObservation.board,List.map_map,Function.comp_def,ManaObservation.id] at base ⊢
  simp only [List.map_map,Function.comp_def,apply_ite,ManaOrderResolution.abstract_project,projected] at la rb
  exact la.trans (base.trans rb.symm)

theorem colors {a b x y : alloc.vec.Vec Permanent} {change : spells.Modification} {id : U8}
    (same : ManaColorOrder.Covers a.val b.val)
    (left : SpellModify.BoardResult a x change id) (right : SpellModify.BoardResult b y change id) :
    ManaColorOrder.Covers x.val y.val := by
  have la := ManaColorLand.counts (SpellLandPreservation.modified_board left)
  have rb := ManaColorLand.counts (SpellLandPreservation.modified_board right)
  constructor
  · rw [la.1,rb.1]; exact same.1
  · intro color; rw [la.2 color,rb.2 color]; exact same.2 color

end ManaOrderModificationTransport
