import ManaColorResources
import SpellLandPreservation

open Aeneas Aeneas.Std mtg_engine
namespace ManaColorLand
noncomputable section

/-- The ordered land projection determines every available color count. This
    connects spell preservation to the stronger mixed-color comparison. -/
theorem counts {a b : List Permanent}
    (same : SpellLandPreservation.board a = SpellLandPreservation.board b) :
    ManaColorResources.Equivalent a b := by
  classical
  have filtered (ps : List Permanent) (accept : Nat × Bool × Bool → Bool) :
      ((SpellLandPreservation.board ps).filter accept).length =
        (ps.filter (fun p => decide (TwoDeck.land p.card.val) && accept (p.card.val,p.tapped,p.token.isNone))).length := by
    simp only [SpellLandPreservation.board,List.filter_map,List.length_map,List.filter_filter]
    congr 1
    apply List.filter_congr
    intro p hp
    exact Bool.and_comm _ _
  have lands (p : Permanent) : decide (TwoDeck.land p.card.val) =
      (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [TwoDeck.land,or_assoc]
  constructor
  · have eq := congrArg (fun ps : List (Nat × Bool × Bool) => (ps.filter (fun p => p.2.2 && !p.2.1)).length) same
    rw [filtered,filtered] at eq
    unfold ManaColorResources.total Mana.available
    simpa only [lands,Bool.and_left_comm,Bool.and_assoc] using eq
  · intro color
    let select (p : Nat × Bool × Bool) := p.2.2 && !p.2.1 && decide ((Mana.catalog.val[p.1]!).color = color)
    have eq := congrArg (fun ps => (ps.filter select).length) same
    rw [filtered,filtered] at eq
    unfold ManaColorResources.count Mana.matching Mana.available Mana.facts
    simpa only [lands,select,Bool.and_left_comm,Bool.and_assoc] using eq

end
end ManaColorLand
