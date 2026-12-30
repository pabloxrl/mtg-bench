import SharedCleanupFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupStable

/-- The extra type condition is necessary: registry membership alone would
allow a zero-toughness spell card to be placed on the battlefield. -/
theorem cleared (p : Permanent) (registered : p.card.val < 60)
    (typed : SharedBoardTypeFrames.key p = true) :
    SharedStable.land (TurnSeats.cleared p) = true ∨
      (TurnSeats.cleared p).damage.val < (PermanentToughness.effective (TurnSeats.cleared p)).toNat := by
  cases token : p.token with
  | some definition =>
    right
    simp [TurnSeats.cleared,PermanentToughness.effective,PermanentToughness.printed,token,spells.Temporary.NONE]
    omega
  | none =>
    have good : TwoDeck.land p.card.val ∨ 0 < TwoDeck.toughness p.card.val := by
      simpa [SharedBoardTypeFrames.key,SharedBoardTypeFrames.allowed,token,TwoDeck.land,or_assoc] using typed
    rcases good with land | positive
    · left
      simpa [SharedStable.land,TurnSeats.cleared,token,TwoDeck.land,or_assoc] using land
    · right
      rw [← PermanentToughness.catalog p.card registered] at positive
      simp [TurnSeats.cleared,PermanentToughness.effective,PermanentToughness.printed,token,spells.Temporary.NONE]
      omega

theorem preserves (g r : Game) (effect : InteractionCleanup.Effect g r)
    (registered : SharedBoardRegistry.Registered g) (typed : SharedBoardTypeFrames.Valid g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g) :
    SharedStable.Stable r ∧ SharedStable.LandsZero r := by
  let P : Permanent → Prop := fun p => p.card.val < 60 ∧ SharedBoardTypeFrames.key p = true ∧
    (SharedStable.land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat) ∧
    (SharedStable.land p = true → p.damage.val = 0)
  have after := SharedCleanupFrames.predicates g r effect P
    (fun p h => ⟨h.1,h.2.1,cleared p h.1 h.2.1,fun _ => rfl⟩)
    (fun p h => h)
    (fun i p member => ⟨registered i p member,typed i p member,stable i p member,lands i p member⟩)
  exact ⟨fun i p member => (after i p member).2.2.1,fun i p member => (after i p member).2.2.2⟩

#print axioms cleared
#print axioms preserves
end SharedCleanupStable
