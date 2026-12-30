import SharedCombatExtension
import SharedDeclarationFrame
import ActivatedFlow
import ActivatedAllocations
import SharedTapBoard

open Aeneas Aeneas.Std mtg_engine
namespace SharedDeclarationControl

/-- Announcements preserve combat entries and existing object identities.
New lands extend the battlefield; tap/payment changes preserve the key. -/
structure Frame (g r : Game) : Prop where
  active : r.active = g.active
  combat : r.combat = g.combat
  objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
    (r.seats.val[i.val].board.val.map SharedCombatContinuity.key)

 theorem membership (g r : Game) (frame : Frame g r) (before : SharedCombatMembership.Valid g) :
    SharedCombatMembership.Valid r :=
  SharedCombatExtension.preserves g r before frame.objects frame.active frame.combat

 theorem flow (g r : Game) (frame : Frame g r) (life : ActivatedLifeFrames.Retained g r)
    (before : ActivatedFlow.Valid g) (priority : InteractionInvariant.HasPriority g) : ActivatedFlow.Valid r := by
  have fields := life.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  exact ActivatedFlow.priority_frame g r before priority fields.2.2.1 fields.2.1 fields.1
    (fun empty => by rw [frame.combat,empty]) fields.2.2.2.1 fields.2.2.2.2

 theorem zero (g r : Game) (frame : Frame g r) (before : ActivatedAllocations.Zero g) :
    ActivatedAllocations.Zero r := ActivatedAllocations.frame g r before frame.combat

 theorem boards (g r : Game) (active : r.active = g.active) (combat : r.combat = g.combat)
    (boards : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board) : Frame g r := by
  refine ⟨active,combat,?_⟩
  intro i
  rw [boards i]

theorem tapped (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (selected : (InteractionActivation.seat g).board.val[index.val]? = some p) :
    Frame g (SharedTapBoard.committed g p index paid) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  rw [SharedTapBoard.maps g p index paid selected SharedCombatContinuity.key (by intros; rfl) i]

#print axioms membership
#print axioms flow
#print axioms zero
end SharedDeclarationControl
