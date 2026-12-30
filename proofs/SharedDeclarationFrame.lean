import SharedLifeFrames
import SharedBoardTypeFrames
import ActivatedLibraryFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedDeclarationFrame

/-- Announcing a spell, playing a land or paying an activation cannot draw a
card. This frame retains the type condition separately from effective stats. -/
structure Frame (g r : Game) : Prop where
  life : ActivatedLifeFrames.Retained g r
  library : ∀ i : Fin 2, r.seats.val[i.val].library = g.seats.val[i.val].library
  types : SharedBoardTypeFrames.Valid g → SharedBoardTypeFrames.Valid r

theorem clock (g r : Game) (before : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (frame : Frame g r) : ActivatedDrawClock.Bounded r := by
  have fields := frame.life.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  exact ActivatedLibraryFrames.clock g r before live
    ⟨fields.1,fields.2.1,fun i => by rw [frame.library i]⟩

#print axioms clock
end SharedDeclarationFrame
