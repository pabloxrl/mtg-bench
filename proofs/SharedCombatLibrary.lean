import SharedCombatAdvance
import ActivatedLibraryFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatLibrary

theorem effect (g r : Game) (execution : SharedCombatResolve.Effect g r) :
    ActivatedLibraryFrames.Retained g r := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,hm0,hm1,removal,state⟩ := execution
  have lib0 : m0.library = g.seats[0].library := by
    cases active : g.active <;>
      simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,active] using hm0.library
  have lib1 : m1.library = g.seats[1].library := by
    cases active : g.active <;>
      simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,active] using hm1.library
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removal
  rw [state]
  split_ifs <;> rw [frame] <;> refine ⟨rfl,rfl,?_⟩
  all_goals
    intro i
    fin_cases i <;> simp [Array.set_val_eq,h0.2.2.1,h1.2.2.1,lib0,lib1]

theorem advanced (g r : Game) (transition : SharedCombatAdvance.Transition g r) :
    r.turn = g.turn ∧ ActivatedDrawClock.libraries r ≤ ActivatedDrawClock.libraries g := by
  cases transition with
  | pending i next => exact ⟨rfl,le_refl _⟩
  | terminal resolved next execution over =>
    have frame := effect g resolved execution
    have one := frame.library 0
    have two := frame.library 1
    exact ⟨frame.turn,by
      change ActivatedDrawClock.libraries resolved ≤ ActivatedDrawClock.libraries g
      unfold ActivatedDrawClock.libraries
      exact Nat.add_le_add one two⟩
  | normal resolved pruned next execution live normal shape retained =>
    have frame := effect g resolved execution
    rw [shape]
    exact ⟨frame.turn,by
      change ActivatedDrawClock.libraries resolved ≤ ActivatedDrawClock.libraries g
      exact Nat.add_le_add (frame.library 0) (frame.library 1)⟩
  | early resolved pruned next execution live first shape retained =>
    have frame := effect g resolved execution
    rw [shape]
    exact ⟨frame.turn,by
      change ActivatedDrawClock.libraries resolved ≤ ActivatedDrawClock.libraries g
      exact Nat.add_le_add (frame.library 0) (frame.library 1)⟩

theorem clock (g r : Game) (transition : SharedCombatAdvance.Transition g r)
    (before : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (point : g.priority_point = none) : ActivatedDrawClock.Bounded r :=
  ActivatedDrawClock.window g r before live (advanced g r transition).1
    (advanced g r transition).2 (by simp [point])

#print axioms effect
#print axioms advanced
#print axioms clock
end SharedCombatLibrary
