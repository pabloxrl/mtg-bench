import AdvancedAdvance
import AdvancedEffectFacts

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedFrame

/-- Combat preserves the turn counter and both libraries, including across
    early-step deaths and a subsequent normal damage step. -/
def Frame (g r : Game) : Prop := r.turn = g.turn ∧
  ∀ p, (TwoDeck.atPlayer r.seats p).library = (TwoDeck.atPlayer g.seats p).library

theorem trans {g s r : Game} (h : Frame g s) (j : Frame s r) : Frame g r :=
  ⟨j.1.trans h.1,fun p => (j.2 p).trans (h.2 p)⟩

theorem resolution {g r : Game} (he : AdvancedResolve.Effect g r) : Frame g r := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,_,_,_,hm0,hm1,hk0,hk1,rfl⟩ := he
  refine ⟨rfl,?_⟩
  intro p
  cases p <;> cases ha : g.active <;>
    simp [TwoDeck.atPlayer,Array.set_val_eq,hk0.library,hk1.library,
      hm0.library,hm1.library,AdvancedResolve.hurtSeats,AdvancedResolve.credited,
      AdvancedResolve.idx,AdvancedResolve.seatAt,TwoDeck.player,Foundation.other,ha]

theorem finish (g : Game) : Frame g (AdvancedClock.finish g) := ⟨rfl,fun _ => rfl⟩

theorem pruned {g r : Game} (h : AdvancedAdvance.Pruned g r) : Frame g r := by
  rw [h.1]
  exact ⟨rfl,fun _ => rfl⟩

theorem advance {g r : Game} (h : AdvancedAdvance.Transition g r) : Frame g r := by
  cases h with
  | pending => exact ⟨rfl,fun _ => rfl⟩
  | normal out pruned hn effect live normal frame retained =>
    rw [frame]
    exact resolution (r := out) effect
  | terminal out hn effect over => exact resolution (r := out) effect
  | early out pruned hn effect live first frame retained =>
    rw [frame]
    exact resolution (r := out) effect

def Control (g r : Game) : Prop :=
  r.actor = g.actor ∧ r.active = g.active ∧ r.turn = g.turn ∧ r.rng = g.rng

theorem Control.trans {g s r} (h : Control g s) (j : Control s r) : Control g r :=
  ⟨j.1.trans h.1,j.2.1.trans h.2.1,j.2.2.1.trans h.2.2.1,j.2.2.2.trans h.2.2.2⟩

theorem resolution_control {g r} (h : AdvancedResolve.Effect g r) : Control g r := by
  rw [AdvancedEffectFacts.frame h]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Damage decisions belong to the active player; completed steps explicitly
    restore that player's priority rather than preserving arbitrary ownership. -/
theorem control {g r} (h : AdvancedAdvance.Transition g r)
    (actor : g.actor = g.active) : Control g r := by
  cases h with
  | pending => exact ⟨rfl,rfl,rfl,rfl⟩
  | normal out pruned hn effect live normal frame retained =>
    rw [frame]
    have hf := resolution_control effect
    exact ⟨hf.2.1.trans actor.symm, hf.2⟩
  | terminal out hn effect over =>
    have hf := resolution_control effect
    exact ⟨hf.2.1.trans actor.symm, hf.2⟩
  | early out pruned hn effect live first frame retained =>
    rw [frame]
    have hf := resolution_control effect
    exact ⟨hf.2.1.trans actor.symm, hf.2⟩

end AdvancedFrame
