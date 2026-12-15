import TurnBounds

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceClosed

def Closed (g : Game) : Prop := g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

theorem deployment {g r i land ids} (he : DeploymentAPI.Effect g i land ids r)
    (hc : Closed g) : Closed r := by
  obtain ⟨hand,board,next,_,_,_,rfl⟩ := he
  exact hc

theorem resolution {g r} (he : AdvancedResolve.Effect g r) (hc : Closed g) : Closed r := by
  have hf := AdvancedEffectFacts.frame he
  rw [hf]
  exact hc

theorem advance {g r} (he : AdvancedAdvance.Transition g r) (hc : Closed g) : Closed r := by
  cases he with
  | pending => exact hc
  | normal => simp [Closed,AdvancedClock.finish]
  | early_terminal => simp [Closed,AdvancedClock.finish]
  | early_normal => simp [Closed,AdvancedClock.finish]
  | early_pending first second i hn hf he ho hr hp =>
    rw [hr.1]
    exact resolution (r := first) he hc

theorem assign {g r i c xs face}
    (he : AdvancedAdvance.Transition (AdvancedAllocationDomain.allocate g i c xs face) r)
    (hc : Closed g) : Closed r := by
  exact advance he hc

theorem cleanup {g r} (he : TurnCleanup.Effect g r) (hc : Closed g) : Closed r := by
  unfold TurnCleanup.Effect at he
  split at he
  · subst r; exact hc
  · obtain ⟨s0,s1,ready,library,hand,turn,_,_,_,_,he⟩ := he
    rcases he with ⟨_,_,_,rfl⟩ | ⟨c,_,_,rfl⟩ <;> simp [Closed]

end InterfaceClosed
