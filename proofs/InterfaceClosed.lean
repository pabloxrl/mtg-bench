import TurnBounds

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceClosed

def Closed (g : Game) : Prop := g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

theorem deployment {g r i land ids} (he : DeploymentAPI.Effect g i land ids r)
    (hc : Closed g) : Closed r := by
  obtain ⟨_,_,hand,board,next,_,_,_,rfl⟩ := he
  exact hc

theorem resolution {g r} (he : AdvancedResolve.Effect g r) (hc : Closed g) : Closed r := by
  have hf := AdvancedEffectFacts.frame he
  rw [hf]
  exact hc

theorem advance {g r} (he : AdvancedAdvance.Transition g r) (hc : Closed g) : Closed r := by
  cases he with
  | pending => exact hc
  | terminal => simp [Closed,InteractionCombatAdvance.finished]
  | normal result pruned hn effect live normal frame retained
  | early result pruned hn effect live normal frame retained =>
    rw [frame]
    exact resolution (r := result) effect hc

theorem assign {g r i c xs face}
    (he : AdvancedAdvance.Transition (AdvancedAllocationDomain.allocate g i c xs face) r)
    (hc : Closed g) : Closed r := by
  exact advance he hc

theorem cleanup {g r} (he : TurnCleanup.Effect g r) (hc : Closed g) : Closed r := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at he
  split at he
  · subst r; exact hc
  · obtain ⟨s0,s1,ready,turn,_,_,_,_,rfl⟩ := he
    simp [Closed]

end InterfaceClosed
