import TurnBounds

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceClosed

def Closed (g : Game) : Prop := g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

theorem deployment {g r i land ids} (he : DeploymentAPI.Effect g i land ids r)
    (hc : Closed g) : Closed r := by
  obtain ⟨hand,board,next,_,_,_,rfl⟩ := he
  exact hc

theorem resolution {g r} (he : CombatResolution.Effect g r) : Closed r := by
  obtain ⟨damage,f,life,m0,m1,out0,out1,_,_,_,_,_,_,_,rfl⟩ := he
  simp [Closed]

theorem advance {g r} (he : CombatFinish.Advance g r) (hc : Closed g) : Closed r := by
  rcases he with ⟨_,he⟩ | ⟨_,_,rfl⟩
  · exact resolution he
  · exact hc

theorem assign {g r a b} (he : CombatAssign.Effect g a b r) (hc : Closed g) : Closed r := by
  obtain ⟨i,k,c,v,_,_,_,_,_,_,he⟩ := he
  exact advance he hc

theorem cleanup {g r} (he : TurnCleanup.Effect g r) (hc : Closed g) : Closed r := by
  unfold TurnCleanup.Effect at he
  split at he
  · subst r; exact hc
  · obtain ⟨s0,s1,ready,library,hand,turn,_,_,_,_,he⟩ := he
    rcases he with ⟨_,_,_,rfl⟩ | ⟨c,_,_,rfl⟩ <;> simp [Closed]

end InterfaceClosed
