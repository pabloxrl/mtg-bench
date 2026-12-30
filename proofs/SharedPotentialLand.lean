import SharedPotential
import SharedLand

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialLand
open OpeningTransition InteractionActivation
noncomputable section

@[step] theorem plays (g : Game) (hand : Usize) (actions : alloc.vec.Vec Action)
    (budget : SharedPotential.Budget g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand hand ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : hand.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240) (identity : g.next_id.val < 255) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r => r.1 = .Ok () ∧ SharedPotential.Budget r.2 ⦄ := by
  apply WP.spec_mono (SharedLand.plays g hand actions live holder menu legal handBound inside boardBound identity)
  rintro r ⟨ok,remaining,board,next,removed,appended,advanced,state⟩
  refine ⟨ok,?_⟩
  have count := congrArg List.length removed
  simp only [List.length_eraseIdx] at count
  have index : hand.val < (seat g).hand.val.length := inside
  rw [if_pos index] at count
  rw [state]
  cases actor : g.actor <;>
    simp [SharedPotential.Budget,SharedPotential.potential,SharedPotential.unspent,
      actorIndex,seat,actor,Array.set_val_eq,alloc.vec.Vec.length,
      appended,advanced,show ActivatedPotential.credit false = 1 from rfl] at budget count index ⊢
  all_goals omega

#print axioms plays
end
end SharedPotentialLand
