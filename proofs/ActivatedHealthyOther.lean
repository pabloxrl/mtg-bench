import ActivatedHealthyPriority

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy

def Other : Action → Prop
  | .Attack _ | .FinishAttacks | .Block _ _ | .FinishBlocks | .Assign _ _ | .AssignPlayer _ | .Discard _ | .Concede => True
  | _ => False

theorem other (g r : Game) (h : Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (action : Action) (kind : Other action) (effect : ActivatedActionSpec.Effect g action r) : Valid r := by
  cases action <;> try contradiction
  case Attack id => exact attack g r h id effect
  case FinishAttacks => rw [effect]; exact h
  case Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩ := effect
    exact h
  case FinishBlocks => rw [effect]; exact h
  case Assign attacker blocker =>
    obtain ⟨i,k,c,v,_,_,_,_,_,step⟩ := effect
    exact transition (AdvancedAllocationDomain.allocate g i c (c.assigned.set k v) c.assigned_player) r h step
  case AssignPlayer attacker =>
    obtain ⟨i,c,v,_,_,_,_,step⟩ := effect
    exact transition (AdvancedAllocationDomain.allocate g i c c.assigned v) r h step
  case Discard i =>
    obtain ⟨hand,graveyard,_,_,step⟩ := effect
    apply cleanup (TurnAPI.discarded g hand graveyard) r (discarded g hand graveyard h) ?_ step
    intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [TurnAPI.discarded,OpeningTransition.actorIndex,DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,actor,Array.set_val_eq]
    all_goals first | exact cards 0 | exact cards 1
  case Concede => rw [effect]; exact h

#print axioms other
end ActivatedHealthy
