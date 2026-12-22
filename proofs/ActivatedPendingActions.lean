import ActivatedPendingHistory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPendingHistory
open ActivatedGlobal

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  intro phase
  have stage := h.stage
  simp [OpeningInvariant.Stage,phase] at stage

def Other (g : Game) : Action → Prop
  | .Assign _ _ | .AssignPlayer _ | .Concede => True
  | .Attack _ | .FinishAttacks | .Block _ _ | .FinishBlocks => g.phase ≠ .Damage
  | .Discard _ => g.phase = .Cleanup
  | _ => False

theorem other (g r : Game) (h : Valid g) (action : Action) (kind : Other g action)
    (effect : ActivatedActionSpec.Effect g action r) : Valid r := by
  cases action <;> try contradiction
  case Attack id =>
    obtain ⟨n,p,board,combat,_,_,_,_,_,rfl⟩ := effect
    intro phase
    exact False.elim (kind phase)
  case FinishAttacks => rw [effect]; intro _ impossible; cases impossible
  case Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩ := effect
    intro phase
    exact False.elim (kind phase)
  case FinishBlocks => rw [effect]; intro _ impossible; cases impossible
  case Assign attacker blocker =>
    obtain ⟨i,k,c,v,_,_,_,_,_,step⟩ := effect
    exact transition _ r step
  case AssignPlayer attacker =>
    obtain ⟨i,c,v,_,_,_,_,step⟩ := effect
    exact transition _ r step
  case Discard i =>
    obtain ⟨hand,graveyard,_,_,step⟩ := effect
    exact cleanup (TurnAPI.discarded g hand graveyard) r kind step
  case Concede =>
    rw [effect]
    intro _ _ impossible
    cases impossible

@[step] theorem priority_actions (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => Valid r.2 ⦄ := by
  by_cases pass : action = .Pass
  · subst action
    apply WP.spec_mono (ActivatedPassEffect.passes decks g h ho hasPriority member)
    exact fun r result => passed g r.2 hasPriority result
  · apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass (playerDecks decks) g h.state.live.combat.turn.state.core hasPriority ho action member pass)
    intro r result
    apply priority
    simpa only [InteractionInvariant.HasPriority,result.2.2.phase,result.2.2.point] using hasPriority

#print axioms opening
#print axioms other
#print axioms priority_actions
end ActivatedPendingHistory
