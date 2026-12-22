import ActivatedDiagnosticPass

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticBounds
open ActivatedGlobal

def Other : Action → Prop
  | .Attack _ | .FinishAttacks | .Block _ _ | .FinishBlocks | .Discard _ | .Concede => True
  | _ => False

theorem other (g r : Game) (h : Valid g) (room : g.turn.val < 83)
    (action : Action) (kind : Other action) (effect : ActivatedActionSpec.Effect g action r) : Valid r := by
  cases action <;> try contradiction
  case Attack id =>
    obtain ⟨n,p,board,combat,_,_,_,_,_,rfl⟩ := effect
    apply frame g _ h
    · rfl
    intro i
    fin_cases i <;> cases actor : g.actor <;>
      simp [OpeningTransition.actorIndex,DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,actor,Array.set_val_eq]
  case FinishAttacks => rw [effect]; exact ⟨h.turn,h.life⟩
  case Block blocker attacker =>
    obtain ⟨n,c,blockers,assigned,combat,_,_,_,_,_,_,rfl⟩ := effect
    exact ⟨h.turn,h.life⟩
  case FinishBlocks => rw [effect]; exact ⟨h.turn,h.life⟩
  case Discard i =>
    obtain ⟨hand,graveyard,_,_,step⟩ := effect
    apply cleanup (TurnAPI.discarded g hand graveyard) r ?_ room step
    apply frame g _ h
    · rfl
    intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [TurnAPI.discarded,OpeningTransition.actorIndex,DeploymentAPI.seat,OpeningRound.get,OpeningTransition.actorFin,actor,Array.set_val_eq]
  case Concede => rw [effect]; exact ⟨h.turn,h.life⟩

@[step] theorem priority_actions (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => Valid r.2 ⦄ := by
  by_cases pass : action = .Pass
  · subst action
    exact passes decks g h ho priority member
  · apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass (playerDecks decks) g h.state.live.combat.turn.state.core priority ho action member pass)
    exact fun r result => resource_frame g r.2 (live decks g h ho) result.2.2

@[step] theorem assign_player (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => Valid r.2 ⦄ := by
  apply WP.spec_mono (ActivatedAssignPlayer.assign (playerDecks decks) g h.state h.allocations phase point ho attacker actions menu member Valid ?_)
  · exact fun _ result => result.2
  · intro i c v selected sum
    exact advance decks _ (ActivatedGlobalDamage.allocated decks g h ho phase point i c selected c.assigned v rfl sum) ho phase point

@[step] theorem assign_blocker (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => Valid r.2 ⦄ := by
  apply WP.spec_mono (ActivatedAssignBlocker.assign (playerDecks decks) g h.state h.allocations phase point ho attacker blocker actions menu member Valid ?_)
  · exact fun _ result => result.2
  · intro i c xs selected length sum
    exact advance decks _ (ActivatedGlobalDamage.allocated decks g h ho phase point i c selected xs c.assigned_player length sum) ho phase point

#print axioms other
#print axioms priority_actions
#print axioms assign_player
#print axioms assign_blocker
end ActivatedDiagnosticBounds
