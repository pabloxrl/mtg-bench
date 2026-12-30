import ActivatedCorePass
import ActivatedPriorityEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCoreStages
open ActivatedGlobal

@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves (h.opening (Or.inl phase)) phase m legal)
  exact fun r result => ⟨result.1,(ActivatedGlobal.opening decks r.2 result.2.1 h.state.live.combat.turn.state.core.structural.legacy).state.live.combat.turn.state.core⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves (h.opening (Or.inr phase)) phase index legal)
  exact fun r result => ⟨result.1,(ActivatedGlobal.opening decks r.2 result.2.1 h.state.live.combat.turn.state.core.structural.legacy).state.live.combat.turn.state.core⟩

@[step] theorem concede (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : Action.Concede ∈ actions.val) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedGlobalOpening.concede decks g live actions actual member)
    (ActivatedPriorityEffect.concede g live actions actual member))
  rintro r ⟨⟨ok,_⟩,effect⟩
  refine ⟨ok,?_⟩
  change r.2 = _ at effect
  rw [effect]
  apply ActivatedCoreFrame.preserves (playerDecks decks) g _ h.state.live.combat.turn.state.core
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ⟨h.state.live.combat.turn.state.core.structural.protocol.active,h.state.live.combat.turn.state.core.structural.protocol.owner⟩

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ CombatAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact ActivatedCorePass.projected (ActivatedDeclarationClosure.attack (playerDecks decks) g
    (response decks g h (Or.inl (by simp [phase]))) live phase point
    (h.flow.activeActor point (Or.inl phase)) (h.flow.stack noPriority) (h.flow.mana noPriority) id member)

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ CombatAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  exact ActivatedCorePass.projected (ActivatedDeclarationClosure.block (playerDecks decks) g
    (response decks g h (Or.inl (by simp [phase]))) live phase point (h.flow.blockActor point phase) blocker attacker member)

@[step] theorem attacks_done (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact ActivatedCorePass.projected (ActivatedDeclarationClosure.attacks_done (playerDecks decks) g
    (response decks g h (Or.inl (by simp [phase]))) live phase point
    (h.flow.stack noPriority) (h.flow.mana noPriority))

@[step] theorem blocks_done (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact ActivatedCorePass.projected (ActivatedDeclarationClosure.blocks_done (playerDecks decks) g
    (response decks g h (Or.inl (by simp [phase]))) live phase point
    (h.flow.stack noPriority) (h.flow.mana noPriority))

@[step] theorem discard (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  exact ActivatedCorePass.projected (ActivatedDiscardClosure.applies (playerDecks decks) g
    (response decks g h (Or.inl (by simp [phase]))) live phase point h.flow.positive
    (h.flow.quiet (Or.inr (Or.inr (Or.inr (Or.inr phase)))))
    (h.flow.stack noPriority) (h.flow.mana noPriority) i hi)

@[step] theorem assign_player (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  apply ActivatedAssignPlayer.assign (playerDecks decks) g h.state h.allocations phase point live attacker actions menu member
    (ActivatedInvariant.Domain (playerDecks decks))
  intro i c v selected sum
  exact ActivatedDamageCore.assigned decks g h live phase point i c selected c.assigned v rfl sum

@[step] theorem assign_blocker (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain (playerDecks decks) r.2 ⦄ := by
  apply ActivatedAssignBlocker.assign (playerDecks decks) g h.state h.allocations phase point live attacker blocker actions menu member
    (ActivatedInvariant.Domain (playerDecks decks))
  intro i c xs selected length sum
  exact ActivatedDamageCore.assigned decks g h live phase point i c selected xs c.assigned_player length sum

#print axioms declaration
#print axioms concede
#print axioms attack
#print axioms blocks_done
#print axioms discard
#print axioms assign_blocker
end ActivatedCoreStages
