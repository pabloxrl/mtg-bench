import SharedDiscard
import SharedEndStep
import ActivatedFlowCleanup

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupControls
open ActivatedFlow ActivatedFlowWindows ActivatedWindowFrames

 structure Controls (g : Game) : Prop where
  flow : ActivatedFlow.Valid g
  combat : g.combat.val = []
  pending : g.triggers.pending.val = []
  closed : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

 theorem effect (g r : Game) (flow : ActivatedFlow.Valid g) (phase : g.phase = .Cleanup)
    (pending : g.triggers.pending.val = []) (effect : InteractionCleanup.Effect g r) : Controls r := by
  have after := ActivatedFlowCleanup.effect g r flow phase effect
  have batch := ActivatedFlowCleanup.effect_triggers g r effect
  have combat := flow.quiet (Or.inr (Or.inr (Or.inr (Or.inr phase))))
  refine ⟨after,?_,by rw [batch,pending],?_⟩
  · unfold InteractionCleanup.Effect at effect
    split at effect
    · rw [effect]; exact combat
    · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
      exact combat
  · unfold InteractionCleanup.Effect at effect
    split at effect
    · rw [effect]; simp [phase]
    · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
      simp

open OpeningTransition OpeningActions InteractionActivation InteractionInventory InteractionDiscard

@[step] theorem discard (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (flow : ActivatedFlow.Valid g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (positive : 1 ≤ g.turn.val)
    (pending : g.triggers.pending.val = [])
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Controls r.2 ⦄ := by
  have bounds := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boards : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 240 := by
    intro p
    cases p
    · exact bounds 0
    · exact bounds 1
  have hands : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40 := by
    intro p
    have total := SharedInventory.total decks g before.inventory p
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.val.length ≤ 40
    omega
  have libraries : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40 := by
    intro p
    have total := SharedInventory.total decks g before.inventory p
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.val.length ≤ 40
    omega
  have grave : (DeploymentAPI.seat g).graveyard.length ≤ 40 := by
    have total := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor,alloc.vec.Vec.length] at total ⊢ <;> omega
  have selected : i.val < (DeploymentAPI.seat g).hand.length := by
    cases actor : g.actor <;>
      simpa [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor] using hi
  apply WP.spec_mono (SharedDiscardAPI.discard g phase point live boards hands libraries grave
    (ActivatedDrawClock.turn_bound g before.drawClock live) pending i selected)
  rintro r ⟨ok,hand,graveyard,hh,hg,effect⟩
  have seats : DeploymentAPI.seat g = InteractionActivation.seat g := by
    cases actor : g.actor <;> simp [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor]
  have converted : InteractionCleanup.Effect (discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,discarded,seats] using effect
  exact ⟨ok,SharedCleanupControls.effect _ r.2 (ActivatedFlowCleanup.discarded g flow hand graveyard) phase pending converted⟩

@[step] theorem end_step (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main2) (point : g.priority_point = some .EndStep)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Controls r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := core.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply WP.spec_mono (InteractionPass.advances g actions
    Controls live actual
    member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.pending))
  · intro r result
    exact result
  · intro pool zero
    let before := {cleared g pool with phase := .Cleanup,priority_point := none}
    have beforeFlow : Valid before := by
      refine ⟨⟨by trivial,?_⟩,valid.positive,?_,fun _ => empty,fun _ => cleared_pools g pool zero,?_,?_,valid.snapshot⟩
      · intro _ _
        change {active := g.priority.active,holder := g.priority.active,passed := false : interaction.PriorityWindow} = _
        rw [core.protocol.active]
        rfl
      · intro _
        exact valid.quiet (Or.inr (Or.inr (Or.inr (Or.inl phase))))
      · intros; rfl
      · simp [before]
    have turn := ActivatedDrawClock.turn_bound g core.drawClock live
    have bounds := SharedObjectBounds.boards g core.resources.1 core.resources.2.1
    have boards : ∀ p, (InteractionCleanup.seatAt before p).board.length ≤ 240 := by
      intro p
      cases p
      · exact bounds 0
      · exact bounds 1
    change Game.advance_priority_window (cleared g pool) ⦃ r => Controls r ⦄
    rw [InteractionBoundaries.end_step (cleared g pool) point]
    change Game.cleanup before ⦃ r => Controls r ⦄
    apply WP.spec_mono (SharedCleanupExecution.cleanup before boards (by change g.turn.val < 65535; omega))
    intro r cleaned
    exact SharedCleanupControls.effect before r beforeFlow rfl pending cleaned

#print axioms end_step
#print axioms effect
#print axioms discard
end SharedCleanupControls
