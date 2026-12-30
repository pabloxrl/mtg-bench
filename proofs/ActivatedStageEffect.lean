import ActivatedActionSpec

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedStageEffect
open OpeningTransition ActivatedGlobal ActivatedActionSpec

@[step] theorem discard (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => Effect g (.Discard i) r.2 ⦄ := by
  have domain := h.state.live.combat.turn
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have empty := h.flow.stack noPriority
  have mana := h.flow.mana noPriority
  have noCombat := h.flow.quiet (Or.inr (Or.inr (Or.inr (Or.inr phase))))
  have boards : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total (playerDecks decks) g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  have hands : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total (playerDecks decks) g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.length ≤ 40
    omega
  have libraries : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total (playerDecks decks) g domain.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.length ≤ 40
    omega
  have grave : (DeploymentAPI.seat g).graveyard.length ≤ 40 := by
    have total := ActivatedInventory.seat_total (playerDecks decks) g domain.state.core.structural.inventory g.actor
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor,alloc.vec.Vec.length] at total ⊢ <;> omega
  have selected : i.val < (DeploymentAPI.seat g).hand.length := by
    cases actor : g.actor <;>
      simpa [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor] using hi
  apply WP.spec_mono (TurnAPI.discard g phase point live boards hands libraries grave
    (ActivatedDrawClock.turn_bound g domain.clock live) domain.state.core.structural.triggers_empty i selected)
  exact fun r result => result.2

@[step] theorem assign_player (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => Effect g (.AssignPlayer attacker) r.2 ⦄ := by
  apply WP.spec_mono (ActivatedAssignPlayer.assign_detailed (playerDecks decks) g h.state h.allocations
    phase point live attacker actions menu member (Effect g (.AssignPlayer attacker)) ?_)
  · exact fun r result => result.2
  · intro i c v selected identity permitted increment bounded
    apply WP.spec_mono (ActivatedAdvanceDamage.assigned (playerDecks decks) g h.state live h.allocations phase point
      h.flow.snapshot i c selected c.assigned v rfl bounded)
    exact fun r result => ⟨i,c,v,selected,identity,permitted,increment,result.1⟩

@[step] theorem assign_blocker (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => Effect g (.Assign attacker blocker) r.2 ⦄ := by
  apply WP.spec_mono (ActivatedAssignBlocker.assign_detailed (playerDecks decks) g h.state h.allocations
    phase point live attacker blocker actions menu member (Effect g (.Assign attacker blocker)) ?_)
  · exact fun r result => result.2
  · intro i c k v selected identity blocked index increment bounded
    apply WP.spec_mono (ActivatedAdvanceDamage.assigned (playerDecks decks) g h.state live h.allocations phase point
      h.flow.snapshot i c selected (c.assigned.set k v) c.assigned_player
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) bounded)
    exact fun r result => ⟨i,k,c,v,selected,identity,blocked,index,increment,result.1⟩

#print axioms discard
#print axioms assign_player
#print axioms assign_blocker
end ActivatedStageEffect
