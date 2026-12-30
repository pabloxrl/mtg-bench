import ActivatedEndClosure
import ActivatedDiscard

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiscardClosure
open OpeningTransition ActivatedWindowExtras InteractionDiscard

theorem moved (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (hand graveyard : alloc.vec.Vec cards.Card) : Extras (discarded g hand graveyard) := by
  apply ActivatedDrawExtras.fields g _ (ActivatedUpkeepClosure.extras decks g domain) live
  · intro player
    cases actor : g.actor <;> cases player <;>
      simp [AdvancedSurvivors.board,discarded,InteractionActivation.seat,actorIndex,
        actor,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  · intro player
    cases actor : g.actor <;> cases player <;>
      simp [AdvancedResolve.seatAt,discarded,InteractionActivation.seat,actorIndex,
        actor,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
  · rfl
  · rfl
  · exact le_refl _

@[step] theorem applies (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (positive : 1 ≤ g.turn.val) (noCombat : g.combat.val = [])
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  have boards : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.live.combat.turn.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.length ≤ 40
    omega
  have hands : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.live.combat.turn.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.length ≤ 40
    omega
  have libraries : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40 := by
    intro p
    have total := ActivatedInventory.seat_total decks g domain.state.live.combat.turn.state.core.structural.inventory p
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.length ≤ 40
    omega
  have grave : (DeploymentAPI.seat g).graveyard.length ≤ 40 := by
    have total := ActivatedInventory.seat_total decks g domain.state.live.combat.turn.state.core.structural.inventory g.actor
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor,alloc.vec.Vec.length] at total ⊢ <;> omega
  have selected : i.val < (DeploymentAPI.seat g).hand.length := by
    cases actor : g.actor <;>
      simpa [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor] using hi
  apply WP.spec_mono (WP.spec_and
    (ActivatedDiscard.applies decks g domain.state.live.combat.turn live phase point empty mana i hi)
    (TurnAPI.discard g phase point live boards hands libraries grave
      (ActivatedDrawClock.turn_bound g domain.state.live.combat.turn.clock live) domain.state.live.combat.turn.state.core.structural.triggers_empty i selected))
  rintro r ⟨⟨ok,turn⟩,_,hand,graveyard,hh,hg,effect⟩
  have seats : DeploymentAPI.seat g = InteractionActivation.seat g := DeploymentAPI.activation_seat g
  have converted : InteractionCleanup.Effect (discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,discarded,seats] using effect
  exact ⟨ok,combine decks r.2 turn
    (ActivatedCleanupExtras.preserves _ r.2 (moved decks g domain live hand graveyard)
      live phase point positive noCombat converted)⟩

#print axioms moved
#print axioms applies
end ActivatedDiscardClosure
