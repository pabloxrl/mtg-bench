import ActivatedGlobalDamagePass

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalDiscard
open OpeningTransition ActivatedGlobal

@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have domain := h.state.live.combat.turn
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have before := response decks g h (Or.inl (by simp [phase]))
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
  apply WP.spec_mono (WP.spec_and
    (ActivatedDiscardClosure.applies (playerDecks decks) g before live phase point h.flow.positive noCombat empty mana i hi)
    (WP.spec_and
      (ActivatedFlowDiscard.applies (playerDecks decks) g domain h.flow live phase point i hi)
      (TurnAPI.discard g phase point live boards hands libraries grave
        (ActivatedDrawClock.turn_bound g domain.clock live) domain.state.core.structural.triggers_empty i selected)))
  rintro r ⟨⟨ok,state⟩,⟨_,flow⟩,_,hand,graveyard,hh,hg,effect⟩
  have seats : DeploymentAPI.seat g = InteractionActivation.seat g := DeploymentAPI.activation_seat g
  have converted : InteractionCleanup.Effect (InteractionDiscard.discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,InteractionDiscard.discarded,seats] using effect
  exact ⟨ok,fun _ => ActivatedGlobalDeclarations.restored decks r.2 state flow
    (ActivatedClosedWindows.cleanup (InteractionDiscard.discarded g hand graveyard) r.2 phase converted)⟩

#print axioms applies
end ActivatedGlobalDiscard
