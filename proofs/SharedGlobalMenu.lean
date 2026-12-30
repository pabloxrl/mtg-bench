import SharedInterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalMenu
open SharedGlobal SharedInterfaceMenu

@[step] theorem total (decks : Fin 2 → cards.Deck) (g : Game) (invariant : Inv decks g) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  cases live : g.outcome with
  | some outcome =>
    rw [TurnAPI.terminal_menu g (by simp [live])]
    simp [Menu,live,alloc.vec.Vec.new]
  | none =>
    have h := invariant live
    have core := h.state
    by_cases pending : TriggerOrder.owner g.triggers ≠ none
    · apply WP.spec_mono (SharedTriggerOrdered.legal (playerDecks decks) g core.toState live (SharedProtocol.actor g core.protocol pending))
      intro r hr
      simpa [Menu,live,pending] using hr
    have owner : TriggerOrder.owner g.triggers = none := by simpa using pending
    have batch := SharedInterfaceMenu.empty g owner
    have geometry := SharedGlobal.geometry decks g h
    have hand : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40 := by
      have total := SharedInventory.total (playerDecks decks) g core.inventory g.actor
      simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val.length ≤ 40
      omega
    cases point : g.priority_point with
    | some window =>
      have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
      apply WP.spec_mono (SharedLegalMenu.from_core (playerDecks decks) g core.toCore batch live priority)
      intro r hr
      simpa [Menu,live,pending,point] using hr.2
    | none =>
      cases phase : g.phase with
      | Mulligan =>
        apply WP.spec_mono (OpeningActions.mulligan_menu_spec g phase live point (h.opening (Or.inl phase)).triggers_empty)
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr
      | Bottom =>
        have opening := h.opening (Or.inr phase)
        have bound := (opening.seats (OpeningTransition.actorFin g.actor)).hand_bound
        have actorBound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7 := by
          cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
            TwoDeck.atPlayer,TwoDeck.player,actor] using bound
        apply WP.spec_mono (OpeningActions.bottom_menu_spec g phase live point actorBound opening.triggers_empty)
        intro r hr
        simpa [Menu,live,pending,phase,point,DeploymentAPI.seat_at] using hr
      | Main1 =>
        apply WP.spec_mono (SharedLegalMenu.from_core (playerDecks decks) g core.toCore batch live (Or.inr (Or.inl phase)))
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr.2
      | Main2 =>
        apply WP.spec_mono (SharedLegalMenu.from_core (playerDecks decks) g core.toCore batch live (Or.inr (Or.inr phase)))
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr.2
      | Attack =>
        apply WP.spec_mono (SharedAttackAPI.attack_domain_menu g (SharedAttackCore.domain (playerDecks decks) g core live phase point geometry.combat batch))
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr
      | Block =>
        apply WP.spec_mono (SharedBlockAPI.block_domain_menu g (SharedGlobalDeclarations.blockDomain decks g h live phase point))
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr
      | Damage =>
        have ready := SharedDamageReadiness.ready (playerDecks decks) g core h.combat live h.flow.positive point h.allocations
        have assigned := SharedCombatAdvance.assigned_bound g ready
        apply WP.spec_mono (SharedDamageMenu.menu g ready.boards ready.unique ready.cards ready.powerBounds ready.toughness
          ready.combats (fun c hc => ⟨(ready.entries c hc).1,(h.allocations c hc).1,(assigned c hc).2⟩) phase live point batch)
        intro r hr
        simpa [Menu,live,pending,phase,point] using hr
      | Cleanup =>
        apply WP.spec_mono (TurnMenus.discard_menu_spec g phase live point hand batch)
        intro r hr
        simpa [Menu,live,pending,phase,point,DeploymentAPI.seat_at] using hr


#print axioms total
end SharedGlobalMenu
