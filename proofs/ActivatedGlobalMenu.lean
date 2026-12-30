import ActivatedGlobal
import InterfaceMenuSpec

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalMenu
open ActivatedGlobal InterfaceMenu

@[step] theorem total (decks : Fin 2 → cards.Deck) (g : Game) (invariant : Inv decks g) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  cases live : g.outcome with
  | some outcome =>
    rw [TurnAPI.terminal_menu g (by simp [live])]
    simp [Menu,live,alloc.vec.Vec.new]
  | none =>
    have h := invariant live
    have core := h.state.live.combat.turn.state.core
    have hand : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40 := by
      have total := ActivatedInventory.seat_total (playerDecks decks) g core.structural.inventory g.actor
      omega
    cases point : g.priority_point with
    | some window =>
      have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
      apply WP.spec_mono (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
      intro r hr
      simpa [Menu,live,point,SpellLegalMenu.menu] using hr.2
    | none =>
      cases phase : g.phase with
      | Mulligan =>
        apply WP.spec_mono (OpeningActions.mulligan_menu_spec g phase live point (h.opening (Or.inl phase)).triggers_empty)
        intro r hr
        simpa [Menu,live,phase,point] using hr
      | Bottom =>
        have opening := h.opening (Or.inr phase)
        have bound := (opening.seats (OpeningTransition.actorFin g.actor)).hand_bound
        have actorBound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7 := by
          cases actor : g.actor <;> simpa [OpeningRound.get,OpeningTransition.actorFin,OpeningTransition.actorIndex,
            TwoDeck.atPlayer,TwoDeck.player,actor] using bound
        apply WP.spec_mono (OpeningActions.bottom_menu_spec g phase live point actorBound opening.triggers_empty)
        intro r hr
        simpa [Menu,live,phase,point,DeploymentAPI.seat_at] using hr
      | Main1 =>
        apply WP.spec_mono (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live (Or.inr (Or.inl phase)))
        intro r hr
        simpa [Menu,live,phase,point,SpellLegalMenu.menu] using hr.2
      | Main2 =>
        apply WP.spec_mono (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live (Or.inr (Or.inr phase)))
        intro r hr
        simpa [Menu,live,phase,point,SpellLegalMenu.menu] using hr.2
      | Attack =>
        apply WP.spec_mono (CombatAPI.attack_domain_menu g (ActivatedAttack.attack_domain (playerDecks decks) g h.state.live.combat.turn live phase point))
        intro r hr
        simpa [Menu,live,phase,point] using hr
      | Block =>
        apply WP.spec_mono (CombatAPI.block_domain_menu g (ActivatedBlock.block_domain (playerDecks decks) g h.state.live.combat.turn h.state.live.combat.combat live phase point))
        intro r hr
        simpa [Menu,live,phase,point] using hr
      | Damage =>
        apply WP.spec_mono (ActivatedPendingDomain.menu (playerDecks decks) g h.state live h.allocations phase point)
        intro r hr
        simpa [Menu,live,phase,point] using hr
      | Cleanup =>
        apply WP.spec_mono (TurnMenus.discard_menu_spec g phase live point hand h.state.live.combat.turn.state.core.structural.triggers_empty)
        intro r hr
        simpa [Menu,live,phase,point,DeploymentAPI.seat_at] using hr

/-- Invalid requests leave the complete extracted Rust state unchanged. -/
@[step] theorem rejected (decks : Fin 2 → cards.Deck) (g : Game) (invariant : Inv decks g)
    (live : g.outcome = none) (action : Action)
    (illegal : ∀ actions, Menu g actions → action ∉ actions) :
    Game.apply g g.actor action ⦃ r => r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Inv decks r.2 ⦄ := by
  unfold Game.apply
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  step with total decks g invariant as ⟨actions,menu⟩
  rw [OpeningActions.contains_refines]
  simp [alloc.vec.Vec.deref,illegal actions.val menu,invariant]

#print axioms rejected
#print axioms total
end ActivatedGlobalMenu
