import ActivatedResolutionLife

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLiveDomain

/-- Initialized priority domain including combat membership and live life reserve. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  combat : ActivatedCombatDomain.Domain decks g
  life : ActivatedLifeClock.Bounded g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedCombatDomain.initialized seed decks legacy) (ActivatedLifeClock.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (action : Action)
    (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedCombatDomain.announces decks g domain.combat priority live action member notpass)
    (ActivatedLifeClock.announces decks g domain.combat.turn domain.life priority live action member notpass))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.combat.turn.state.core.structural.inventory domain.combat.turn.state.core.structural.identities domain.combat.turn.state.core.structural.legacy domain.combat.turn.state.core.structural.triggers_empty live priority)
  have clock : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedLifeClock.Bounded r.2 ⦄ := by
    exact InteractionPass.resolves_actor_stable g actions ActivatedLifeClock.Bounded live actual
      (by simpa only [order] using member) (domain.combat.turn.state.core.structural.protocol.owner priority) passed nonempty
      (fun rest spell stack => ActivatedResolutionLife.clock decks g domain.combat.turn.state domain.life live rest spell stack.symm) (fun _ _ valid => valid)
  apply WP.spec_mono (WP.spec_and
    (ActivatedCombatDomain.passes decks g domain.combat live priority member passed nonempty) clock)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedCombatDomain.waiting decks g domain.combat live priority member first)
    (ActivatedLifeClock.waiting decks g domain.combat.turn domain.life priority live member first))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedCombatDomain.rejected decks g action domain.combat live priority illegal)
  intro r h
  exact ⟨h.1,h.2.1,h.2.1.symm ▸ domain⟩

#print axioms initialized
#print axioms announces
#print axioms passes
#print axioms waiting
#print axioms rejected
end ActivatedLiveDomain
