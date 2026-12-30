import ActivatedAllocationResolution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResponseDomain

/-- The response-window invariant includes zero pending damage assignments.
    Damage-assignment decisions use the separate bounded-allocation contract. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  state : ActivatedTightPriority.Domain decks g
  zero : ActivatedAllocations.Zero g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedTightPriority.initialized seed decks legacy) (ActivatedAllocations.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedAllocations.announces decks g domain.state domain.zero priority live action member notpass)
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have core := domain.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have zero : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedAllocations.Zero r.2 ⦄ := by
    exact InteractionPass.resolves_actor_stable g actions ActivatedAllocations.Zero live actual
      (by simpa only [order] using member) (core.structural.protocol.owner priority) passed nonempty
      (fun rest spell stack => ActivatedAllocationResolution.resolves decks g core domain.state.live.combat.turn.state.geometry domain.zero rest spell stack.symm) (fun _ _ valid => valid)
  apply WP.spec_mono (WP.spec_and
    (ActivatedTightMixed.passes decks g domain.state live priority member passed nonempty) zero)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedTightPriority.waiting decks g domain.state live priority member first
  have core := domain.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have actualStep := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (core.structural.protocol.owner priority) first
  rw [actualStep,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,domain.zero⟩

theorem resolver (decks : Player → cards.Deck) (g : Game) (domain : Domain decks g)
    (live : g.outcome = none) : AdvancedResolve.Domain g :=
  ActivatedResolverDomain.resolve decks g domain.state live (ActivatedAllocations.bounds g domain.zero)

#print axioms initialized
#print axioms announces
#print axioms passes
#print axioms waiting
#print axioms resolver
end ActivatedResponseDomain
