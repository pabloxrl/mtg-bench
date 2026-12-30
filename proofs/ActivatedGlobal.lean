import ActivatedDamageResponse

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobal

abbrev playerDecks (decks : Fin 2 → cards.Deck) := fun p => decks (OpeningTransition.actorFin p)

/-- The unified live-state contract includes both resource conditions and the
    initialized control facts needed at every supported decision boundary. -/
structure Live (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  state : ActivatedTightPriority.Domain (playerDecks decks) g
  flow : ActivatedFlow.Valid g
  allocations : ActivatedResolverDomain.Allocations g
  zero : ActivatedDamageResponse.Required g → ActivatedAllocations.Zero g
  opening : g.phase = .Mulligan ∨ g.phase = .Bottom → OpeningInvariant.Inv decks g

/-- Terminal outcomes require no preconditions for another game decision. -/
def Inv (decks : Fin 2 → cards.Deck) (g : Game) : Prop := g.outcome = none → Live decks g

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (playerDecks decks)) : Live decks g := by
  have domain := ActivatedOpeningClosure.domain decks g h legacy
  exact ⟨domain.state,ActivatedFlow.opening decks g h,ActivatedAllocations.bounds g domain.zero,
    fun _ => domain.zero,fun _ => h⟩

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (playerDecks (OpeningRound.get decks))) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h _ => opening (OpeningRound.get decks) g h legacy

theorem response (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g)
    (required : ActivatedDamageResponse.Required g) :
    ActivatedResponseDomain.Domain (playerDecks decks) g := ⟨h.state,h.zero required⟩

theorem priority (decks : Fin 2 → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain (playerDecks decks) g) (flow : ActivatedFlow.Valid g)
    (hasPriority : InteractionInvariant.HasPriority g) : Live decks g := by
  have phase := InteractionControl.priority_phase flow.compatible.window hasPriority
  refine ⟨domain.state,flow,ActivatedAllocations.bounds g domain.zero,fun _ => domain.zero,?_⟩
  intro opened
  rcases opened with mulligan | bottom
  · exact False.elim (phase.1 mulligan)
  · exact False.elim (phase.2.1 bottom)

@[step] theorem announces (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have before := response decks g h (Or.inr hasPriority)
  apply WP.spec_mono (WP.spec_and
    (ActivatedResponseDomain.announces (playerDecks decks) g before hasPriority live action member notpass)
    (WP.spec_and
      (ActivatedFlow.announces (playerDecks decks) g h.state.live.combat.turn.state.core h.flow hasPriority live action member notpass)
      (ActivatedPriorityActions.accepted_nonpass (playerDecks decks) g h.state.live.combat.turn.state.core hasPriority live action member notpass)))
  intro r result
  have frame := result.2.2.2.2
  refine ⟨result.1.1,fun _ => priority decks r.2 result.1.2 result.2.1.2 ?_⟩
  simpa only [InteractionInvariant.HasPriority,frame.phase,frame.point] using hasPriority

#print axioms opening
#print axioms initialized
#print axioms priority
#print axioms announces
end ActivatedGlobal
