import ActivatedResolutionClock
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTurnDomain

/-- The initialized turn budget augments physical/resource priority closure.
    Combat/life and complete phase closure still require separate proofs. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  state : ActivatedGameDomain.Domain decks g
  clock : ActivatedDrawClock.Bounded g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedGameDomain.initialized seed decks legacy) (ActivatedDrawClock.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (action : Action)
    (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedGameDomain.announces decks g domain.state priority live action member notpass)
    (ActivatedPriorityActions.accepted_nonpass decks g domain.state.core priority live action member notpass))
  intro r h
  have frame := h.2.2.2
  refine ⟨h.1.1,h.1.2,?_⟩
  apply ActivatedLibraryFrames.clock g r.2 domain.clock live
  exact ⟨frame.turn,frame.point,fun i => by rw [frame.library i]⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.state.core.structural.inventory domain.state.core.structural.identities domain.state.core.structural.legacy domain.state.core.structural.triggers_empty live priority)
  have clock : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
    exact InteractionPass.resolves_actor_stable g actions ActivatedDrawClock.Bounded live actual
      (by simpa only [order] using member) (domain.state.core.structural.protocol.owner priority) passed nonempty
      (fun rest spell stack => ActivatedResolutionClock.clock decks g domain.state domain.clock live rest spell stack.symm) (fun _ _ valid => valid)
  apply WP.spec_mono (WP.spec_and
    (ActivatedGameDomain.passes decks g domain.state live priority member passed nonempty) clock)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedGameDomain.waiting decks g domain.state live priority member first
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.state.core.structural.inventory domain.state.core.structural.identities domain.state.core.structural.legacy domain.state.core.structural.triggers_empty live priority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.state.core.structural.protocol.owner priority) first
  rw [exact,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,domain.clock⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedGameDomain.rejected decks g action domain.state live priority illegal)
  intro r h
  exact ⟨h.1,h.2.1,h.2.1.symm ▸ domain⟩

#print axioms initialized
#print axioms announces
#print axioms passes
#print axioms waiting
#print axioms rejected
end ActivatedTurnDomain
