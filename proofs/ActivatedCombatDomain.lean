import ActivatedResolutionMembership

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatDomain

/-- The persistent combat contract permits tapping declared creatures while
    retaining live identities, blocking history and allocation-vector shape. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  turn : ActivatedTurnDomain.Domain decks g
  combat : ActivatedCombatMembership.Valid g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedTurnDomain.initialized seed decks legacy) (ActivatedCombatMembership.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (action : Action)
    (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnDomain.announces decks g domain.turn priority live action member notpass)
    (ActivatedCombatMembership.announces decks g domain.turn domain.combat priority live action member notpass))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.turn.state.core.structural.inventory domain.turn.state.core.structural.identities domain.turn.state.core.structural.legacy domain.turn.state.core.structural.triggers_empty live priority)
  have membership : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedCombatMembership.Valid r.2 ⦄ := by
    exact InteractionPass.resolves_actor_stable g actions ActivatedCombatMembership.Valid live actual
      (by simpa only [order] using member) (domain.turn.state.core.structural.protocol.owner priority) passed nonempty
      (fun rest spell stack => ActivatedResolutionMembership.resolves decks g domain.turn.state.core domain.turn.state.geometry domain.combat rest spell stack.symm)
      (fun resolved _ valid => ActivatedCombatPost.same resolved _ valid rfl rfl rfl)
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnDomain.passes decks g domain.turn live priority member passed nonempty) membership)
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedTurnDomain.waiting decks g domain.turn live priority member first
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.turn.state.core.structural.inventory domain.turn.state.core.structural.identities domain.turn.state.core.structural.legacy domain.turn.state.core.structural.triggers_empty live priority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.turn.state.core.structural.protocol.owner priority) first
  rw [exact,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,ActivatedCombatPost.same g _ domain.combat rfl rfl rfl⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedTurnDomain.rejected decks g action domain.turn live priority illegal)
  intro r h
  exact ⟨h.1,h.2.1,h.2.1.symm ▸ domain⟩

#print axioms initialized
#print axioms announces
#print axioms passes
#print axioms waiting
#print axioms rejected
end ActivatedCombatDomain
