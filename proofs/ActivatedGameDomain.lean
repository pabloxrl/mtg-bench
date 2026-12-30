import ActivatedResolutionGeometry
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGameDomain

/-- Priority-transition domain. Combat declaration, opening and turn closure
    remain separate obligations before this becomes a full-game invariant. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  core : ActivatedInvariant.Domain decks g
  geometry : ActivatedGeometry.Bounded g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (OpeningTransition.actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (ActivatedInvariant.initialized seed decks legacy) (ActivatedGeometry.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  have resolve : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Domain decks (ActivatedClosedStack.closed r) ⦄ := by
    intro rest spell stack
    apply WP.spec_mono (WP.spec_and
      (ActivatedMixedStack.resolves decks g domain.core rest spell stack.symm domain.geometry.combat domain.geometry.blockers)
      (ActivatedResolutionGeometry.resolves decks g domain.core domain.geometry rest spell stack.symm))
    exact fun _ h => ⟨h.1,⟨h.2.combat,h.2.blockers⟩⟩
  apply WP.spec_mono (InteractionPass.resolves g actions
    (fun r => Domain decks (ActivatedClosedStack.closed r)) live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed nonempty resolve (fun _ valid => valid.core.structural.triggers_empty))
  rintro r ⟨ok,resolved,valid,state⟩
  rw [state]
  exact ⟨ok,valid⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedInvariant.waiting decks g domain.core live priority member first
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.core.structural.protocol.owner priority) first
  rw [exact,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,⟨domain.geometry.combat,domain.geometry.blockers⟩⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedInvariant.rejected decks g action domain.core live priority illegal)
  intro r h
  exact ⟨h.1,h.2.1,h.2.1.symm ▸ domain⟩

/-- Every legal non-pass priority choice preserves recorded combat capacity,
    including tap costs paid by a creature already declared as a blocker. -/
@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (action : Action)
    (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedPriorityActions.accepted_nonpass decks g domain.core priority live action member notpass)
  rintro r ⟨ok,core,frame⟩
  refine ⟨ok,core,?_,?_⟩
  · change r.2.combat.length ≤ 40
    rw [frame.combat]
    exact domain.geometry.combat
  · intro c hc
    rw [frame.combat] at hc
    exact domain.geometry.blockers c hc

#print axioms announces

#print axioms initialized
#print axioms passes
#print axioms waiting
#print axioms rejected
end ActivatedGameDomain
