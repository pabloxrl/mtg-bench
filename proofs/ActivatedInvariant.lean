import ActivatedResourceLegal
import LegacyPlain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedInvariant
open OpeningTransition

/-- Initialized physical, identity, payload, protocol and arithmetic conditions.
    Closure for ordinary spells, deployment, combat and turn transitions is
    still required before this can replace the full-game domain. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  structural : ActivatedComposition.Domain decks g
  bounds : ActivatedBoardFrames.Bounded g
  potential : ActivatedPotential.Budget g
  resource : SpellResource.Budget g
  plain : LegacyPlain.Plain g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (LegacyPlain.initialized seed decks) (WP.spec_and (ActivatedComposition.initialized seed decks legacy)
    (WP.spec_and (ActivatedBoardFrames.initialized seed decks)
      (WP.spec_and (ActivatedPotential.initialized seed decks) (SpellResource.initialized seed decks)))))
  rintro g ⟨plain,h⟩
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,plain⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ∧ ActivatedResourceFrames.Frame g r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (LegacyPlain.announces decks g id payment targets domain.structural domain.plain
    live priority member (ActivatedPotential.capacity g domain.potential)) (WP.spec_and
    (ActivatedLegalBounds.announces decks g id payment targets domain.structural domain.bounds live priority member
      (ActivatedPotential.capacity g domain.potential))
    (WP.spec_and (ActivatedPotentialLegal.announces decks g id payment targets domain.structural domain.potential live priority member)
      (ActivatedResourceLegal.announces decks g id payment targets domain.structural domain.resource domain.potential live priority member))))
  rintro r ⟨plain,h⟩
  exact ⟨h.1.1,⟨h.1.2.1,h.1.2.2,h.2.1.2,h.2.2.2.1,plain⟩,h.2.2.2.2⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topAbility : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program, spell.ability = some (source,program))
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have counters : SpellCounterBound.Bounded 320 g := fun i p hp => by have h := domain.plain.2 i p hp; omega
  apply WP.spec_mono (WP.spec_and (LegacyPlain.passes decks g domain.structural domain.bounds domain.plain
    live priority member passed nonempty topAbility combat blockers) (WP.spec_and
    (ActivatedLegalBounds.resolves decks g domain.structural domain.bounds domain.plain.1 domain.plain.2 live priority member passed nonempty topAbility combat blockers)
    (WP.spec_and (ActivatedPotentialLegal.resolves decks g domain.structural domain.bounds domain.potential counters live priority member passed nonempty topAbility combat blockers)
      (ActivatedResourceLegal.resolves decks g domain.structural domain.bounds domain.resource counters live priority member passed nonempty topAbility combat blockers))))
  rintro r ⟨plain,h⟩
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.1.2,h.2.2.2,plain.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have preserves := ActivatedLegalComposition.waiting decks g domain.structural live priority member first
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.structural.protocol.owner priority) first
  rw [exact,WP.spec_ok] at preserves ⊢
  exact ⟨preserves.1,preserves.2,domain.bounds,domain.potential,⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,domain.plain⟩

@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r =>
      r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ∧ Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedLegalComposition.rejected decks g action domain.structural live priority illegal)
  intro r h
  exact ⟨h.1,h.2,h.2.symm ▸ domain⟩

#print axioms initialized
#print axioms announces
#print axioms resolves
#print axioms waiting
#print axioms rejected
end ActivatedInvariant
