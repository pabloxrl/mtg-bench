import ActivatedAbilityInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMixedStack

/-- Every top stack object is dispatched by its captured payload first.
    Ordinary physical cards retain their damage/program/permanent semantics. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInvariant.Domain decks (ActivatedClosedStack.closed r) ⦄ := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,program⟩ := captured
    exact ActivatedAbilityInvariant.resolves decks g domain rest spell source program payload stack combat blockers
  | none =>
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,definition⟩ := damage
      exact ActivatedDamageInvariant.resolves decks g domain rest spell payload stack combat blockers first second definition
    · by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,definition⟩ := program
        exact ActivatedOrdinaryInvariant.resolves decks g domain rest spell payload stack combat blockers p definition
      · exact ActivatedCreature.resolves decks g domain rest spell payload stack
          (fun first second definition => damage ⟨first,second,definition⟩)
          (fun p definition => program ⟨p,definition⟩)

/-- A second legal pass resolves precisely the top object and restores active
    priority while preserving the initialized physical/resource domain. -/
@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities live priority)
  apply WP.spec_mono (InteractionPass.resolves g actions
    (fun r => ActivatedInvariant.Domain decks (ActivatedClosedStack.closed r)) live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed nonempty
    (fun rest spell stack => resolves decks g domain rest spell stack.symm combat blockers))
  rintro r ⟨ok,resolved,valid,state⟩
  rw [state]
  exact ⟨ok,valid⟩

#print axioms resolves
#print axioms passes
end ActivatedMixedStack
