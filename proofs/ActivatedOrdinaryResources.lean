import ActivatedSpellConservation
import ActivatedResourceLegal

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOrdinaryResources

/-- The actual ordinary program resolver conserves physical cards and the
    finite buff credit even when other stack entries are captured abilities. -/
@[step] theorem program (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (budget : SpellResource.Budget g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none)
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40)
    (program : spells.Program) (definition : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInventory.Conserved decks r ∧ SpellResource.Budget r ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member ordinary domain.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack ordinary combat blockers
  have composition := SpellDomain.composition _ spell program registered definition boundary
  apply WP.spec_and
    (ActivatedSpellConservation.preserves decks g domain.structural.inventory rest spell ordinary stack program definition domain.plain.1 domain.structural.legacy composition)
  rw [SpellProgram.dispatch _ spell program ordinary registered definition]
  apply WP.spec_mono (SpellPost.resolve _ spell program ordinary composition.targets composition.head composition.next composition.post)
  rintro r ⟨after,failed,pruned,execution,cleaned,state⟩
  exact SpellResourceResolution.complete (InteractionStack.popped g rest) after pruned r spell program _ _ failed
    registered definition execution cleaned state
    ⟨domain.structural.identities.below,domain.structural.identities.unique⟩
    ⟨budget.nonnegative,budget.power,budget.toughness⟩

#print axioms program
end ActivatedOrdinaryResources
