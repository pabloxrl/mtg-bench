import SharedTemporaryResolution
import SharedTemporaryBounds
import SharedCore
import SharedRecipeResources
import SharedPowerBound

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeCore

/-- The fixed forty-card recipes strengthen the general shared-effect core.
Readiness and control closure are still explicit composition obligations. -/
structure Core (decks : Player → cards.Deck) (g : Game) extends SharedCore.Core decks g : Prop where
  recipe : SharedRecipeResources.Budget g
  temporary : SpellResource.Budget g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedCore.initialized seed decks)
    (WP.spec_and (SharedRecipeResources.initialized seed decks) (SpellResource.initialized seed decks)))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program)
    (id : U8) (payload : spell.ability = some (id,p)) (origin : spell.card.val < 60)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell p)
    (safe : SharedTemporaryProgram.Safe p) (charge : SharedTemporaryProgram.charge p = 0) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have temporary : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SpellResource.Budget r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id p payload]
    exact SharedTemporaryResolution.ability _ spell p id payload safe charge domain
      ⟨before.resources.1.below,before.resources.1.unique⟩
      ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩
  apply WP.spec_mono (WP.spec_and temporary (WP.spec_and
    (SharedCore.ability decks g rest spell p id payload origin stack before.toCore domain)
    (SharedRecipeResources.ability g rest spell p id payload stack domain before.resources.1 before.recipe)))
  exact fun _ h => ⟨h.2.1,h.2.2,h.1⟩

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (card : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell p)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell p) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have temporary : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SpellResource.Budget r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell p payload card definition]
    exact SharedTemporaryResolution.ordinary _ spell p payload card definition domain
      ⟨before.resources.1.below,before.resources.1.unique⟩
      ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩
  apply WP.spec_mono (WP.spec_and temporary (WP.spec_and
    (SharedCore.ordinary decks g rest spell p payload card definition stack before.toCore domain)
    (SharedRecipeResources.ordinary g rest spell p payload card definition stack domain before.resources.1 before.recipe)))
  exact fun _ h => ⟨h.2.1,h.2.2,h.1⟩

#print axioms initialized
#print axioms ability
#print axioms ordinary
end SharedRecipeCore
