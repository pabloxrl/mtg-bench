import SharedRecipeCore
import SharedPendingProgram
import SharedPayloadProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedDefinedCore

/-- Source provenance accompanies resource and physical-inventory invariants.
Control/menu/readiness closure remains a separate obligation. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toRecipe : SharedRecipeCore.Core decks g where
  pending : SharedTriggerRegistry.Pending g
  payloads : SharedPayload.Supported g.stack.val

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedRecipeCore.initialized seed decks)
    (WP.spec_and (SharedTriggerRegistry.initialized seed decks) (SharedPayload.initialized seed decks)))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (id : U8) (payload : spell.ability = some (id,program))
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have object := before.payloads spell (by rw [stack]; simp)
  have source := object.2 id program payload
  have safe := SharedSourcePrograms.ability_safe spell.card object.1 program source
  have pending : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedTriggerRegistry.Pending r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id program payload]
    exact SharedPendingProgram.ability _ spell program id payload domain before.pending before.board object.1
  have supported : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedPayload.Supported r.stack.val ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id program payload]
    exact SharedPayloadProgram.ability _ spell program id payload domain
      (SharedPayload.popped g.stack.val rest.val spell before.payloads stack)
  apply WP.spec_mono (WP.spec_and
    (SharedRecipeCore.ability decks g rest spell program id payload object.1 stack before.toRecipe domain safe.1 safe.2)
    (WP.spec_and pending supported))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (definition : (Mana.facts spell.card).ability = .Spell program)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have object := before.payloads spell (by rw [stack]; simp)
  have pending : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedTriggerRegistry.Pending r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell program payload object.1 definition]
    exact SharedPendingProgram.ordinary _ spell program payload domain before.pending before.board object.1
  have supported : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedPayload.Supported r.stack.val ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell program payload object.1 definition]
    exact SharedPayloadProgram.ordinary _ spell program payload domain
      (SharedPayload.popped g.stack.val rest.val spell before.payloads stack)
  apply WP.spec_mono (WP.spec_and
    (SharedRecipeCore.ordinary decks g rest spell program payload object.1 definition stack before.toRecipe domain)
    (WP.spec_and pending supported))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

#print axioms initialized
#print axioms ability
#print axioms ordinary
end SharedDefinedCore
