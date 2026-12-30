import SharedDefinedCore
import TokenOriginProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedObjectCore

/-- The shared core includes the initialized token-origin condition used by
combat keyword interpretation. Semantic/control readiness remains explicit. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toDefined : SharedDefinedCore.Core decks g where
  origins : TokenOriginFrames.Valid g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedDefinedCore.initialized seed decks)
    (TokenOriginFrames.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (id : U8) (payload : spell.ability = some (id,program))
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have object := before.payloads spell (by rw [stack]; simp)
  have source := object.2 id program payload
  have origin := SharedSourcePrograms.no_intrinsic_trample spell.card object.1 program (Or.inr source)
  have preserved : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => TokenOriginFrames.Valid r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id program payload]
    exact TokenOriginProgram.ability _ spell program id payload domain before.origins origin
  apply WP.spec_mono (WP.spec_and
    (SharedDefinedCore.ability decks g rest spell program id payload stack before.toDefined domain) preserved)
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (definition : (Mana.facts spell.card).ability = .Spell program)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have object := before.payloads spell (by rw [stack]; simp)
  have origin := SharedSourcePrograms.no_intrinsic_trample spell.card object.1 program (Or.inl definition)
  have preserved : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => TokenOriginFrames.Valid r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell program payload object.1 definition]
    exact TokenOriginProgram.ordinary _ spell program payload domain before.origins origin
  apply WP.spec_mono (WP.spec_and
    (SharedDefinedCore.ordinary decks g rest spell program payload definition stack before.toDefined domain) preserved)
  exact fun _ h => ⟨h.1,h.2⟩

#print axioms initialized
#print axioms ability
#print axioms ordinary
end SharedObjectCore
