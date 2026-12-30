import SharedProgramStable
import SharedStablePost

open Aeneas Aeneas.Std mtg_engine
namespace SharedStateCore

/-- Stable decision states combine physical inventory, resource reservations,
source/token provenance and the damage invariants used for resolver readiness. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toObjects : SharedObjectCore.Core decks g where
  stable : SharedStable.Stable g
  lands : SharedStable.LandsZero g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedObjectCore.initialized seed decks) (SharedStable.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (definition : (Mana.facts spell.card).ability = .Spell p)
    (top : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have domain := SharedProgramStable.ordinary_domain decks g rest spell p payload definition top
    before.toObjects before.stable before.lands combat blockers
  have stable : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedStable.Stable r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
    exact SharedStablePost.ordinary _ spell p payload domain
  have lands : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedLandFrames.Valid r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell p payload registered definition]
    exact SharedLandProgram.ordinary _ spell p payload domain
      ((SharedLandInstruction.valid_iff _).mpr before.lands)
      ⟨before.resources.1.below,before.resources.1.unique⟩ before.board registered
  apply WP.spec_mono (WP.spec_and
    (SharedObjectCore.ordinary decks g rest spell p payload definition top before.toObjects domain)
    (WP.spec_and stable lands))
  exact fun r h => ⟨h.1,h.2.1,(SharedLandInstruction.valid_iff r).mp h.2.2⟩

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program) (id : U8)
    (payload : spell.ability = some (id,p)) (top : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have domain := SharedProgramStable.ability_domain decks g rest spell p id payload top
    before.toObjects before.stable before.lands combat blockers
  have stable : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedStable.Stable r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id p payload]
    exact SharedStablePost.ability _ spell p id payload domain
  have lands : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedLandFrames.Valid r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id p payload]
    exact SharedLandProgram.ability _ spell p id payload domain
      ((SharedLandInstruction.valid_iff _).mpr before.lands)
      ⟨before.resources.1.below,before.resources.1.unique⟩ before.board registered
  apply WP.spec_mono (WP.spec_and
    (SharedObjectCore.ability decks g rest spell p id payload top before.toObjects domain)
    (WP.spec_and stable lands))
  exact fun r h => ⟨h.1,h.2.1,(SharedLandInstruction.valid_iff r).mp h.2.2⟩

#print axioms initialized
#print axioms ordinary
#print axioms ability
end SharedStateCore
