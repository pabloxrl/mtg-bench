import SharedInventoryResolution
import SharedReservation
import SharedEventProgram
import SharedRegisteredProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedCore

/-- Initialized physical inventory, global object identity and three lifetime
resource budgets. Control, program readiness and menu closure are additional
whole-game obligations; this structure does not claim them implicitly. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop where
  inventory : SharedInventory.Conserved decks g
  resources : SharedPostResources.Bundle g
  events : EventCapacity.Budget g
  board : SharedBoardRegistry.Registered g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedBoardRegistry.initialized seed decks)
    (WP.spec_and (EventCapacity.initialized seed decks)
    (WP.spec_and (SharedInventory.initialized seed decks)
    (WP.spec_and (InteractionIdentity.initialized seed decks)
      (WP.spec_and (TokenCapacity.initialized seed decks) (CounterCapacity.initialized seed decks))))))
  rintro g ⟨board,h⟩
  exact ⟨h.2.1,h.2.2,h.1,board⟩

theorem popped_ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (id : U8) (program : spells.Program)
    (payload : spell.ability = some (id,program)) (stack : g.stack.val = rest.val ++ [spell])
    (before : SharedInventory.Conserved decks g) :
    SharedInventory.Conserved decks (InteractionStack.popped g rest) := by
  intro player
  have cards := ActivatedInventory.append_ability rest.val spell id program payload player
  have equal : SharedInventory.inventory (InteractionStack.popped g rest) player = SharedInventory.inventory g player := by
    simp only [SharedInventory.inventory,InteractionStack.popped,stack,cards]
  rw [equal]
  exact before player

/-- Popping consumes the event credit held by a captured trigger. Other
stack objects cannot increase outstanding event credit either. -/
theorem popped_events (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) (budget : EventCapacity.Budget g) :
    EventCapacity.Budget (InteractionStack.popped g rest) := by
  simp [EventCapacity.Budget,EventCapacity.remaining,InteractionStack.popped,stack,
    List.map_append,List.sum_append] at budget ⊢
  omega

@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (id : U8) (payload : spell.ability = some (id,program)) (origin : spell.card.val < 60)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have events : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => EventCapacity.Budget r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id program payload]
    exact SharedEventProgram.ability _ spell program id payload domain (popped_events g rest spell stack before.events)
  have registry : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedBoardRegistry.Registered r ⦄ := by
    rw [ActivatedResolution.dispatch _ spell id program payload]
    exact SharedRegisteredProgram.ability _ spell program id payload domain before.board origin
  apply WP.spec_mono (WP.spec_and registry (WP.spec_and events (WP.spec_and
    (SharedInventoryResolution.ability decks _ spell program id payload domain
      (popped_ability decks g rest spell id program payload stack before.inventory))
    (SharedReservation.ability g rest spell program id payload stack before.resources domain))))
  exact fun _ h => ⟨h.2.2.1,h.2.2.2,h.2.1,h.1⟩

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (card : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  have events : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => EventCapacity.Budget r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell program payload card definition]
    exact SharedEventProgram.ordinary _ spell program payload domain (popped_events g rest spell stack before.events)
  have registry : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedBoardRegistry.Registered r ⦄ := by
    rw [SpellProgram.dispatch_expanded _ spell program payload card definition]
    exact SharedRegisteredProgram.ordinary _ spell program payload domain before.board card
  apply WP.spec_mono (WP.spec_and registry (WP.spec_and events (WP.spec_and
    (SharedInventoryResolution.ordinary decks g rest spell program payload card definition stack before.inventory domain)
    (SharedReservation.ordinary g rest spell program payload card definition stack before.resources domain))))
  exact fun _ h => ⟨h.2.2.1,h.2.2.2,h.2.1,h.1⟩

#print axioms initialized
#print axioms ability
#print axioms ordinary
end SharedCore
