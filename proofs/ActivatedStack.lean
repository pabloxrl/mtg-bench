import ActivatedConservation

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedStack

/-- Actual second-pass dispatch and resolution preserve physical inventory for
    a captured ability whose semantic composition domains are established. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game) (actions : alloc.vec.Vec Action)
    (inventory : ActivatedInventory.Conserved decks g)
    (physical : SpellPhysical.Physical g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (holder : g.priority.holder = g.actor)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (ready : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program,
      spell.ability = some (source,program) ∧ SpellNoAllocation.Program program ∧ ActivatedPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedInventory.Conserved decks r ⦄ := by
    intro rest spell stack
    obtain ⟨source,program,payload,nonalloc,domain⟩ := ready rest spell stack
    rw [ActivatedResolution.dispatch _ spell source program payload]
    exact ActivatedConservation.resolve_preserves decks (InteractionStack.popped g rest)
      (ActivatedConservation.popped decks g rest spell source program payload stack.symm inventory)
      spell program source payload physical nonalloc domain.targets domain.head domain.next domain.post
  exact InteractionPass.resolves_actor_stable g actions (ActivatedInventory.Conserved decks)
    live menu member holder passed nonempty resolver (fun _ _ valid => valid)

#print axioms preserves
end ActivatedStack
