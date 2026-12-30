import SharedPostResources

open Aeneas Aeneas.Std mtg_engine
namespace SharedReservation
noncomputable section

/-- The selected program comes either from a captured stack payload or from
an ordinary physical card's typed definition. -/
def Source (spell : StackSpell) (program : spells.Program) : Prop :=
  (∃ id, spell.ability = some (id,program)) ∨
    (spell.ability = none ∧ (Mana.facts spell.card).ability = .Spell program)

theorem costs (spell : StackSpell) (program : spells.Program) (source : Source spell program) :
    TokenCapacity.program program ≤ TokenCapacity.stack spell ∧
      CounterCapacity.program program ≤ CounterCapacity.stack spell := by
  rcases source with ⟨id,payload⟩ | ⟨ordinary,definition⟩
  · simp [TokenCapacity.stack,CounterCapacity.stack,payload]
  · simp [TokenCapacity.stack,CounterCapacity.stack,TokenCapacity.card,CounterCapacity.card,ordinary,definition]

/-- Popping reserves all effect credits before removing the top stack object.
This includes physical spell cards and source-independent ability snapshots. -/
theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (program : spells.Program) (stack : g.stack.val = rest.val ++ [spell])
    (source : Source spell program) (budget : SharedPostResources.Bundle g) :
    InteractionIdentity.Fresh (InteractionStack.popped g rest) ∧
    SharedInstructionCredits.Reserved (InteractionStack.popped g rest)
      (TokenCapacity.program program) (CounterCapacity.program program) := by
  have credit := costs spell program source
  refine ⟨⟨budget.1.below,budget.1.unique⟩,?_⟩
  have allocation := budget.2.1
  have counters := budget.2.2
  simp [SharedInstructionCredits.Reserved,InteractionStack.popped,TokenCapacity.Budget,TokenCapacity.remaining,
    CounterCapacity.Budget,CounterCapacity.used,CounterCapacity.remaining,stack,List.map_append,List.sum_append]
    at allocation counters ⊢
  constructor <;> omega

@[step] theorem ability (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (program : spells.Program) (id : U8) (payload : spell.ability = some (id,program))
    (stack : g.stack.val = rest.val ++ [spell]) (budget : SharedPostResources.Bundle g)
    (domain : SharedAbilityPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedPostResources.Bundle r ⦄ := by
  have reserved := popped g rest spell program stack (Or.inl ⟨id,payload⟩) budget
  rw [ActivatedResolution.dispatch _ spell id program payload]
  exact SharedPostResources.ability _ spell program id payload domain reserved.1 reserved.2

@[step] theorem ordinary (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (program : spells.Program) (payload : spell.ability = none) (card : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (stack : g.stack.val = rest.val ++ [spell]) (budget : SharedPostResources.Bundle g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedPostResources.Bundle r ⦄ := by
  have reserved := popped g rest spell program stack (Or.inr ⟨payload,definition⟩) budget
  rw [SpellProgram.dispatch_expanded _ spell program payload card definition]
  exact SharedPostResources.ordinary _ spell program payload domain reserved.1 reserved.2

#print axioms popped
#print axioms ability
#print axioms ordinary
end
end SharedReservation
