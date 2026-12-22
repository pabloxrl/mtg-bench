import SpellProgramInvariant

open Aeneas Aeneas.Std mtg_engine
namespace SpellProgramFrame

/-- Selected programs preserve the complete control frame even when drawing
    ends the game. This follows from the actual instruction and postprocessing
    effects, and is shared by priority and observation consumers. -/
@[step] theorem raw {decks g} (h : DeploymentInvariant.Inv decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (program : spells.Program) (ability : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ∃ after failed pruned,
        SpellProgram.Executed (InteractionStack.popped g rest) after spell program
          (SpellTargets.slotLegal (InteractionStack.popped g rest) program spell.targets .First)
          (SpellTargets.slotLegal (InteractionStack.popped g rest) program spell.targets .Second) failed ∧
        SpellPost.Post after spell pruned ∧ r = SpellProgram.finish pruned spell.controller failed ⦄ := by
  have inventory := SpellInventoryBridge.conserved h.valid
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have hc := InteractionInventory.stack_supported _ g inventory spell member
  have temp := DeploymentInvariant.temporary_bound h
  have wide : SpellTemporaryBounds.Bounded 320 g := by
    intro i p hp
    have bound := temp i p hp
    simp only [SpellTemporaryBounds.Stats] at bound ⊢
    omega
  have blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 := by
    intro c hc
    exact ((CombatSnapshot.domain h).references c hc).2.1
  have domain := SpellDomain.popped_composition _ g inventory (SpellProgramInvariant.allocation h)
    (SpellProgramInvariant.fresh h) rest spell stack wide (CombatInvariant.combat_bound h) blockers program ability
  have raw := SpellPost.resolve (InteractionStack.popped g rest) spell program ordinary domain.targets domain.head domain.next domain.post
  rw [← SpellProgram.dispatch _ spell program ordinary hc ability] at raw
  exact raw

@[step] theorem resolves {decks g} (h : DeploymentInvariant.Inv decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (program : spells.Program) (ability : (Mana.facts spell.card).ability = .Spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      r = {InteractionStack.popped g rest with seats := r.seats,combat := r.combat,outcome := r.outcome} ⦄ := by
  have inventory := SpellInventoryBridge.conserved h.valid
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have hc := InteractionInventory.stack_supported _ g inventory spell member
  apply WP.spec_mono (raw h rest spell ordinary stack program ability)
  rintro r ⟨after,failed,pruned,effect,post,result⟩
  have facts := SpellProgramFacts.executed _ after spell program _ _ failed hc ability effect
  have postFacts := SpellPostFacts.post after pruned spell post
  have finish : SpellProgram.finish pruned spell.controller failed =
      {pruned with outcome := (SpellProgram.finish pruned spell.controller failed).outcome} := by
    unfold SpellProgram.finish
    dsimp only
    split <;> rfl
  rw [result,finish,postFacts.frame,facts.frame]

#print axioms raw
#print axioms resolves
end SpellProgramFrame
