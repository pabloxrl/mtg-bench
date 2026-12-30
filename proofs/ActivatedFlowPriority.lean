import ActivatedResolutionEmpty

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowPriority
open ActivatedFlow

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (geometry : ActivatedGeometry.Bounded g)
    (valid : Valid g) (priority : InteractionInvariant.HasPriority g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Valid (ActivatedClosedStack.closed r) ⦄ := by
  have life := ActivatedResolutionLife.resolves decks g domain geometry rest spell stack
  have emptyFrame : Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      g.combat.val = [] → r.combat.val = [] ⦄ := by
    by_cases empty : g.combat.val = []
    · apply WP.spec_mono (ActivatedResolutionEmpty.resolves decks g domain geometry empty rest spell stack)
      exact fun _ h _ => h
    · apply WP.spec_mono life
      exact fun _ _ h => False.elim (empty h)
  apply WP.spec_mono (WP.spec_and life emptyFrame)
  intro r h
  have fields := h.1.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  exact priority_frame g (ActivatedClosedStack.closed r) valid priority fields.2.2.1 fields.2.1 fields.1
    h.2 fields.2.2.2.1 fields.2.2.2.2

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (geometry : ActivatedGeometry.Bounded g)
    (valid : Valid g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.resolves g actions
    (fun r => Valid (ActivatedClosedStack.closed r) ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed nonempty
    (fun rest spell stack => by
      apply WP.spec_mono (WP.spec_and
        (resolves decks g domain geometry valid priority rest spell stack.symm)
        (ActivatedMixedTriggers.resolves decks g domain rest spell stack.symm
          geometry.combat geometry.blockers))
      intro r result
      exact ⟨result.1,by rw [result.2]; exact domain.structural.triggers_empty⟩)
    (fun _ result => result.2))
  rintro r ⟨ok,resolved,valid,state⟩
  rw [state]
  exact ⟨ok,valid.1⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  rw [InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.structural.protocol.owner priority) first,WP.spec_ok]
  exact ⟨rfl,priority_frame g _ valid priority rfl rfl rfl (fun empty => empty) rfl rfl⟩

#print axioms resolves
#print axioms passes
#print axioms waiting
end ActivatedFlowPriority
