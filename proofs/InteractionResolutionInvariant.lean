import InteractionDamageInvariant
import SpellProgramInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResolutionInvariant

/-- Every supported top stack object resolves through the actual LIFO pass,
    preserving the full turn invariant and restoring active-player priority. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  have resolve : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
        TurnPreserve.Inv decks {r with actor := r.active} ⦄ := by
    intro rest spell stack
    have physical := ordinary spell (by rw [← stack]; simp)
    by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
    · obtain ⟨first,second,ability⟩ := damage
      exact InteractionDamageInvariant.resolves h phase priority live rest spell physical stack.symm first second ability
    · have creature : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second := by
        intro first second ability
        exact damage ⟨first,second,ability⟩
      by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
      · obtain ⟨p,ability⟩ := program
        exact SpellProgramInvariant.resolves h phase priority live rest spell physical stack.symm p ability
      · have noProgram : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p := by
          intro p ability; exact program ⟨p,ability⟩
        apply WP.spec_mono (DeploymentResolveInvariant.resolves h phase priority live rest spell physical stack.symm creature noProgram)
        exact fun _ hr => hr.1
  apply WP.spec_mono (InteractionPass.resolves g actions
    (fun r => TurnPreserve.Inv decks {r with actor := r.active}) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv phase priority) passed nonempty resolve (fun _ valid => valid.triggers_empty))
  rintro ⟨result,r⟩ ⟨ok,resolved,valid,frame⟩
  exact ⟨ok,frame ▸ valid⟩

end InteractionResolutionInvariant
