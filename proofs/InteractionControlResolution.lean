import InteractionControlFrames
import InteractionResolutionInvariant
import SpellProgramFrame

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlResolution
open InteractionControlFrames

@[step] theorem resolves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Frame g r ⦄ := by
  by_cases damage : ∃ first second, (Mana.facts spell.card).ability = .Damage first second
  · obtain ⟨first,second,ability⟩ := damage
    apply WP.spec_mono (InteractionResolutionDomain.damage h.toInv rest spell ordinary stack first second ability)
    rintro r ⟨pruned,result,active,remaining,mana,protocol,stable,after,effect,post⟩
    rw [result]
    have frame := InteractionDamageCombat.frame effect post
    unfold InteractionDamageResolution.finish
    split_ifs <;> rw [frame] <;> exact ⟨rfl,rfl,rfl⟩
  · have creature : ∀ first second, (Mana.facts spell.card).ability ≠ .Damage first second := by
      intro first second ability
      exact damage ⟨first,second,ability⟩
    by_cases program : ∃ p, (Mana.facts spell.card).ability = .Spell p
    · obtain ⟨p,ability⟩ := program
      apply WP.spec_mono (SpellProgramFrame.resolves h.toInv rest spell ordinary stack p ability)
      intro r frame
      rw [frame]
      exact ⟨rfl,rfl,rfl⟩
    · have noProgram : ∀ p, (Mana.facts spell.card).ability ≠ .Spell p := by
        intro p ability; exact program ⟨p,ability⟩
      apply WP.spec_mono (DeploymentResolveInvariant.resolves h phase priority live rest spell ordinary stack creature noProgram)
      rintro r ⟨valid,board,next,number,cards,rfl⟩
      exact ⟨rfl,rfl,rfl⟩

@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (ordinary : ∀ spell ∈ g.stack.val, spell.ability = none) :
    Game.apply g g.actor .Pass ⦃ r => InteractionControl.Compatible r.2 ∧
      r.2.phase ≠ .Mulligan ∧ r.2.phase ≠ .Bottom ⦄ := by
  have phase := InteractionControl.priority_phase window priority
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply WP.spec_mono (InteractionPass.resolves g actions (Frame g) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv phase priority) passed nonempty
    (fun rest spell stack => resolves h phase priority live rest spell (ordinary spell (by rw [← stack]; simp)) stack.symm))
  rintro ⟨result,r⟩ ⟨ok,resolved,frame,equal⟩
  change r = _ at equal
  have framed : Frame g r := by rw [equal]; exact frame
  refine ⟨InteractionControlFrames.priority window priority framed,?_,?_⟩
  · rw [framed.1]; exact phase.1
  · rw [framed.1]; exact phase.2.1

end InteractionControlResolution
