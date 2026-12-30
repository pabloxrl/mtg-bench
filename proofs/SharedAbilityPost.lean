import SharedResolution
import SharedCleanup

open Aeneas Aeneas.Std mtg_engine
namespace SharedAbilityPost

/-- Semantic preservation obligations for a captured program. Reachable-state
invariants must initialize and preserve these domains. -/
structure Composition (g : Game) (spell : StackSpell) (program : spells.Program) : Prop where
  targets : SharedTargets.Ready g
  head : SharedInstruction.Ready g spell program.first
  next : ∀ middle failedHead,
    SharedInstruction.Effect g spell program.first
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
    ∀ instruction, program.second = some instruction → SharedInstruction.Ready middle spell instruction
  post : ∀ after failed,
    SharedProgram.Executed g after spell program
      (SpellTargets.slotLegal g program spell.targets .First)
      (SpellTargets.slotLegal g program spell.targets .Second) failed → SharedCleanup.Ready after

/-- Complete actual ability-program resolution includes ordered shared effects,
captured death events, token disappearance, combat pruning and terminal checks.
No successful-helper-output premise is injected into this composition. -/
@[step] theorem resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r =>
      ∃ after failed pruned,
        SharedProgram.Executed g after spell program
          (SpellTargets.slotLegal g program spell.targets .First)
          (SpellTargets.slotLegal g program spell.targets .Second) failed ∧
        SharedCleanup.Post after pruned ∧ r = SpellProgram.finish pruned spell.controller failed ⦄ := by
  obtain ⟨result,he,hex⟩ := InteractionEffects.exact_result _ _ (SharedProgram.effects_refines g spell program
    (SpellTargets.slotLegal g program spell.targets .First)
    (SpellTargets.slotLegal g program spell.targets .Second) domain.head domain.next)
  obtain ⟨after,failed⟩ := result
  obtain ⟨cleared,pruned,removal,pruning,post⟩ := SharedCleanup.cleanup after (domain.post after failed hex)
  step with SharedResolution.ability g after spell program source payload domain.targets failed he
    cleared pruned ⟨removal,pruning⟩ as ⟨r,result⟩
  exact ⟨after,failed,pruned,hex,post,result⟩

#print axioms resolves
end SharedAbilityPost
