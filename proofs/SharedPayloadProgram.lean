import SharedPayload
import SharedConservation
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedPayloadProgram
open SharedPayload

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed)
    (before : Supported g.stack.val) : Supported after.stack.val := by
  have frame := (SharedConservation.executed g after spell program first second failed effect).1
  rw [frame]
  exact before

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned)
    (before : Supported g.stack.val) : Supported pruned.stack.val := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  exact before

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned)
    (before : Supported g.stack.val) : Supported pruned.stack.val := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post before

theorem finish (g : Game) (controller : Player) (failed : Bool) (before : Supported g.stack.val) :
    Supported (SpellProgram.finish g controller failed).stack.val := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact before

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program) (before : Supported g.stack.val) :
    spells.Game.resolve_program g spell program ⦃ r => Supported r.stack.val ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (cleanup after pruned post
    (executed g after spell program _ _ failed effects before))

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program)
    (before : Supported g.stack.val) :
    spells.Game.resolve_program g spell program ⦃ r => Supported r.stack.val ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (ordinary_cleanup after pruned spell post
    (executed g after spell program _ _ failed effects before))

#print axioms ability
#print axioms ordinary
end SharedPayloadProgram
