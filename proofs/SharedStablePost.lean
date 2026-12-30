import SharedLandProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedStablePost

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) : SharedStable.Stable pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  rw [frame]
  exact SharedStable.removed g cleared (Array.repeat 240#usize false) removed

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) : SharedStable.Stable pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post

theorem finish (g : Game) (controller : Player) (failed : Bool) (before : SharedStable.Stable g) :
    SharedStable.Stable (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact before

@[step] theorem ability (g : Game) (spell : StackSpell) (p : spells.Program)
    (id : U8) (payload : spell.ability = some (id,p)) (domain : SharedAbilityPost.Composition g spell p) :
    spells.Game.resolve_program g spell p ⦃ r => SharedStable.Stable r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell p id payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (cleanup after pruned post)

@[step] theorem ordinary (g : Game) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell p) :
    spells.Game.resolve_program g spell p ⦃ r => SharedStable.Stable r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell p payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed (ordinary_cleanup after pruned spell post)

#print axioms ability
#print axioms ordinary
end SharedStablePost
