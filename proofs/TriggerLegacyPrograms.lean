import ActivatedFrames

open Aeneas Aeneas.Std mtg_engine
namespace TriggerLegacyPrograms

/-- The legacy program contract preserves pending events. Its postcondition is
restricted to the checked legacy catalog; this does not cover triggered cards. -/
theorem ability_frame (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (executed : SpellProgram.Executed g after spell program first second failed)
    (post : ActivatedPost.Post after pruned)
    (result : r = SpellProgram.finish pruned spell.controller failed) :
    r.triggers = g.triggers := by
  have frame := (SpellConservation.executed g after spell program first second failed executed).1
  obtain ⟨s0,s1,_,_,prunedFrame,_⟩ := post
  have pending : pruned.triggers = g.triggers := by
    rw [prunedFrame]
    change after.triggers = g.triggers
    rw [frame]
  rw [result]
  simp only [SpellProgram.finish]
  split <;> exact pending

@[step] theorem ability_resolves (g : Game) (spell : StackSpell) (source : U8)
    (program : spells.Program) (payload : spell.ability = some (source, program))
    (domain : ActivatedPost.Composition g spell program) :
    Game.resolve_spell g spell ⦃ r => r.triggers = g.triggers ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,executed,post,result⟩
  exact ability_frame g after pruned r spell program _ _ failed executed post result

#print axioms ability_frame
#print axioms ability_resolves

/-- Ordinary spell cleanup moves its physical card to the graveyard while
preserving captured events under the legacy composition contract. -/
theorem ordinary_frame (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (executed : SpellProgram.Executed g after spell program first second failed)
    (post : SpellPost.Post after spell pruned)
    (result : r = SpellProgram.finish pruned spell.controller failed) :
    r.triggers = g.triggers := by
  have frame := (SpellConservation.executed g after spell program first second failed executed).1
  obtain ⟨grave,s0,s1,_,_,_,prunedFrame,_⟩ := post
  have pending : pruned.triggers = g.triggers := by
    rw [prunedFrame]
    change after.triggers = g.triggers
    rw [frame]
  rw [result]
  simp only [SpellProgram.finish]
  split <;> exact pending

@[step] theorem ordinary_resolves (g : Game) (spell : StackSpell) (program : spells.Program)
    (ordinary : spell.ability = none) (domain : SpellPost.Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r => r.triggers = g.triggers ⦄ := by
  apply WP.spec_mono (SpellPost.resolve g spell program ordinary
    domain.targets domain.head domain.next domain.post)
  rintro r ⟨after,failed,pruned,executed,post,result⟩
  exact ordinary_frame g after pruned r spell program _ _ failed executed post result

#print axioms ordinary_frame
#print axioms ordinary_resolves
end TriggerLegacyPrograms
