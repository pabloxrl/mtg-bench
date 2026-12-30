import SharedLandInstruction
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandProgram
open SharedLandFrames (Valid)

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Sequenced g after spell program first second failed)
    (before : Valid g) (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) : Valid after := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := SharedLandInstruction.instruction g middle spell program.first first second failedHead head before fresh registered
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact one
  | some instruction =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,combined⟩ := tail
    exact SharedLandInstruction.instruction middle after spell instruction first second failedNext next one
      (SharedIdentity.instruction g middle spell program.first first second failedHead head fresh)
      (SharedBoardRegistry.instruction g middle spell program.first first second failedHead head registered origin)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed)
    (before : Valid g) (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) : Valid after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed effect before fresh registered origin
  · rw [effect.1]; exact before

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) (before : Valid g) : Valid pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  intro i p member
  fin_cases i
  · simp [Array.set_val_eq,h0.2.2.2.2,AdvancedDeaths.survivors] at member
    exact before 0 p member.1
  · simp [Array.set_val_eq,h1.2.2.2.2,AdvancedDeaths.survivors] at member
    exact before 1 p member.1

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) (before : Valid g) :
    Valid {g with seats := SpellPost.seated g spell grave} := by
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]
  all_goals first | exact before 0 | exact before 1

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (before : Valid g) : Valid pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact cleanup _ pruned post (seated g spell grave before)

theorem finish (g : Game) (controller : Player) (failed : Bool) (before : Valid g) :
    Valid (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact before

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program)
    (before : Valid g) (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) :
    spells.Game.resolve_program g spell program ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed
    (cleanup after pruned post (executed g after spell program _ _ failed effects before fresh registered origin))

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program)
    (before : Valid g) (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) (origin : spell.card.val < 60) :
    spells.Game.resolve_program g spell program ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact finish pruned spell.controller failed
    (ordinary_cleanup after pruned spell post (executed g after spell program _ _ failed effects before fresh registered origin))

#print axioms ability
#print axioms ordinary
end SharedLandProgram
