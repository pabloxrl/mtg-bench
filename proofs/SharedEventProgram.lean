import SharedEventInstruction
import SharedProgram
import SharedOrdinaryPost
import EventCreditRemoval

open Aeneas Aeneas.Std mtg_engine
namespace SharedEventProgram
noncomputable section

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Sequenced g after spell program first second failed) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := SharedEventInstruction.instruction g middle spell program.first first second failedHead head
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact one
  | some instruction =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,combined⟩ := tail
    exact (SharedEventInstruction.instruction middle after spell instruction first second failedNext next).trans one

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed effect
  · rw [effect.1]

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) :
    EventCapacity.remaining pruned = EventCapacity.remaining g := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  rw [frame]
  exact EventCreditRemoval.credits g cleared (Array.repeat 240#usize false) removed

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) :
    EventCapacity.remaining {g with seats := SpellPost.seated g spell grave} = EventCapacity.remaining g := by
  cases controller : spell.controller <;>
    simp [EventCapacity.remaining,EventCapacity.seat,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) : EventCapacity.remaining pruned = EventCapacity.remaining g := by
  obtain ⟨grave,added,post⟩ := effect
  exact (cleanup _ pruned post).trans (seated g spell grave)

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    EventCapacity.remaining (SpellProgram.finish g controller failed) = EventCapacity.remaining g := by
  simp only [SpellProgram.finish]
  split_ifs <;> rfl

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program) (budget : EventCapacity.Budget g) :
    spells.Game.resolve_program g spell program ⦃ r => EventCapacity.Budget r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  unfold EventCapacity.Budget
  rw [state,finish,cleanup after pruned post,executed g after spell program _ _ failed effects]
  exact budget

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program)
    (budget : EventCapacity.Budget g) :
    spells.Game.resolve_program g spell program ⦃ r => EventCapacity.Budget r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  unfold EventCapacity.Budget
  rw [state,finish,ordinary_cleanup after pruned spell post,executed g after spell program _ _ failed effects]
  exact budget

#print axioms executed
#print axioms ability
#print axioms ordinary
end
end SharedEventProgram
