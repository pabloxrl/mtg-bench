import SharedCombatObjectInstruction
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatObjectProgram

def Frame (g r : Game) : Prop := SharedCombatMembership.Retained g r ∧ g.next_id.val ≤ r.next_id.val

theorem trans (g middle r : Game) (one : Frame g middle) (two : Frame middle r) : Frame g r :=
  ⟨SharedCombatContinuity.trans g middle r one.1 two.1 one.2,one.2.trans two.2⟩

theorem unchanged (g : Game) : Frame g g := ⟨SharedCombatContinuity.unchanged g,le_refl _⟩

theorem boards (g r : Game) (same : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board)
    (next : g.next_id.val ≤ r.next_id.val) : Frame g r := by
  refine ⟨SharedCombatContinuity.sublists g r ?_,next⟩
  intro i
  rw [same i]

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Sequenced g after spell program first second failed) : Frame g after := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := SharedCombatObjectInstruction.instruction g middle spell program.first first second failedHead head
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact one
  | some instruction =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,combined⟩ := tail
    exact trans g middle after one
      (SharedCombatObjectInstruction.instruction middle after spell instruction first second failedNext next)

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed) : Frame g after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed effect
  · rw [effect.1]; exact unchanged g

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) : Frame g pruned := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  refine ⟨SharedCombatContinuity.sublists g _ ?_,le_refl _⟩
  intro i
  fin_cases i
  · simpa [Array.set_val_eq,h0.2.2.2.2,AdvancedDeaths.survivors] using
      (List.filter_sublist (p := fun p => !AdvancedDeaths.dead (Array.repeat 240#usize false) p) (l := g.seats[0].board.val)).map SharedCombatContinuity.key
  · simpa [Array.set_val_eq,h1.2.2.2.2,AdvancedDeaths.survivors] using
      (List.filter_sublist (p := fun p => !AdvancedDeaths.dead (Array.repeat 240#usize false) p) (l := g.seats[1].board.val)).map SharedCombatContinuity.key

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) :
    Frame g {g with seats := SpellPost.seated g spell grave} := by
  apply boards g {g with seats := SpellPost.seated g spell grave} _ (le_refl _)
  intro i
  fin_cases i <;> cases controller : spell.controller <;>
    simp [SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

theorem ordinary_cleanup (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) : Frame g pruned := by
  obtain ⟨grave,added,post⟩ := effect
  exact trans g _ pruned (seated g spell grave) (cleanup _ pruned post)

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Frame g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact boards g _ (fun _ => rfl) (le_refl _)

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r => Frame g r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact trans g pruned _ (trans g after pruned
    (executed g after spell program _ _ failed effects) (cleanup after pruned post))
    (finish pruned spell.controller failed)

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r => Frame g r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  rw [state]
  exact trans g pruned _ (trans g after pruned
    (executed g after spell program _ _ failed effects) (ordinary_cleanup after pruned spell post))
    (finish pruned spell.controller failed)

#print axioms ability
#print axioms ordinary
end SharedCombatObjectProgram
