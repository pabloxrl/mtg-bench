import ActivatedDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTemporary
open SpellTemporaryBounds

theorem post (limit : Int) (g pruned : Game) 
    (h : ActivatedPost.Post g pruned) (bound : Bounded limit g) : Bounded limit pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have b0 := bound 0
  have b1 := bound 1
  simp at b0 b1
  have kept0 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[0].board.val
  have kept1 := SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[1].board.val
  rw [← h0.2.2.2.2] at kept0
  rw [← h1.2.2.2.2] at kept1
  rw [hframe]
  intro i
  fin_cases i
  all_goals
    simp [ActivatedPost.cleared,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at kept0 kept1 ⊢
  all_goals intro p hp
  all_goals first | exact b0 p (kept0.subset hp) | exact b1 p (kept1.subset hp)

@[step] theorem resolves (limit : Int) (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (selected : ActivatedRegistry.SelectedProgram program)
    (domain : ActivatedPost.Composition g spell program) (bound : Bounded limit g) :
    Game.resolve_spell g spell ⦃ r => Bounded limit r ⦄ := by
  rw [ActivatedResolution.dispatch g spell source program payload]
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload
    domain.targets domain.head domain.next domain.post)
  intro r h
  obtain ⟨after,failed,pruned,executed,cleaned,state⟩ := h
  have afterBound := ActivatedDomain.selected_temporary limit g after spell program _ _ failed selected executed bound
  have prunedBound := post limit after pruned cleaned afterBound
  rw [state]
  exact SpellTemporaryBounds.finish limit pruned spell.controller failed prunedBound

#print axioms post
#print axioms resolves
end ActivatedTemporary
