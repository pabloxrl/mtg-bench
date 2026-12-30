import ActivatedConservation
import SpellObjects

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFrames
open SpellObjects

theorem objects (g pruned : Game) (h : ActivatedPost.Post g pruned) :
    Retained g pruned := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  have sub0 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[0].board.val).map key
  have sub1 := (SpellStateBased.survivors_sublist (Array.repeat 240#usize false)
    g.seats.val[1].board.val).map key
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  rw [hframe]
  intro i
  fin_cases i
  all_goals
    simp [ActivatedPost.cleared,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at sub0 sub1 ⊢
  all_goals assumption

theorem allocation_frame (g pruned : Game) (h : ActivatedPost.Post g pruned) :
    SpellAllocation.Retained g pruned ∧ pruned.next_id = g.next_id ∧ pruned.stack = g.stack := by
  obtain ⟨s0,s1,h0,h1,hframe,hcombat⟩ := h
  rw [hframe]
  refine ⟨?_,rfl,rfl⟩
  intro i
  fin_cases i
  all_goals
    simp only [ActivatedPost.cleared,Array.set_val_eq,List.getElem_set]
    simp [SpellAllocation.remaining,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]

theorem resolution_frame (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (nonalloc : SpellNoAllocation.Program program)
    (he : SpellProgram.Executed g after spell program first second failed)
    (hp : ActivatedPost.Post after pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    SpellAllocation.Retained g r ∧ r.next_id = g.next_id ∧ r.stack = g.stack := by
  have one := SpellAllocation.executed g after spell program first second failed he
  have frame := (SpellConservation.executed g after spell program first second failed he).1
  have nextId := SpellNoAllocation.executed g after spell program first second failed nonalloc he
  have stackEq : after.stack = g.stack := by rw [frame]
  have two := allocation_frame after pruned hp
  rw [hr]
  have three := SpellAllocation.finish pruned spell.controller failed
  exact ⟨fun i => (three.1 i).trans ((two.1 i).trans (one i)),
    three.2.1.trans (two.2.1.trans nextId),
    three.2.2.trans (two.2.2.trans stackEq)⟩

theorem resolution_objects (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (nonalloc : SpellNoAllocation.Program program)
    (he : SpellProgram.Executed g after spell program first second failed)
    (hp : ActivatedPost.Post after pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    (keys r).Sublist (keys g) := by
  have one := executed g after spell program first second failed nonalloc he
  have two := objects after pruned hp
  rw [hr]
  have three := finish pruned spell.controller failed
  exact ((three 0).trans ((two 0).trans (one 0))).append
    ((three 1).trans ((two 1).trans (one 1)))

theorem resolution_priority (g after pruned r : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (he : SpellProgram.Executed g after spell program first second failed)
    (hp : ActivatedPost.Post after pruned) (hr : r = SpellProgram.finish pruned spell.controller failed) :
    r.priority = g.priority ∧ r.active = g.active := by
  have frame := (SpellConservation.executed g after spell program first second failed he).1
  obtain ⟨s0,s1,_,_,prunedFrame,_⟩ := hp
  have priority : pruned.priority = g.priority := by
    rw [prunedFrame]
    change after.priority = g.priority
    rw [frame]
  have active : pruned.active = g.active := by
    rw [prunedFrame]
    change after.active = g.active
    rw [frame]
  rw [hr]
  simp only [SpellProgram.finish]
  split <;> exact ⟨priority,active⟩

#print axioms resolution_priority
#print axioms resolution_frame
#print axioms resolution_objects
#print axioms objects
#print axioms allocation_frame
end ActivatedFrames
