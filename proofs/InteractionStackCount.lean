import ActivatedInventory

open Aeneas Aeneas.Std mtg_engine
namespace InteractionStackCount
open OpeningTransition ActivatedInventory

def count (xs : List StackSpell) (p : Player) : Nat := (stackCards xs p).length

theorem bound (xs : List StackSpell) (p : Player) : count xs p ≤ xs.length := by
  simp only [count,stackCards,List.length_map]
  exact List.length_filter_le _ _

theorem next (xs : List StackSpell) (i : Nat) (hi : i < xs.length) (p : Player) :
    count (xs.take (i+1)) p = count (xs.take i) p + if xs[i].ability = none ∧ xs[i].controller = p then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [count,stackCards,List.filter_append,List.length_map,List.length_append,List.filter_cons,List.filter_nil]
  split <;> simp_all

@[step] theorem counted (g : Game) (size : g.stack.length ≤ 80) :
    Game.check_invariants_loop g (Array.repeat 2#usize 0#usize) 0#usize ⦃ r =>
      r.1 = g.seats ∧ r.2.1 = g.turn ∧ r.2.2.1 = g.next_id ∧
      ∀ p : Player, (TwoDeck.atPlayer r.2.2.2 (TwoDeck.player p)).val = count g.stack.val p ⦄ := by
  unfold Game.check_invariants_loop
  apply loop.spec_decr_nat (fun x => g.stack.length - x.2.val)
    (fun x => x.2.val ≤ g.stack.length ∧ ∀ p : Player,
      (TwoDeck.atPlayer x.1 (TwoDeck.player p)).val = count (g.stack.val.take x.2.val) p)
  · rintro ⟨counts,i⟩ ⟨index,values⟩
    dsimp only at index values
    unfold Game.check_invariants_loop.body
    by_cases inside : i < alloc.vec.Vec.len g.stack
    · have hi : i.val < g.stack.val.length := by scalar_tac
      simp only [inside,↓reduceIte]
      step as ⟨spell,selected⟩
      cases payload : spell.ability with
      | none =>
        simp only [payload,core.option.Option.is_none,Option.isNone_none,↓reduceIte]
        have index_bound := actor_index_bound spell.controller
        rw [player_index_exact]
        simp only [bind_ok]
        step as ⟨old,lookup⟩
        have old_value : old.val = count (g.stack.val.take i.val) spell.controller := by
          cases player : spell.controller <;>
            simpa [TwoDeck.atPlayer,TwoDeck.player,actorIndex,player,lookup] using values spell.controller
        have old_bound : old.val ≤ 80 := by
          rw [old_value]
          exact le_trans (bound _ _) (by simp; omega)
        step as ⟨increment,added⟩
        step as ⟨updated,update⟩
        step as ⟨j,advanced⟩
        refine ⟨?_,?_,?_⟩
        · scalar_tac
        · intro p
          rw [advanced,next g.stack.val i.val hi p,← selected]
          simp only [payload,true_and]
          cases controller : spell.controller <;> cases p <;>
            simp [TwoDeck.atPlayer,TwoDeck.player,actorIndex,Array.set_val_eq,update,controller]
          all_goals
            have one := values .One
            have two := values .Two
            simp [TwoDeck.atPlayer,TwoDeck.player] at one two
            simp [actorIndex,controller] at lookup
            scalar_tac
        · scalar_tac
      | some captured =>
        simp only [payload,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok]
        step as ⟨j,advanced⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        intro p
        rw [advanced,next g.stack.val i.val hi p,← selected]
        simpa [payload] using values p
    · simp only [inside,↓reduceIte,WP.spec_ok]
      have end_index : i.val = g.stack.length := by scalar_tac
      simpa [end_index,alloc.vec.Vec.length] using values
  · constructor
    · simp
    · intro p; cases p <;> simp [TwoDeck.atPlayer,TwoDeck.player,Array.repeat,count,stackCards]

#print axioms counted
end InteractionStackCount
