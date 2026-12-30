import SpellModify

open Aeneas Aeneas.Std mtg_engine
namespace SharedModify
open SpellModify
open SpellDestroy (seatAt)

private theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  cases m using Result.cases <;> simp_all

@[step] theorem matching_step (g : Game) (change : spells.Modification) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 240)
    (hit : ((seatAt g seat hi).board.val[n.val]'hn).id = id)
    (hp : -32768 ≤ ((seatAt g seat hi).board.val[n.val]'hn).temporary.power.val + change.power.val ∧
      ((seatAt g seat hi).board.val[n.val]'hn).temporary.power.val + change.power.val ≤ 32767)
    (ht : -32768 ≤ ((seatAt g seat hi).board.val[n.val]'hn).temporary.toughness.val + change.toughness.val ∧
      ((seatAt g seat hi).board.val[n.val]'hn).temporary.toughness.val + change.toughness.val ≤ 32767) :
    spells.Game.execute_instruction_loop3_loop0.body change id seat g n ⦃ r =>
      ∃ (temporary : spells.Temporary) (next : Usize),
        Applied ((seatAt g seat hi).board.val[n.val]'hn).temporary temporary change ∧
        next.val = n.val + 1 ∧
        r = .cont ({g with seats := g.seats.set seat {seatAt g seat hi with board := (seatAt g seat hi).board.set n {((seatAt g seat hi).board.val[n.val]'hn) with temporary}}}, next) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt, ↓reduceIte]
  step as ⟨p,hpindex⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hpindex
  simp only [seatAt] at hep hit hp ht
  simp only [hep,hit,↓reduceIte]
  step as ⟨p1,hp1⟩
  have he1 : p1 = p := by simpa only [hpindex] using hp1
  subst p1
  have checked := SpellCharacteristics.modification_refines p.temporary change
    (by simpa only [hep] using hp) (by simpa only [hep] using ht)
  rw [hep] at checked
  step with checked as ⟨temporary,hpower,htough,hgrant⟩
  step as ⟨s,back,hs,hback⟩
  step as ⟨p2,back2,hp2,hback2⟩
  step as ⟨next,hnext⟩
  refine ⟨temporary,next,?_,hnext,?_⟩
  · simpa only [Applied,seatAt,hep] using And.intro hpower (And.intro htough hgrant)
  · simp only [hback,hback2,hs,hp2,seatAt]

@[step] theorem other_step (g : Game) (change : spells.Modification) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hb : (seatAt g seat hi).board.length ≤ 240)
    (miss : ((seatAt g seat hi).board.val[n.val]'hn).id ≠ id) :
    spells.Game.execute_instruction_loop3_loop0.body change id seat g n ⦃ r =>
      ∃ next : Usize, next.val = n.val + 1 ∧ r = .cont (g,next) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have hlt : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at hlt
  simp only [hlt,↓reduceIte]
  step as ⟨p,hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  simp only [seatAt] at hep miss
  simp only [hep,miss,↓reduceIte]
  step as ⟨next,hnext⟩
  exact ⟨next,hnext,rfl⟩
@[step] theorem scan (g : Game) (change : spells.Modification) (id : U8)
    (seat : Usize) (hi : seat.val < 2) (hb : (seatAt g seat hi).board.length ≤ 240)
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3_loop0 g change id seat 0#usize ⦃ r =>
      ∃ board : alloc.vec.Vec Permanent,
        board.val.map TwoDeck.permanent = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed change p else TwoDeck.permanent p) ∧
        r = packed (withBoard g seat hi board) ⦄ := by
  unfold spells.Game.execute_instruction_loop3_loop0
  apply loop.spec_decr_nat
    (fun x => (seatAt g seat hi).board.length - x.2.val)
    (fun x => x.2.val ≤ (seatAt g seat hi).board.length ∧ ∃ board : alloc.vec.Vec Permanent,
      x.1 = withBoard g seat hi board ∧ board.val.map TwoDeck.permanent =
        changePrefix change id (seatAt g seat hi).board.val x.2.val)
  · rintro ⟨current,n⟩ ⟨hn,board,hcurrent,hprefix⟩
    dsimp only at hn hcurrent hprefix ⊢
    subst current
    have hlen : board.length = (seatAt g seat hi).board.length := by
      have he := congrArg List.length hprefix
      simpa using he
    by_cases hlt : n.val < (seatAt g seat hi).board.length
    · obtain ⟨hidx,hobject⟩ := prefix_next change id _ board n.val hprefix hlt
      by_cases hit : ((seatAt g seat hi).board.val[n.val]'hlt).id = id
      · have safe := hs _ (List.getElem_mem hlt) hit
        apply WP.spec_mono (matching_step (withBoard g seat hi board) change id seat n hi
          (by simpa using hidx) (by simp only [seat_board]; omega)
          (by simpa only [seat_board,hobject] using hit)
          (by simpa only [seat_board,hobject] using safe.1)
          (by simpa only [seat_board,hobject] using safe.2))
        rintro result ⟨temporary,next,happlied,hnext,rfl⟩
        simp only
        let updated := board.set n {board.val[n.val]'hidx with temporary}
        refine ⟨⟨by omega,updated,?_,?_⟩,by omega⟩
        · simpa only [updated,withBoard,seatAt,Array.set_val_eq,List.getElem_set_self] using board_twice g seat hi board updated
        · simp only [updated,alloc.vec.Vec.set_val_eq,List.map_set]
          rw [hnext,prefix_succ change id _ n.val hlt,if_pos hit]
          rw [hprefix]
          congr 1
          rw [hobject]
          apply changed_refines
          simpa only [seat_board,hobject] using happlied
      · apply WP.spec_mono (other_step (withBoard g seat hi board) change id seat n hi
          (by simpa using hidx) (by simp only [seat_board]; omega)
          (by simpa only [seat_board,hobject] using hit))
        rintro result ⟨next,hnext,rfl⟩
        simp only
        refine ⟨⟨by omega,board,rfl,?_⟩,by omega⟩
        rw [hnext,prefix_succ change id _ n.val hlt,if_neg hit,← hprefix]
        have he : (board.val.map TwoDeck.permanent)[n.val]'(by simpa using hidx) =
            TwoDeck.permanent ((seatAt g seat hi).board.val[n.val]'hlt) := by simp [hobject]
        rw [← he,List.set_getElem_self]
    · apply WP.spec_mono (finished (withBoard g seat hi board) change id seat n hi (by simp only [seat_board]; omega))
      intro result hr
      rw [hr]
      simp only
      refine ⟨board,?_,rfl⟩
      have he : n.val = (seatAt g seat hi).board.length := by omega
      simpa only [he,prefix_end] using hprefix
  · refine ⟨by simp,(seatAt g seat hi).board,(board_same g seat hi).symm,?_⟩
    exact (prefix_start change id (seatAt g seat hi).board.val).symm

@[step] theorem seat_step (g : Game) (change : spells.Modification) (id : U8)
    (seat : Usize) (hi : seat.val < 2) (hb : (seatAt g seat hi).board.length ≤ 240)
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3.body change id g seat ⦃ r =>
      ∃ (board : alloc.vec.Vec Permanent) (next : Usize),
        board.val.map TwoDeck.permanent = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed change p else TwoDeck.permanent p) ∧
        next.val = seat.val + 1 ∧ r = .cont (withBoard g seat hi board,next) ⦄ := by
  obtain ⟨result,hr,board,hboard,hpacked⟩ := exact_result _ _ (scan g change id seat hi hb hs)
  unfold spells.Game.execute_instruction_loop3.body
  have hlt : seat < 2#usize := by scalar_tac
  simp only [hlt,↓reduceIte]
  rw [hr,hpacked]
  simp only [packed,bind_ok]
  step as ⟨next,hnext⟩
  exact ⟨board,next,hboard,hnext,rfl⟩
@[step] theorem both_seats (g : Game) (change : spells.Modification) (id : U8)
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction_loop3 g change id 0#usize ⦃ r =>
      ∃ (board0 board1 : alloc.vec.Vec Permanent),
        BoardResult g.seats.val[0].board board0 change id ∧
        BoardResult g.seats.val[1].board board1 change id ∧
        r = withBoard (withBoard g 0#usize (by decide) board0) 1#usize (by decide) board1 ⦄ := by
  unfold spells.Game.execute_instruction_loop3
  unfold loop
  apply WP.spec_bind (seat_step g change id 0#usize (by decide) (hb 0) (hs 0))
  rintro result ⟨board0,next0,hb0,hn0,rfl⟩
  have nextZero : next0 = 1#usize := by scalar_tac
  subst next0
  simp only
  let first := withBoard g 0#usize (by decide) board0
  have hseat : seatAt first 1#usize (by decide) = g.seats.val[1] := by
    simp [first,withBoard,seatAt,Array.set_val_eq,List.getElem_set]
  unfold loop
  apply WP.spec_bind (seat_step first change id 1#usize (by decide)
    (by rw [hseat]; exact hb 1) (by rw [hseat]; exact hs 1))
  rintro result ⟨board1,next1,hb1,hn1,rfl⟩
  have nextOne : next1 = 2#usize := by scalar_tac
  subst next1
  simp only
  unfold loop
  simp only [spells.Game.execute_instruction_loop3.body,lt_self_iff_false,↓reduceIte,bind_ok,WP.spec_ok]
  refine ⟨board0,board1,hb0,?_,rfl⟩
  simpa only [BoardResult,hseat] using hb1
@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (change : spells.Modification) (first second : Bool) (id : U8)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : SpellCharacteristics.selectedTarget slot spell.targets = some (.Creature id))
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe change p) :
    spells.Game.execute_instruction g spell (.Modify slot change) first second ⦃ r =>
      r.1 = false ∧ ModifiedGame g r.2 change id ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,target]
  all_goals
    step with both_seats g change id hb hs as ⟨after,board0,board1,h0,h1,he⟩
    exact ⟨board0,board1,h0,h1,he⟩

#print axioms instruction
#print axioms both_seats
end SharedModify
