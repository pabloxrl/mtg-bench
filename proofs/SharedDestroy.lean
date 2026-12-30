import SharedDestroyScan

open Aeneas Aeneas.Std mtg_engine
namespace SharedDestroy
open SpellDestroy SharedDestroyScan
noncomputable section

private theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  cases m using Result.cases <;> simp_all

private theorem owner_refines (seat : Usize) :
    (if seat = 0#usize then (Result.ok Player.One) else Result.ok Player.Two) =
      .ok (owner seat) := by
  unfold owner
  split_ifs <;> rfl

@[step] theorem seat_step (g : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (hb : (seatAt g seat hi).board.length ≤ 240)
    (hg : (seatAt g seat hi).graveyard.length ≤ 40)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 60)
    (room : g.triggers.pending.length + (seatAt g seat hi).board.length < Usize.max) :
    spells.Game.destroy_target_loop0.body id g seat ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (survivors : alloc.vec.Vec Permanent) (next : Usize) (batch : triggers.Batch),
        grave.val = (seatAt g seat hi).graveyard.val ++ removed id (seatAt g seat hi).board.val ∧
        survivors.val = retained id (seatAt g seat hi).board.val ∧
        next.val = seat.val + 1 ∧
        batch.pending.val = g.triggers.pending.val ++ entries id (owner seat) (seatAt g seat hi).board.val ∧
        r = .cont ({g with triggers := batch,seats := g.seats.set seat {seatAt g seat hi with graveyard := grave, board := survivors}}, next) ⦄ := by
  obtain ⟨result,hr,grave,survivors,batch,hgrave,hsurv,pending,hpacked⟩ := exact_result _ _ (SharedDestroyScan.scan g id seat hi hb hg hc room)
  unfold spells.Game.destroy_target_loop0.body
  have hlt : seat < 2#usize := by scalar_tac
  simp only [hlt, ↓reduceIte, owner_refines, bind_ok]
  rw [hr,hpacked]
  simp only [packed,bind_ok]
  step
  step as ⟨s,back,hs,hback⟩
  have he : s = {seatAt g seat hi with graveyard := grave} := by
    simpa [updated,withGrave,seatAt,Array.set_val_eq] using hs
  subst s
  simp only [hback]
  step as ⟨s,back,hs,hback⟩
  have he : s = {seatAt g seat hi with graveyard := grave} := by
    simpa [updated,withGrave,seatAt,Array.set_val_eq] using hs
  subst s
  step as ⟨next,hnext⟩
  refine ⟨grave,survivors,next,batch,hgrave,hsurv,hnext,pending,?_⟩
  simp only [hback,updated,withGrave]
  congr 3
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq,List.set_set]

def completed (g : Game) (seat : Usize) (hi : seat.val < 2)
    (grave : alloc.vec.Vec cards.Card) (board : alloc.vec.Vec Permanent) (batch : triggers.Batch) : Game :=
  {SpellDestroy.update g seat hi grave board with triggers := batch}

def Destroyed (g : Game) (id : U8) (r : Game) : Prop :=
  ∃ (grave0 grave1 : alloc.vec.Vec cards.Card) (board0 board1 : alloc.vec.Vec Permanent) (batch : triggers.Batch),
    SeatResult g.seats.val[0] id grave0 board0 ∧ SeatResult g.seats.val[1] id grave1 board1 ∧
    batch.pending.val = g.triggers.pending.val ++ entries id .One g.seats.val[0].board.val ++
      entries id .Two g.seats.val[1].board.val ∧
    r = {SpellDestroy.update (SpellDestroy.update g 0#usize (by decide) grave0 board0)
      1#usize (by decide) grave1 board1 with triggers := batch}

@[step] theorem destroy (g : Game) (id : U8)
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (hg : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60)
    (room : g.triggers.pending.length + g.seats.val[0].board.length + g.seats.val[1].board.length < Usize.max) :
    spells.Game.destroy_target g id ⦃ r => Destroyed g id r ⦄ := by
  unfold spells.Game.destroy_target spells.Game.destroy_target_loop0
  unfold loop
  apply WP.spec_bind (seat_step g id 0#usize (by decide) (hb 0) (hg 0) (hc 0) (by change g.triggers.pending.length + g.seats.val[0].board.length < Usize.max; omega))
  rintro result ⟨grave0,board0,next0,batch0,hg0,hb0,hn0,pending0,rfl⟩
  have nextZero : next0 = 1#usize := by scalar_tac
  subst next0
  simp only
  let first := completed g 0#usize (by decide) grave0 board0 batch0
  have hseat : seatAt first 1#usize (by decide) = g.seats.val[1] := by
    simp [first,completed,SpellDestroy.update,seatAt,Array.set_val_eq]
  have room1 : first.triggers.pending.length + (seatAt first 1#usize (by decide)).board.length < Usize.max := by
    have bound := entries_bound id .One g.seats.val[0].board.val
    simp only [owner,show 0#usize = 0#usize from rfl,↓reduceIte,seatAt,show (0#usize).val = 0 from rfl] at pending0
    change batch0.pending.length + _ < Usize.max
    rw [hseat]
    simp only [alloc.vec.Vec.length] at room ⊢
    rw [pending0,List.length_append]
    omega
  unfold loop
  apply WP.spec_bind (seat_step first id 1#usize (by decide)
    (by rw [hseat]; exact hb 1) (by rw [hseat]; exact hg 1) (by rw [hseat]; exact hc 1) room1)
  rintro result ⟨grave1,board1,next1,batch1,hg1,hb1,hn1,pending1,rfl⟩
  have nextOne : next1 = 2#usize := by scalar_tac
  subst next1
  simp only
  unfold loop
  simp only [spells.Game.destroy_target_loop0.body,lt_self_iff_false,↓reduceIte,bind_ok,WP.spec_ok]
  refine ⟨grave0,grave1,board0,board1,batch1,⟨hg0,hb0⟩,?_,?_,rfl⟩
  · simpa only [SeatResult,hseat] using And.intro hg1 hb1
  · simp only [hseat,owner,show ¬ 1#usize = 0#usize by decide,↓reduceIte] at pending1
    change batch1.pending.val = batch0.pending.val ++ _ at pending1
    rw [pending1,pending0]
    rfl

/-- The actual typed instruction dispatches the selected creature identity to
shared destruction, including captured death events. -/
@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (first second : Bool) (id : U8)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : SpellCharacteristics.selectedTarget slot spell.targets = some (.Creature id))
    (hb : ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240)
    (hg : ∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60)
    (room : g.triggers.pending.length + g.seats.val[0].board.length + g.seats.val[1].board.length < Usize.max) :
    spells.Game.execute_instruction g spell (.Destroy slot) first second ⦃ r =>
      r.1 = false ∧ Destroyed g id r.2 ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,target]
  all_goals
    step with destroy g id hb hg hc room as ⟨after,effect⟩
    exact effect

#print axioms instruction

#print axioms destroy

#print axioms seat_step
end
end SharedDestroy
