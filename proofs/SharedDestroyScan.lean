import SharedDestroyStep
import TriggerDeathScan

open Aeneas Aeneas.Std mtg_engine
namespace SharedDestroyScan
open SpellDestroy
noncomputable section

def entries (id : U8) (controller : Player) (board : List Permanent) :=
  board.flatMap (fun p => if p.id = id && p.token.isNone then
    TriggerEventEffect.emitted p.card controller p.id .Dies else [])

theorem entries_bound (id : U8) (controller : Player) (board : List Permanent) :
    (entries id controller board).length ≤ board.length := by
  induction board with
  | nil => simp [entries]
  | cons p ps ih =>
    have head : (if p.id = id && p.token.isNone then
        TriggerEventEffect.emitted p.card controller p.id .Dies else []).length ≤ 1 := by
      split
      · unfold TriggerEventEffect.emitted
        cases (Mana.facts p.card).ability <;> simp
        split <;> simp
      · simp
    simp only [entries,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem entries_succ (id : U8) (controller : Player) (board : List Permanent) (p : Permanent) :
    entries id controller (board ++ [p]) = entries id controller board ++
      (if p.id = id then if p.token.isNone then TriggerEventEffect.emitted p.card controller id .Dies else [] else []) := by
  by_cases hit : p.id = id <;> simp [entries,hit]

def updated (g : Game) (seat : Usize) (hi : seat.val < 2) (grave : alloc.vec.Vec cards.Card)
    (batch : triggers.Batch) : Game := {withGrave g seat hi grave with triggers := batch}

@[simp] theorem seat_updated (g : Game) (seat : Usize) (hi : seat.val < 2)
    (grave : alloc.vec.Vec cards.Card) (batch : triggers.Batch) :
    seatAt (updated g seat hi grave batch) seat hi = {seatAt g seat hi with graveyard := grave} := by
  simp [updated,seatAt,withGrave,Array.set_val_eq]

theorem updated_twice (g : Game) (seat : Usize) (hi : seat.val < 2)
    (a b : alloc.vec.Vec cards.Card) (batch next : triggers.Batch) :
    updated (updated g seat hi a batch) seat hi b next = updated g seat hi b next := by
  simp only [updated,withGrave,seatAt,Array.set_val_eq,List.getElem_set_self]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq,List.set_set]

def Scan (g current : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (survivors : alloc.vec.Vec Permanent) (n : Nat) : Prop :=
  n ≤ (seatAt g seat hi).board.length ∧ ∃ (grave : alloc.vec.Vec cards.Card) (batch : triggers.Batch),
    current = updated g seat hi grave batch ∧
    grave.val = (seatAt g seat hi).graveyard.val ++ removed id ((seatAt g seat hi).board.val.take n) ∧
    survivors.val = retained id ((seatAt g seat hi).board.val.take n) ∧
    batch.pending.val = g.triggers.pending.val ++ entries id (owner seat) ((seatAt g seat hi).board.val.take n)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
@[step] theorem scan (g : Game) (id : U8) (seat : Usize) (hi : seat.val < 2)
    (hb : (seatAt g seat hi).board.length ≤ 240)
    (hg : (seatAt g seat hi).graveyard.length ≤ 40)
    (hc : ∀ p ∈ (seatAt g seat hi).board.val, p.card.val < 60)
    (room : g.triggers.pending.length + (seatAt g seat hi).board.length < Usize.max) :
    spells.Game.destroy_target_loop0_loop0 g id seat (owner seat) (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      ∃ (grave : alloc.vec.Vec cards.Card) (survivors : alloc.vec.Vec Permanent) (batch : triggers.Batch),
        grave.val = (seatAt g seat hi).graveyard.val ++ removed id (seatAt g seat hi).board.val ∧
        survivors.val = retained id (seatAt g seat hi).board.val ∧
        batch.pending.val = g.triggers.pending.val ++ entries id (owner seat) (seatAt g seat hi).board.val ∧
        r = packed (updated g seat hi grave batch) survivors ⦄ := by
  unfold spells.Game.destroy_target_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => (seatAt g seat hi).board.length - x.2.2.val)
    (fun x => Scan g x.1 id seat hi x.2.1 x.2.2.val)
  · rintro ⟨current,survivors,n⟩ ⟨hn,grave,batch,hcurrent,hgrave,hsurv,hpending⟩
    dsimp only at hn hcurrent hgrave hsurv hpending ⊢
    subst current
    have batchRoom : batch.pending.length < Usize.max := by
      have added := entries_bound id (owner seat) ((seatAt g seat hi).board.val.take n.val)
      have taken := List.length_take_le n.val (seatAt g seat hi).board.val
      simp only [alloc.vec.Vec.length] at room hn ⊢
      rw [hpending,List.length_append]
      omega
    by_cases hlt : n.val < (seatAt g seat hi).board.length
    · have hprefix : (seatAt g seat hi).board.val.take (n.val+1) =
          (seatAt g seat hi).board.val.take n.val ++ [(seatAt g seat hi).board.val[n.val]'hlt] := by
        rw [List.take_add_one]
        simp only [List.getElem?_eq_getElem hlt,Option.toList_some]
      have hremoved : (removed id ((seatAt g seat hi).board.val.take n.val)).length ≤ n.val := by
        unfold removed
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
      have hretained : (retained id ((seatAt g seat hi).board.val.take n.val)).length ≤ n.val :=
        (List.length_filter_le _ _).trans (List.length_take_le _ _)
      by_cases hit : ((seatAt g seat hi).board.val[n.val]'hlt).id = id
      · apply WP.spec_mono (SharedDestroyStep.matching_step (updated g seat hi grave batch) id seat n survivors hi
          (by simpa using hlt) (by simpa using hb)
          (by simp only [seat_updated]; change grave.val.length < 280; rw [hgrave,List.length_append]; change (seatAt g seat hi).graveyard.val.length ≤ 40 at hg; omega)
          (by simpa using hit) (by simpa using hc) batchRoom)
        rintro result ⟨nextGrave,next,nextBatch,hnextGrave,hnext,captured,rfl⟩
        dsimp only
        refine ⟨⟨by omega,nextGrave,nextBatch,?_,?_,?_,?_⟩,by omega⟩
        · exact updated_twice g seat hi grave nextGrave batch nextBatch
        · rw [hnext,hprefix,removed_succ,if_pos hit]
          simp only [seat_updated] at hnextGrave
          rw [hgrave] at hnextGrave
          simpa only [List.append_assoc] using hnextGrave
        · rw [hnext,hprefix,retained_succ,if_pos hit,List.append_nil]
          exact hsurv
        · rw [hnext,hprefix,entries_succ,if_pos hit]
          simpa [updated,withGrave,seatAt,Array.set_val_eq,hpending,List.append_assoc] using captured
      · apply WP.spec_mono (SharedDestroyStep.other_step (updated g seat hi grave batch) id seat n survivors hi
          (by simpa using hlt) (by simpa using hb)
          (by change survivors.val.length < 280; rw [hsurv]; omega) (by simpa using hit))
        rintro result ⟨kept,next,hkept,hnext,rfl⟩
        dsimp only
        refine ⟨⟨by omega,grave,batch,rfl,?_,?_,?_⟩,by omega⟩
        · rw [hnext,hprefix,removed_succ,if_neg hit,List.append_nil]; exact hgrave
        · rw [hnext,hprefix,retained_succ,if_neg hit]
          simp only [seat_updated] at hkept
          rw [hsurv] at hkept
          exact hkept
        · rw [hnext,hprefix,entries_succ,if_neg hit,List.append_nil]; exact hpending
    · apply WP.spec_mono (SpellDestroy.finished (updated g seat hi grave batch) id seat n survivors hi (by simp only [seat_updated]; omega))
      intro result hr
      rw [hr]
      dsimp only
      have he : n.val = (seatAt g seat hi).board.length := by omega
      exact ⟨grave,survivors,batch,by simpa [he] using hgrave,by simpa [he] using hsurv,by simpa [he] using hpending,rfl⟩
  · refine ⟨by simp,(seatAt g seat hi).graveyard,g.triggers,?_,?_,?_,?_⟩
    · simp [updated,grave_same]
    · simp [removed]
    · simp [retained]
    · simp [entries]

#print axioms scan
end
end SharedDestroyScan
