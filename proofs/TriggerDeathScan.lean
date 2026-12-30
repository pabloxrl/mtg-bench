import TriggerDeathStep
import TriggerLegacyDeaths

open Aeneas Aeneas.Std mtg_engine
namespace TriggerDeathScan
noncomputable section

def entries (dt : Array Bool 240#usize) (controller : Player) (board : List Permanent) :=
  board.flatMap (TriggerDeathStep.entries dt controller)

theorem one_bound (dt : Array Bool 240#usize) (controller : Player) (p : Permanent) :
    (TriggerDeathStep.entries dt controller p).length ≤ 1 := by
  unfold TriggerDeathStep.entries
  split
  · unfold TriggerEventEffect.emitted
    cases (Mana.facts p.card).ability <;> simp
    split <;> simp
  · simp

theorem entries_bound (dt : Array Bool 240#usize) (controller : Player) (board : List Permanent) :
    (entries dt controller board).length ≤ board.length := by
  induction board with
  | nil => simp [entries]
  | cons p ps ih =>
    have head := one_bound dt controller p
    simp only [entries,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem entries_succ (dt : Array Bool 240#usize) (controller : Player)
    (board : List Permanent) (i : Nat) (inside : i < board.length) :
    entries dt controller (board.take (i+1)) = entries dt controller (board.take i) ++
      TriggerDeathStep.entries dt controller board[i] := by
  unfold entries
  rw [List.take_add_one]
  simp only [List.flatMap_append,List.getElem?_eq_getElem inside,Option.toList_some,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- The actual scan captures all deaths in board order before any removal.
Its explicit pending reservation is consumed monotonically, never truncated. -/
@[step] theorem scan (g : Game) (dt : Array Bool 240#usize) (seat : Usize)
    (controller : Player) (hs : seat.val < 2) (s : Seat)
    (atSeat : g.seats.val[seat.val]'(by simpa using hs) = s)
    (room : g.triggers.pending.length + s.board.length < Usize.max)
    (cards : ∀ p ∈ s.board.val, p.card.val < 60)
    (identities : ∀ p ∈ s.board.val, p.id.val < 240)
    (toughness : ∀ p ∈ s.board.val, PermanentToughness.Bounds p) :
    triggers.Game.remove_lethal_with_triggers_loop0_loop0 g dt seat controller 0#usize
      ⦃ r => ∃ batch,
        batch.pending.val = g.triggers.pending.val ++ entries dt controller s.board.val ∧
        r = TriggerLegacyDeaths.fields {g with triggers := batch} ⦄ := by
  unfold triggers.Game.remove_lethal_with_triggers_loop0_loop0
  apply loop.spec_decr_nat (fun x => s.board.length - x.2.val)
    (fun x => x.2.val ≤ s.board.length ∧ ∃ batch,
      x.1 = {g with triggers := batch} ∧
      batch.pending.val = g.triggers.pending.val ++ entries dt controller (s.board.val.take x.2.val))
  · rintro ⟨game,i⟩ ⟨bound,batch,rfl,pending⟩
    dsimp only at bound pending
    have batchRoom : batch.pending.length < Usize.max := by
      have added := entries_bound dt controller (s.board.val.take i.val)
      have taken := List.length_take_le i.val s.board.val
      change batch.pending.val.length < Usize.max
      rw [pending,List.length_append]
      simp only [alloc.vec.Vec.length] at room bound
      omega
    by_cases inside : i.val < s.board.length
    · have member : s.board.val[i.val] ∈ s.board.val := List.getElem_mem _
      apply WP.spec_mono (TriggerDeathStep.scan_one {g with triggers := batch} dt seat controller i hs s
        atSeat inside (by omega) s.board.val[i.val] rfl
        (cards _ member) (identities _ member) (toughness _ member) batchRoom)
      rintro output ⟨after,next,nextEq,captured,result⟩
      rw [result]
      dsimp only
      refine ⟨?_,by omega⟩
      refine ⟨by omega,after,rfl,?_⟩
      rw [captured,pending,nextEq,entries_succ dt controller s.board.val i.val inside,List.append_assoc]
    · unfold triggers.Game.remove_lethal_with_triggers_loop0_loop0.body
      step as ⟨actual,actualEq⟩
      have actualS : actual = s := actualEq.trans atSeat
      rw [actualS]
      have finished : ¬ i < alloc.vec.Vec.len s.board := by scalar_tac
      simp only [finished,↓reduceIte,WP.spec_ok]
      have done : i.val = s.board.length := by omega
      refine ⟨batch,?_,rfl⟩
      simpa [done] using pending
  · refine ⟨by simp,g.triggers,rfl,?_⟩
    simp [entries]

#print axioms scan
end
end TriggerDeathScan
