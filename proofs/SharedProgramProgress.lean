import SharedInstructionProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgramProgress
open SharedProgressRank
noncomputable section

theorem sequenced (g r : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (h : SharedProgram.Sequenced g r spell p first second failed) :
    priority r + 12 * g.next_id.val ≤ priority g + 12 * r.next_id.val ∧
      r.next_id.val ≤ g.next_id.val + TokenCapacity.program p := by
  obtain ⟨middle,failedHead,head,tail⟩ := h
  have one := SharedInstructionProgress.instruction g middle spell p.first first second failedHead head
  have allocated := SharedInstructionProgress.allocation g middle spell p.first first second failedHead head
  cases ht : p.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact ⟨one,by simpa [TokenCapacity.program,ht] using allocated⟩
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,combined⟩ := tail
    have two := SharedInstructionProgress.instruction middle r spell instr first second failedNext next
    have allocatedNext := SharedInstructionProgress.allocation middle r spell instr first second failedNext next
    refine ⟨SharedResolutionMeasure.trans g middle r one two,?_⟩
    simp only [TokenCapacity.program,ht,Option.map_some,Option.getD_some]
    omega

theorem executed (g r : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (h : SharedProgram.Executed g r spell p first second failed) :
    priority r + 12 * g.next_id.val ≤ priority g + 12 * r.next_id.val ∧
      r.next_id.val ≤ g.next_id.val + TokenCapacity.program p := by
  unfold SharedProgram.Executed at h
  split_ifs at h
  · exact sequenced g r spell p first second failed h
  · rw [h.1]; exact ⟨le_refl _,Nat.le_add_right _ _⟩

#print axioms sequenced
#print axioms executed
end
end SharedProgramProgress
