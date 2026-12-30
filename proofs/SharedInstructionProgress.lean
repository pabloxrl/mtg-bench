import SharedAllocationFrameProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedInstructionProgress
open SharedProgressRank
noncomputable section

theorem pending (g r : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (h : SharedInstruction.Effect g spell instr first second failed r) :
    g.triggers.pending.length ≤ r.triggers.pending.length := by
  cases instr with
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at h
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at h; rw [h.2]
    | some t =>
      cases t with
      | Player player => simp only [target] at h; rw [h.2]
      | Creature id =>
        simp only [target] at h
        obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,captured,rfl⟩ := h.2
        simp [captured,alloc.vec.Vec.length]
  | Damage source slot quantity =>
    have frame := (SpellConservation.instruction g r spell (.Damage source slot quantity) first second failed h).1
    rw [frame]
  | Draw binding quantity =>
    have frame := (SpellConservation.instruction g r spell (.Draw binding quantity) first second failed h).1
    rw [frame]
  | Modify slot change =>
    have frame := (SpellConservation.instruction g r spell (.Modify slot change) first second failed h).1
    rw [frame]
  | AddCounters slot quantity =>
    have frame := (SpellConservation.instruction g r spell (.AddCounters slot quantity) first second failed h).1
    rw [frame]
  | CreateTokens binding definition quantity =>
    have frame := (SpellConservation.instruction g r spell (.CreateTokens binding definition quantity) first second failed h).1
    rw [frame]

theorem instruction (g r : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (h : SharedInstruction.Effect g spell instr first second failed r) :
    priority r + 12 * g.next_id.val ≤ priority g + 12 * r.next_id.val := by
  have frame := (SharedConservation.instruction g r spell instr first second failed h).1
  have growth := SharedPotentialGrowth.instruction g r spell instr first second failed h
  have stack : r.stack = g.stack := by rw [frame]
  have mana : r.mana = g.mana := by rw [frame]
  exact SharedResolutionMeasure.effects g r
    (SharedAllocationFrameProgress.instruction g r spell instr first second failed h)
    (SharedEventInstruction.instruction g r spell instr first second failed h)
    (pending g r spell instr first second failed h) stack mana
    (SharedPotentialFrames.derived g r growth.2 growth.1 stack mana)

/-- Allocation during a program is bounded by the reservation of its actual
instructions; skipped/invalid targets cannot increase the requirement. -/
theorem allocation (g r : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (h : SharedInstruction.Effect g spell instr first second failed r) :
    r.next_id.val ≤ g.next_id.val + TokenCapacity.instruction instr := by
  cases instr with
  | CreateTokens binding definition quantity =>
    cases binding; cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,rfl,ids,objects⟩ := h
      simp [TokenObjects.updated,ids,TokenCapacity.instruction]
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at h
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at h; simp [h.2,TokenCapacity.instruction]
    | some t =>
      cases t with
      | Player player => simp only [target] at h; simp [h.2,TokenCapacity.instruction]
      | Creature id =>
        have same := (SharedDestroyCredit.credits g r id (by simpa only [target] using h.2)).2
        simp [same,TokenCapacity.instruction]
  | Damage source slot quantity =>
    have same := SpellNoAllocation.instruction g r spell (.Damage source slot quantity) first second failed trivial h
    simp [same,TokenCapacity.instruction]
  | Draw binding quantity =>
    have same := SpellNoAllocation.instruction g r spell (.Draw binding quantity) first second failed trivial h
    simp [same,TokenCapacity.instruction]
  | Modify slot change =>
    have same := SpellNoAllocation.instruction g r spell (.Modify slot change) first second failed trivial h
    simp [same,TokenCapacity.instruction]
  | AddCounters slot quantity =>
    have same := SpellNoAllocation.instruction g r spell (.AddCounters slot quantity) first second failed trivial h
    simp [same,TokenCapacity.instruction]

#print axioms pending
#print axioms instruction
#print axioms allocation
end
end SharedInstructionProgress
