import SharedInstructionCredits
import SharedResolutionMeasure

open Aeneas Aeneas.Std mtg_engine
namespace SharedAllocationFrameProgress
noncomputable section

/-- Instructions preserve latent allocation credits while the current program
has already been popped. New identities consume that popped reservation. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after) :
    TokenCapacity.remaining after = TokenCapacity.remaining g := by
  cases instruction with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]
      | some target =>
        have hit : SpellDamage.Effect g target amount after := by simpa only [choice] using effect.2
        exact (SharedCreditsUnchanged.damage g after target amount hit).allocation
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact (SharedCreditsUnchanged.draw g after spell amount failed effect).allocation
  | Modify slot change =>
    simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]
      | Creature id =>
        have hit : SpellModify.ModifiedGame g after change id := by simpa only [choice] using effect.2
        exact (SharedCreditsUnchanged.modify g after id change hit).allocation
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact (SharedDestroyCredit.credits g after id hit).1
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]
      | some target =>
        cases target with
        | Player player =>
          have same : after = g := by simpa only [choice] using effect.2
          rw [same]
        | Creature id =>
          have hit : CounterInstruction.ModifiedGame g after amount id := by simpa only [choice] using effect.2
          exact (SharedCreditCounters.allocation g after amount id hit).1
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      have credit := TokenCreditAllocation.board_credit g spell.card definition spell.controller amount board objects
      rw [result]
      cases controller : spell.controller <;>
        simp [TokenCapacity.remaining,TokenCapacity.seat,TokenObjects.updated,
          TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,controller] at credit ⊢ <;> omega

#print axioms instruction
end
end SharedAllocationFrameProgress
