import SharedEventFrames
import SharedDestroyEventCredit
import EventCreditTokens

open Aeneas Aeneas.Std mtg_engine
namespace SharedEventInstruction
noncomputable section

/-- Every shared instruction preserves outstanding event credit. Destruction
transfers credit to pending snapshots; token creation contributes no triggers. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after) :
    EventCapacity.remaining after = EventCapacity.remaining g := by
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
        exact SharedEventFrames.damage g after target amount hit
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact SharedEventFrames.draw g after spell amount failed effect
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
        exact SharedEventFrames.modify g after id change hit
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
        exact SharedDestroyEventCredit.credits g after id hit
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
          exact SharedEventFrames.counters g after amount id hit
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      have credit := EventCreditTokens.board_credit g spell.card definition spell.controller amount board objects
      rw [result]
      cases controller : spell.controller <;>
        simp [EventCapacity.remaining,EventCapacity.seat,TokenObjects.updated,
          TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,controller] at credit ⊢ <;> omega

#print axioms instruction
end
end SharedEventInstruction
