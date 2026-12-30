import SharedCreditCounters
import SharedDestroyCredit
import SharedDestroyCounterCredit
import TokenCreditAllocation
import CounterCreditTokens

open Aeneas Aeneas.Std mtg_engine
namespace SharedInstructionCredits
noncomputable section

def Reserved (g : Game) (tokens counters : Nat) : Prop :=
  g.next_id.val + TokenCapacity.remaining g + tokens ≤ 240 ∧
    CounterCapacity.used g + CounterCapacity.remaining g + counters ≤ 320

def Unique (g : Game) : Prop :=
  ((g.seats.val[0].board.val ++ g.seats.val[1].board.val).map Permanent.id).Nodup

theorem unchanged (g after : Game) (tokens counters : Nat)
    (same : SharedCreditsUnchanged.Same g after) (reserved : Reserved g tokens counters) :
    Reserved after tokens counters := by
  simpa only [Reserved,same.allocation,same.counters,same.used,same.identity] using reserved

/-- Ordered effects consume their reserved lifetime resources. No finite-deck
bound is substituted for object/counter growth. Unique IDs bound target fanout. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (tokens counters : Nat)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (unique : Unique g) (reserved : Reserved g tokens counters)
    (tokenRoom : TokenCapacity.instruction instruction ≤ tokens)
    (counterRoom : CounterCapacity.instruction instruction ≤ counters) :
    Reserved after (tokens - TokenCapacity.instruction instruction)
      (counters - CounterCapacity.instruction instruction) := by
  cases instruction with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      simp only [TokenCapacity.instruction,CounterCapacity.instruction,Nat.sub_zero]
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using reserved
      | some target =>
        have hit : SpellDamage.Effect g target amount after := by simpa only [choice] using effect.2
        exact unchanged g after tokens counters (SharedCreditsUnchanged.damage g after target amount hit) reserved
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      simp only [TokenCapacity.instruction,CounterCapacity.instruction,Nat.sub_zero]
      exact unchanged g after tokens counters (SharedCreditsUnchanged.draw g after spell amount failed effect) reserved
  | Modify slot change =>
    simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
    simp only [TokenCapacity.instruction,CounterCapacity.instruction,Nat.sub_zero]
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using reserved
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using reserved
      | Creature id =>
        have hit : SpellModify.ModifiedGame g after change id := by simpa only [choice] using effect.2
        exact unchanged g after tokens counters (SharedCreditsUnchanged.modify g after id change hit) reserved
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    simp only [TokenCapacity.instruction,CounterCapacity.instruction,Nat.sub_zero]
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using reserved
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using reserved
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        have alloc := SharedDestroyCredit.credits g after id hit
        have count := SharedDestroyCounterCredit.credits g after id hit
        unfold Reserved at reserved ⊢
        rw [alloc.1,alloc.2,count.1]
        constructor <;> omega
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      simp only [TokenCapacity.instruction,CounterCapacity.instruction,Nat.sub_zero]
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        unfold Reserved at reserved ⊢
        rw [same]
        constructor <;> omega
      | some target =>
        cases target with
        | Player player =>
          have same : after = g := by simpa only [choice] using effect.2
          unfold Reserved at reserved ⊢
          rw [same]
          constructor <;> omega
        | Creature id =>
          have hit : CounterInstruction.ModifiedGame g after amount id := by simpa only [choice] using effect.2
          have alloc := SharedCreditCounters.allocation g after amount id hit
          have count := CounterCreditInstruction.consumes g after amount id counters hit unique counterRoom reserved.2
          exact ⟨by simpa only [alloc.1,alloc.2] using reserved.1,count⟩
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      have alloc := TokenCreditAllocation.board_credit g spell.card definition spell.controller amount board objects
      have count := CounterCreditTokens.board_credit g spell.card definition spell.controller amount board objects
      rw [result]
      cases controller : spell.controller <;>
        simp [Reserved,TokenCapacity.instruction,CounterCapacity.instruction,
          TokenCapacity.remaining,TokenCapacity.seat,CounterCapacity.remaining,CounterCapacity.seat,CounterCapacity.used,
          TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,controller,advanced]
          at reserved tokenRoom counterRoom alloc count ⊢ <;> omega

#print axioms instruction
end
end SharedInstructionCredits
