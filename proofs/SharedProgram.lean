import SpellProgram
import SharedInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgram
open SpellProgram (sequence effects untargeted)

/-- Ordered shared effects retain captured destruction events. Targets are
checked before execution; state-based actions run after the entire program. -/
def Sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) : Prop :=
  ∃ middle failedHead,
    SharedInstruction.Effect g spell program.first first second failedHead middle ∧
    match program.second with
    | none => after = middle ∧ failed = failedHead
    | some instruction => ∃ failedNext,
        SharedInstruction.Effect middle spell instruction first second failedNext after ∧
        failed = (failedHead || failedNext)

/-- Composition checks actual instruction execution. The caller must establish
    the second instruction's resource conditions from the first effect. -/
@[step] theorem sequence_refines (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) (head : SharedInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead, SharedInstruction.Effect g spell program.first first second failedHead middle →
      ∀ instruction, program.second = some instruction → SharedInstruction.Ready middle spell instruction) :
    sequence g spell program first second ⦃ r => Sequenced g r.1 spell program first second r.2 ⦄ := by
  unfold SpellProgram.sequence
  step with SharedInstruction.execute g spell program.first first second head as ⟨failedHead,middle,hm⟩
  cases ht : program.second with
  | none =>
    simp only [WP.spec_ok]
    exact ⟨middle,failedHead,hm,by simp [ht]⟩
  | some instruction =>
    step with SharedInstruction.execute middle spell instruction first second (next middle failedHead hm instruction ht)
      as ⟨failedNext,after,hl⟩
    cases hf : failedNext
    all_goals
      simp only [hf,Bool.false_eq_true,↓reduceIte,bind_ok,WP.spec_ok]
      refine ⟨middle,failedHead,hm,?_⟩
      simp only [ht]
      exact ⟨failedNext,hl,by simp [hf]⟩

def Executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) : Prop :=
  if untargeted program.targets || first || second then
    Sequenced g after spell program first second failed
  else after = g ∧ failed = false

@[step] theorem effects_refines (g : Game) (spell : StackSpell) (program : spells.Program)
    (first second : Bool) (head : SharedInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead, SharedInstruction.Effect g spell program.first first second failedHead middle →
      ∀ instruction, program.second = some instruction → SharedInstruction.Ready middle spell instruction) :
    effects g spell program first second ⦃ r => Executed g r.1 spell program first second r.2 ⦄ := by
  unfold effects
  cases ht : program.targets <;> cases first <;> cases second <;>
    simp only [bind_ok,↓reduceIte]
  all_goals first
    | simpa [Executed,untargeted,ht] using sequence_refines g spell program _ _ head next
    | simp [Executed,untargeted,ht]

#print axioms sequence_refines
#print axioms effects_refines


end SharedProgram
