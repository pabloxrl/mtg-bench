import SpellConservation
import SpellRegistry

open Aeneas Aeneas.Std mtg_engine
namespace SpellNoAllocation

/-- The legacy allocation argument applies only when neither instruction creates
objects. Counters do not allocate; token-producing programs require a new budget. -/
def Instruction : spells.Instruction → Prop
  | .CreateTokens _ _ _ => False
  | _ => True

def Program (program : spells.Program) : Prop :=
  Instruction program.first ∧ ∀ instruction, program.second = some instruction → Instruction instruction

theorem supported (instruction : spells.Instruction)
    (h : SpellRegistry.SupportedInstruction instruction) : Instruction instruction := by
  cases instruction <;> simp_all [SpellRegistry.SupportedInstruction,Instruction]

theorem ordinary (card : cards.Card) (hc : card.val < 52) (program : spells.Program)
    (ability : (Mana.facts card).ability = .Spell program) : Program program := by
  obtain ⟨tail,head⟩ := SpellRegistry.program_shape card hc program ability
  exact ⟨supported _ head,by intro instruction present; simp [tail] at present⟩

theorem instruction (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (domain : Instruction instr)
    (effect : SpellInstruction.Effect g spell instr first second failed after) :
    after.next_id = g.next_id := by
  cases instr with
  | CreateTokens _ _ _ => contradiction
  | Draw binding quantity =>
    cases binding; cases quantity
    obtain ⟨seat,draw,rfl⟩ := effect
    rfl
  | Damage source slot quantity =>
    cases quantity
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]
    | some chosen =>
      simp only [target] at effect
      cases chosen with
      | Player player => obtain ⟨life,hl,rfl⟩ := effect.2; rfl
      | Creature id =>
        simp only [SpellDamage.Effect] at effect
        split_ifs at effect
        · obtain ⟨s0,s1,rfl,h0,h1⟩ := effect.2; rfl
        · rw [effect.2]
  | Destroy slot =>
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]
      | Creature id =>
        simp only [target] at effect
        obtain ⟨g0,g1,b0,b1,h0,h1,rfl⟩ := effect.2; rfl
  | Modify slot change =>
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]
      | Creature id =>
        simp only [target] at effect
        obtain ⟨b0,b1,h0,h1,rfl⟩ := effect.2; rfl
  | AddCounters slot quantity =>
    cases quantity
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]
      | Creature id =>
        simp only [target] at effect
        obtain ⟨b0,b1,h0,h1,rfl⟩ := effect.2; rfl

theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : Program program)
    (effect : SpellProgram.Sequenced g after spell program first second failed) :
    after.next_id = g.next_id := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have one := instruction g middle spell program.first first second failedHead domain.1 head
  cases ht : program.second with
  | none => simp only [ht] at tail; rw [tail.1]; exact one
  | some instr =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,he⟩ := tail
    exact (instruction middle after spell instr first second failedNext (domain.2 instr ht) next).trans one

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (domain : Program program)
    (effect : SpellProgram.Executed g after spell program first second failed) :
    after.next_id = g.next_id := by
  unfold SpellProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed domain effect
  · rw [effect.1]

#print axioms ordinary
#print axioms instruction
#print axioms executed
end SpellNoAllocation
