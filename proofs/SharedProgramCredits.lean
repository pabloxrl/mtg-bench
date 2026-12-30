import SharedInstructionCredits
import SharedIdentity
import SharedProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgramCredits
open SharedInstructionCredits (Reserved)
noncomputable section

/-- The second instruction receives only the unspent reservation of the first.
Object identity is preserved between effects, including token allocation. -/
theorem sequenced (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (tokens counters : Nat)
    (effect : SharedProgram.Sequenced g after spell program first second failed)
    (fresh : InteractionIdentity.Fresh g) (reserved : Reserved g tokens counters)
    (tokenRoom : TokenCapacity.program program ≤ tokens)
    (counterRoom : CounterCapacity.program program ≤ counters) :
    InteractionIdentity.Fresh after ∧ Reserved after (tokens - TokenCapacity.program program)
      (counters - CounterCapacity.program program) := by
  obtain ⟨middle,failedHead,head,tail⟩ := effect
  have tHead : TokenCapacity.instruction program.first ≤ tokens := by
    unfold TokenCapacity.program at tokenRoom
    omega
  have cHead : CounterCapacity.instruction program.first ≤ counters := by
    unfold CounterCapacity.program at counterRoom
    omega
  have reservedHead := SharedInstructionCredits.instruction g middle spell program.first first second failedHead
    tokens counters head (SharedTokenIdentity.unique g fresh) reserved tHead cHead
  have freshHead := SharedIdentity.instruction g middle spell program.first first second failedHead head fresh
  cases ht : program.second with
  | none =>
    simp only [ht] at tail
    rw [tail.1]
    exact ⟨freshHead,by simpa [TokenCapacity.program,CounterCapacity.program,ht] using reservedHead⟩
  | some instruction =>
    simp only [ht] at tail
    obtain ⟨failedNext,next,combined⟩ := tail
    have tNext : TokenCapacity.instruction instruction ≤ tokens - TokenCapacity.instruction program.first := by
      simp only [TokenCapacity.program,ht,Option.map_some,Option.getD_some] at tokenRoom
      omega
    have cNext : CounterCapacity.instruction instruction ≤ counters - CounterCapacity.instruction program.first := by
      simp only [CounterCapacity.program,ht,Option.map_some,Option.getD_some] at counterRoom
      omega
    have reservedNext := SharedInstructionCredits.instruction middle after spell instruction first second failedNext
      (tokens - TokenCapacity.instruction program.first) (counters - CounterCapacity.instruction program.first)
      next (SharedTokenIdentity.unique middle freshHead) reservedHead tNext cNext
    refine ⟨SharedIdentity.instruction middle after spell instruction first second failedNext next freshHead,?_⟩
    simpa [TokenCapacity.program,CounterCapacity.program,ht,Nat.sub_sub] using reservedNext

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (tokens counters : Nat)
    (effect : SharedProgram.Executed g after spell program first second failed)
    (fresh : InteractionIdentity.Fresh g) (reserved : Reserved g tokens counters)
    (tokenRoom : TokenCapacity.program program ≤ tokens)
    (counterRoom : CounterCapacity.program program ≤ counters) :
    InteractionIdentity.Fresh after ∧ Reserved after (tokens - TokenCapacity.program program)
      (counters - CounterCapacity.program program) := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · exact sequenced g after spell program first second failed tokens counters effect fresh reserved tokenRoom counterRoom
  · rw [effect.1]
    refine ⟨fresh,?_⟩
    unfold Reserved at reserved ⊢
    constructor <;> omega

/-- Reserving precisely the program's two resource costs yields both budgets
after actual effect execution, regardless of targeting success. -/
theorem budgets (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell program first second failed)
    (fresh : InteractionIdentity.Fresh g)
    (reserved : Reserved g (TokenCapacity.program program) (CounterCapacity.program program)) :
    InteractionIdentity.Fresh after ∧ TokenCapacity.Budget after ∧ CounterCapacity.Budget after := by
  have result := executed g after spell program first second failed _ _ effect fresh reserved (by rfl) (by rfl)
  simpa [Reserved,TokenCapacity.Budget,CounterCapacity.Budget] using result

#print axioms executed
#print axioms budgets
end
end SharedProgramCredits
