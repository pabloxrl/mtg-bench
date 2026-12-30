import ActivatedLibraryFrames
import SharedConservation
import SharedOrdinaryPost
import SharedExactClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedLibraryFrames
open ActivatedLibraryFrames

/-- Selected shared instructions cannot replenish libraries. Captured death
triggers and token creation retain mandatory-draw clock fields. -/
theorem instruction (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instr first second failed after) : Retained g after := by
  have frame := (SharedConservation.instruction g after spell instr first second failed effect).1
  refine ⟨by rw [frame],by rw [frame],?_⟩
  cases instr with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact fun _ => le_refl _
      | some target =>
        exact (damage g after target amount (by simpa only [choice] using effect.2)).library
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨s,hs,rfl⟩ := effect
      have remaining := hs.1
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [OpeningTransition.actorIndex,Array.set_val_eq,TwoDeck.atPlayer,TwoDeck.player,controller,remaining]
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]; exact fun _ => le_refl _
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact fun _ => le_refl _
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        obtain ⟨grave0,grave1,board0,board1,batch,_,_,_,rfl⟩ := hit
        intro i
        fin_cases i <;> simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq]
  | Modify slot change =>
    simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      rw [same]; exact fun _ => le_refl _
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact fun _ => le_refl _
      | Creature id =>
        have hit : SpellModify.ModifiedGame g after change id := by simpa only [choice] using effect.2
        obtain ⟨b0,b1,_,_,rfl⟩ := hit
        intro i
        fin_cases i <;> simp [SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq]
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases choice : SpellInstruction.selected spell slot first second with
      | none =>
        have same : after = g := by simpa only [choice] using effect.2
        rw [same]; exact fun _ => le_refl _
      | some target =>
        cases target with
        | Player player =>
          have same : after = g := by simpa only [choice] using effect.2
          rw [same]; exact fun _ => le_refl _
        | Creature id =>
          have hit : CounterInstruction.ModifiedGame g after amount id := by simpa only [choice] using effect.2
          obtain ⟨b0,b1,_,_,rfl⟩ := hit
          intro i
          fin_cases i <;> simp [CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq]
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,rfl,_,_⟩ := effect
      intro i
      fin_cases i <;> cases controller : spell.controller <;>
        simp [TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,controller]

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell program first second failed) : Retained g after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · obtain ⟨middle,failedHead,head,tail⟩ := effect
    have one := instruction g middle spell program.first first second failedHead head
    cases secondInstruction : program.second with
    | none =>
      simp only [secondInstruction] at tail
      rw [tail.1]; exact one
    | some instr =>
      simp only [secondInstruction] at tail
      obtain ⟨failedNext,next,_⟩ := tail
      exact trans g middle after one (instruction middle after spell instr first second failedNext next)
  · rw [effect.1]; exact unchanged g

theorem cleanup (g r : Game) (effect : SharedCleanup.Post g r) : Retained g r := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  refine ⟨rfl,rfl,?_⟩
  intro i
  fin_cases i <;> simp [Array.set_val_eq,h0.2.2.1,h1.2.2.1]


#print axioms instruction
#print axioms executed
#print axioms cleanup
end SharedLibraryFrames
