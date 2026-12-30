import SharedPotential
import ActivatedOrdinaryPotential
import SharedConservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialGrowth
open ActivatedPotential ActivatedPotentialResolution
noncomputable section

def boardTotal (g : Game) : Nat :=
  (g.seats.val[0].board.val.map (fun p => credit p.tapped)).sum +
  (g.seats.val[1].board.val.map (fun p => credit p.tapped)).sum

def Growth (g after : Game) : Prop := boardTotal after + g.next_id.val ≤ boardTotal g + after.next_id.val

theorem prior (g after : Game) (same : after.next_id = g.next_id) (credits : Credits g after) : Growth g after := by
  have one := credits 0
  have two := credits 1
  simp at one two
  unfold Growth boardTotal
  rw [same]
  omega

theorem counters (g after : Game) (id : U8) (amount : U16)
    (h : CounterInstruction.ModifiedGame g after amount id) : Credits g after := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := h
  have one := congrArg (List.map (fun x : Permanent × Nat => credit x.1.tapped)) h0
  have two := congrArg (List.map (fun x : Permanent × Nat => credit x.1.tapped)) h1
  simp only [CounterScan.BoardResult,List.map_map,Function.comp_def,CounterScan.view,CounterScan.changed,apply_ite] at one two
  intro i
  fin_cases i <;> simp [CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,one,two]

theorem tokens (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent) (next : U8)
    (ids : next.val = g.next_id.val + amount.val)
    (objects : board.val.map TokenObjects.view = (TokenAllocation.seatAt g player).board.val.map TokenObjects.view ++
      TokenObjects.created g.next_id.val origin definition amount.val) :
    Growth g (TokenObjects.updated g player board next) := by
  have counted := congrArg (fun xs : List (Nat × Permanent) => (xs.map (fun p => credit p.2.tapped)).sum) objects
  have exactCount : (board.val.map (fun p => credit p.tapped)).sum =
      ((TokenAllocation.seatAt g player).board.val.map (fun p => credit p.tapped)).sum + amount.val := by
    simpa [List.map_map,Function.comp_def,TokenObjects.view,TokenObjects.created,TokenAllocation.newborn,show credit false = 1 from rfl] using counted
  clear counted
  cases player <;>
    simp [Growth,boardTotal,TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq,ids] at exactCount ⊢ <;> omega

theorem ordinary (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (effect : SpellInstruction.Effect g spell instr first second failed after) : Growth g after := by
  cases instr with
  | CreateTokens binding definition quantity =>
    cases binding; cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,rfl,ids,objects⟩ := effect
      exact tokens g spell.card definition spell.controller amount board next ids objects
  | Damage source slot quantity =>
    have same := SpellNoAllocation.instruction g after spell (.Damage source slot quantity) first second failed trivial effect
    apply prior g after same
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at effect
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at effect; rw [effect.2]; intro i; rfl
      | some chosen => exact damage g after chosen amount (by simpa only [target] using effect.2)
  | Draw binding quantity =>
    have same := SpellNoAllocation.instruction g after spell (.Draw binding quantity) first second failed trivial effect
    apply prior g after same
    cases binding; cases quantity with
    | Fixed amount => exact draw g after spell amount failed effect
  | Destroy slot =>
    have same := SpellNoAllocation.instruction g after spell (.Destroy slot) first second failed trivial effect
    apply prior g after same
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]; intro i; rfl
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]; intro i; rfl
      | Creature id => exact ActivatedOrdinaryPotential.destroy g after id (by simpa only [target] using effect.2)
  | Modify slot change =>
    have same := SpellNoAllocation.instruction g after spell (.Modify slot change) first second failed trivial effect
    apply prior g after same
    simp only [SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]; intro i; rfl
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]; intro i; rfl
      | Creature id => exact ActivatedOrdinaryPotential.modify g after id change (by simpa only [target] using effect.2)
  | AddCounters slot quantity =>
    have same := SpellNoAllocation.instruction g after spell (.AddCounters slot quantity) first second failed trivial effect
    apply prior g after same
    cases quantity with
    | Fixed amount =>
      simp only [SpellInstruction.Effect] at effect
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at effect; rw [effect.2]; intro i; rfl
      | some chosen =>
        cases chosen with
        | Player player => simp only [target] at effect; rw [effect.2]; intro i; rfl
        | Creature id => exact counters g after id amount (by simpa only [target] using effect.2)

theorem destroyed (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after) :
    Growth g after ∧ SpellAllocation.Retained g after := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  let r := SpellDestroy.update (SpellDestroy.update g 0#usize (by decide) grave0 board0) 1#usize (by decide) grave1 board1
  have plain : SpellDestroy.Destroyed g id r := ⟨grave0,grave1,board0,board1,h0,h1,rfl⟩
  exact ⟨prior g r rfl (ActivatedOrdinaryPotential.destroy g r id plain),SpellAllocation.destroy g r id plain⟩

theorem instruction (g after : Game) (spell : StackSpell) (instr : spells.Instruction)
    (first second failed : Bool) (effect : SharedInstruction.Effect g spell instr first second failed after) :
    Growth g after ∧ SpellAllocation.Retained g after := by
  cases instr with
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]; exact ⟨le_refl _,fun _ => rfl⟩
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]; exact ⟨le_refl _,fun _ => rfl⟩
      | Creature id => exact destroyed g after id (by simpa only [target] using effect.2)
  | Damage _ _ _ | Draw _ _ | Modify _ _ | AddCounters _ _ | CreateTokens _ _ _ =>
    simp only [SharedInstruction.Effect] at effect
    exact ⟨ordinary g after spell _ first second failed effect,SpellAllocation.instruction g after spell _ first second failed effect⟩

theorem trans (g middle after : Game) (one : Growth g middle) (two : Growth middle after) : Growth g after := by
  unfold Growth at *
  omega

theorem executed (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g after spell program first second failed) :
    Growth g after ∧ SpellAllocation.Retained g after := by
  unfold SharedProgram.Executed at effect
  split_ifs at effect
  · obtain ⟨middle,failedHead,head,tail⟩ := effect
    have one := instruction g middle spell program.first first second failedHead head
    cases secondInstruction : program.second with
    | none => simp only [secondInstruction] at tail; rw [tail.1]; exact one
    | some instr =>
      simp only [secondInstruction] at tail
      obtain ⟨failedNext,next,_⟩ := tail
      have two := instruction middle after spell instr first second failedNext next
      exact ⟨trans g middle after one.1 two.1,fun i => (two.2 i).trans (one.2 i)⟩
  · rw [effect.1]; exact ⟨le_refl _,fun _ => rfl⟩

#print axioms instruction
#print axioms executed
end
end SharedPotentialGrowth
