import SharedBoardRegistry
import TokenOriginFrames
import SharedSourcePrograms

open Aeneas Aeneas.Std mtg_engine
namespace TokenOrigin

open TokenOriginFrames

theorem nonallocating (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (domain : SpellNoAllocation.Instruction instruction)
    (effect : SpellInstruction.Effect g spell instruction first second failed after)
    (before : Valid g) : Valid after :=
  retained g after before (TokenOriginFrames.instruction g after spell instruction first second failed domain effect)

theorem destroyed (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after)
    (before : Valid g) : Valid after := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  intro i p member
  fin_cases i
  · simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,SpellDestroy.retained] at member
    exact before 0 p member.1
  · simp [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h1.2,SpellDestroy.retained] at member
    exact before 1 p member.1

/-- Token origin handles stay registered independently of physical inventory;
the allocating source carries the origin even after it has disappeared. -/
theorem allocated (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent) (next : U8)
    (before : Valid g) (originKey : TwoDeck.trample origin.val = false)
    (objects : board.val.map TokenObjects.view = (TokenAllocation.seatAt g player).board.val.map TokenObjects.view ++
      TokenObjects.created g.next_id.val origin definition amount.val) :
    Valid (TokenObjects.updated g player board next) := by
  have old : ∀ p ∈ (TokenAllocation.seatAt g player).board.val, key p = true := by
    cases player
    · exact before 0
    · exact before 1
  have added : ∀ p ∈ board.val, key p = true := by
    intro p member
    have present : TokenObjects.view p ∈ board.val.map TokenObjects.view := List.mem_map.mpr ⟨p,member,rfl⟩
    rw [objects] at present
    rcases List.mem_append.mp present with prior | token
    · obtain ⟨q,hq,same⟩ := List.mem_map.mp prior
      have equal := TokenObjects.view_injective same
      subst p
      exact old q hq
    · obtain ⟨n,_,same⟩ := List.mem_map.mp token
      have fields := congrArg (fun entry : Nat × Permanent => key entry.2) same
      simpa [key,TokenObjects.view,TokenAllocation.newborn,originKey] using fields.symm
  intro i
  fin_cases i <;> cases player <;>
    simp [TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq]
  all_goals first | exact added | exact before 0 | exact before 1

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (before : Valid g) (origin : TwoDeck.trample spell.card.val = false) : Valid after := by
  cases instruction with
  | Damage source slot quantity => exact nonallocating g after spell (.Damage source slot quantity) first second failed (by trivial) effect before
  | Draw binding quantity => exact nonallocating g after spell (.Draw binding quantity) first second failed (by trivial) effect before
  | Modify slot change => exact nonallocating g after spell (.Modify slot change) first second failed (by trivial) effect before
  | AddCounters slot quantity => exact nonallocating g after spell (.AddCounters slot quantity) first second failed (by trivial) effect before
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using before
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using before
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact destroyed g after id hit before
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      rw [result]
      exact allocated g spell.card definition spell.controller amount board next before origin objects


#print axioms instruction
#print axioms allocated
end TokenOrigin
