import SharedBoardRegistry
import SharedLandFrames
import SharedLandDamage
import SharedSourcePrograms

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandInstruction

open SharedLandFrames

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
    (before : Valid g)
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
      simpa [key,TokenObjects.view,TokenAllocation.newborn,SharedStable.land] using fields.symm
  intro i
  fin_cases i <;> cases player <;>
    simp [TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,Array.set_val_eq]
  all_goals first | exact added | exact before 0 | exact before 1

theorem valid_iff (g : Game) : Valid g ↔ SharedStable.LandsZero g := by
  constructor
  · intro before i p member land
    have bound := before i p member
    simpa [key,land] using bound
  · intro before i p member
    by_cases land : SharedStable.land p = true
    · simp [key,land,before i p member land]
    · have value : SharedStable.land p = false := Bool.eq_false_iff.mpr land
      simp [key,value]

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) (before : Valid g)
    (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) : Valid after := by
  have zeros := (valid_iff g).mp before
  have flat : SharedLandDamage.Lands g := by
    intro p member
    rcases List.mem_append.mp member with zero | one
    · exact zeros 0 p zero
    · exact zeros 1 p one
  have cards : ∀ p ∈ SharedLandDamage.board g, p.card.val < 60 := by
    intro p member
    rcases List.mem_append.mp member with zero | one
    · exact registered 0 p zero
    · exact registered 1 p one
  have result := SharedLandDamage.one effect fresh.unique cards flat
  apply (valid_iff after).mpr
  intro i p member
  fin_cases i
  · exact result p (List.mem_append_left _ member)
  · exact result p (List.mem_append_right _ member)

theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (before : Valid g) (fresh : InteractionIdentity.Fresh g) (registered : SharedBoardRegistry.Registered g) : Valid after := by
  cases instruction with
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at effect; rw [effect.2]; exact before
      | some chosen => exact damage g after chosen amount (by simpa only [target] using effect.2) before fresh registered
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact retained g after before (draw g after spell amount failed effect)
  | Modify slot change =>
    simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]; exact before
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]; exact before
      | Creature id => exact retained g after before (modify g after id change (by simpa only [target] using effect.2))
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      simp only [SharedInstruction.Effect,SpellInstruction.Effect] at effect
      cases target : SpellInstruction.selected spell slot first second with
      | none => simp only [target] at effect; rw [effect.2]; exact before
      | some chosen =>
        cases chosen with
        | Player player => simp only [target] at effect; rw [effect.2]; exact before
        | Creature id => exact retained g after before (counters g after id amount (by simpa only [target] using effect.2))
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases target : SpellInstruction.selected spell slot first second with
    | none => simp only [target] at effect; rw [effect.2]; exact before
    | some chosen =>
      cases chosen with
      | Player player => simp only [target] at effect; rw [effect.2]; exact before
      | Creature id => exact destroyed g after id (by simpa only [target] using effect.2) before
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      rw [result]
      exact allocated g spell.card definition spell.controller amount board next before objects

#print axioms instruction
end SharedLandInstruction
