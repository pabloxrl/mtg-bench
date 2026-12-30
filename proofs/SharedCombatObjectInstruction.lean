import SharedCombatObjectFrames
import SharedInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatObjectInstruction

theorem nonallocating (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (domain : SpellNoAllocation.Instruction instruction)
    (effect : SpellInstruction.Effect g spell instruction first second failed after) :
    SharedCombatMembership.Retained g after ∧ g.next_id.val ≤ after.next_id.val := by
  have keys := SharedCombatObjectFrames.instruction g after spell instruction first second failed domain effect
  have next := SpellNoAllocation.instruction g after spell instruction first second failed domain effect
  exact ⟨SharedCombatObjectFrames.continuity g after keys,by rw [next]⟩

theorem destroyed (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after) :
    SharedCombatMembership.Retained g after ∧ g.next_id.val ≤ after.next_id.val := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  refine ⟨SharedCombatContinuity.sublists g _ ?_,le_refl _⟩
  have sub0 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[0].board.val)).map SharedCombatContinuity.key
  have sub1 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[1].board.val)).map SharedCombatContinuity.key
  intro i
  fin_cases i
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,SpellDestroy.retained] using sub0
  · simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h1.2,SpellDestroy.retained] using sub1

/-- Every shared instruction preserves fresh object identity; token allocation
uses a fresh global interval and destruction retains captured snapshots. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    : SharedCombatMembership.Retained g after ∧ g.next_id.val ≤ after.next_id.val := by
  cases instruction with
  | Damage source slot quantity => exact nonallocating g after spell (.Damage source slot quantity) first second failed (by trivial) effect
  | Draw binding quantity => exact nonallocating g after spell (.Draw binding quantity) first second failed (by trivial) effect
  | Modify slot change => exact nonallocating g after spell (.Modify slot change) first second failed (by trivial) effect
  | AddCounters slot quantity => exact nonallocating g after spell (.AddCounters slot quantity) first second failed (by trivial) effect
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using ⟨SharedCombatContinuity.unchanged g,le_refl g.next_id.val⟩
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using ⟨SharedCombatContinuity.unchanged g,le_refl g.next_id.val⟩
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact destroyed g after id hit
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      rw [result]
      exact ⟨SharedCombatContinuity.allocated g spell.card definition spell.controller amount board next objects,by change g.next_id.val ≤ next.val; omega⟩


#print axioms instruction
end SharedCombatObjectInstruction
