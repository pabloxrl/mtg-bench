import SharedInstruction
import SharedTokenIdentity

open Aeneas Aeneas.Std mtg_engine
namespace SharedIdentity

/-- Existing nonallocating effects retain object keys even when sources vanish. -/
theorem nonallocating (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (domain : SpellNoAllocation.Instruction instruction)
    (effect : SpellInstruction.Effect g spell instruction first second failed after)
    (fresh : InteractionIdentity.Fresh g) : InteractionIdentity.Fresh after := by
  have retained := SpellObjects.instruction g after spell instruction first second failed domain effect
  have next := SpellNoAllocation.instruction g after spell instruction first second failed domain effect
  apply InteractionIdentity.retained g after fresh next
  have sub := (retained 0).append (retained 1)
  simpa [InteractionIdentity.ids,SpellObjects.key,List.map_append,List.map_map,Function.comp_def]
    using sub.map Prod.fst

theorem destroyed (g after : Game) (id : U8) (effect : SharedDestroy.Destroyed g id after)
    (fresh : InteractionIdentity.Fresh g) : InteractionIdentity.Fresh after := by
  obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,pending,rfl⟩ := effect
  have sub0 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[0].board.val)).map (fun p => p.id.val)
  have sub1 := (List.filter_sublist (p := fun p : Permanent => !(p.id == id)) (l := g.seats.val[1].board.val)).map (fun p => p.id.val)
  refine InteractionIdentity.retained g _ fresh ?_ ?_
  · rfl
  simpa [InteractionIdentity.ids,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,
    h0.2,h1.2,SpellDestroy.retained] using sub0.append sub1

/-- Every shared instruction preserves fresh object identity; token allocation
uses a fresh global interval and destruction retains captured snapshots. -/
theorem instruction (g after : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool)
    (effect : SharedInstruction.Effect g spell instruction first second failed after)
    (fresh : InteractionIdentity.Fresh g) : InteractionIdentity.Fresh after := by
  cases instruction with
  | Damage source slot quantity => exact nonallocating g after spell (.Damage source slot quantity) first second failed (by trivial) effect fresh
  | Draw binding quantity => exact nonallocating g after spell (.Draw binding quantity) first second failed (by trivial) effect fresh
  | Modify slot change => exact nonallocating g after spell (.Modify slot change) first second failed (by trivial) effect fresh
  | AddCounters slot quantity => exact nonallocating g after spell (.AddCounters slot quantity) first second failed (by trivial) effect fresh
  | Destroy slot =>
    simp only [SharedInstruction.Effect] at effect
    cases choice : SpellInstruction.selected spell slot first second with
    | none =>
      have same : after = g := by simpa only [choice] using effect.2
      simpa only [same] using fresh
    | some target =>
      cases target with
      | Player player =>
        have same : after = g := by simpa only [choice] using effect.2
        simpa only [same] using fresh
      | Creature id =>
        have hit : SharedDestroy.Destroyed g id after := by simpa only [choice] using effect.2
        exact destroyed g after id hit fresh
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      obtain ⟨_,board,next,result,advanced,objects⟩ := effect
      rw [result]
      exact SharedTokenIdentity.preserves g spell.card definition spell.controller amount board next fresh advanced objects

#print axioms instruction
end SharedIdentity
