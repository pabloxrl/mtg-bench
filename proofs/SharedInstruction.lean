import SpellInstruction
import SharedDamage
import SharedDestroy
import SharedModify

open Aeneas Aeneas.Std mtg_engine
namespace SharedInstruction
open SpellInstruction (enabled selected)

def Effect (g : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second failed : Bool) (after : Game) : Prop :=
  match instruction with
  | .Destroy slot => failed = false ∧
      match selected spell slot first second with
      | some (.Creature id) => SharedDestroy.Destroyed g id after
      | _ => after = g
  | other => SpellInstruction.Effect g spell other first second failed after

/-- Expanded instruction domains use the shared typed effects and 240-object
identity budget; actual destruction includes event capture. -/
def Ready (g : Game) (spell : StackSpell) : spells.Instruction → Prop
  | .Damage _ _ (.Fixed amount) => SharedTargets.Ready g ∧
      ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + amount.val ≤ 65535
  | .Draw _ _ =>
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 40 ∧
      (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).hand.length +
        (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).library.length ≤ 80
  | .Destroy _ => (∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240) ∧
      (∀ i : Fin 2, g.seats.val[i.val].graveyard.length ≤ 40) ∧
      (∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60) ∧
      g.triggers.pending.length + g.seats.val[0].board.length + g.seats.val[1].board.length < Usize.max
  | .Modify _ change => (∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240) ∧
      (∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, SpellModify.Safe change p)
  | .AddCounters _ (.Fixed amount) =>
      ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, CounterScan.Safe amount p
  | .CreateTokens _ _ (.Fixed amount) => g.next_id.val + amount.val ≤ 240 ∧
      (TokenAllocation.seatAt g spell.controller).board.length + amount.val ≤ Usize.max

@[step] theorem execute (g : Game) (spell : StackSpell) (instruction : spells.Instruction)
    (first second : Bool) (h : Ready g spell instruction) :
    spells.Game.execute_instruction g spell instruction first second ⦃ r =>
      Effect g spell instruction first second r.1 r.2 ⦄ := by
  cases instruction with
  | Draw binding quantity =>
    cases binding
    cases quantity with
    | Fixed amount => exact SpellDraw.instruction g spell amount first second h.1 h.2
  | Damage source slot quantity =>
    cases quantity with
    | Fixed amount =>
      cases hv : enabled slot first second with
      | false =>
        rw [SpellDamage.illegal_instruction g spell slot source amount first second hv]
        simp [Effect,SpellInstruction.Effect,selected,hv]
      | true =>
        cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
        | none =>
          rw [SpellDamage.absent_instruction g spell slot source amount first second ht]
          simp [Effect,SpellInstruction.Effect,selected,hv,ht]
        | some target =>
          step with SharedDamage.catalog_instruction g spell slot source amount first second target hv ht h.1 h.2
            as ⟨after,hfailed,he⟩
          simpa [Effect,SpellInstruction.Effect,selected,hv,ht,hfailed] using he
  | Destroy slot =>
    cases hv : enabled slot first second with
    | false =>
      rw [SpellDestroy.illegal_instruction g spell slot first second hv]
      simp [Effect,SpellInstruction.Effect,selected,hv]
    | true =>
      cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
      | none =>
        rw [SpellDestroy.absent_instruction g spell slot first second ht]
        simp [Effect,SpellInstruction.Effect,selected,hv,ht]
      | some target =>
        cases target with
        | Player player =>
          cases slot <;>
            simp_all [spells.Game.execute_instruction,Effect,SpellInstruction.Effect,selected,enabled,
              SpellCharacteristics.target_slot_refines]
        | Creature id =>
          step with SharedDestroy.instruction g spell slot first second id hv ht h.1 h.2.1 h.2.2.1 h.2.2.2
            as ⟨after,hfailed,he⟩
          simpa [Effect,SpellInstruction.Effect,selected,hv,ht,hfailed] using he
  | Modify slot change =>
    cases hv : enabled slot first second with
    | false =>
      rw [SpellModify.illegal_instruction g spell slot change first second hv]
      simp [Effect,SpellInstruction.Effect,selected,hv]
    | true =>
      cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
      | none =>
        rw [SpellModify.absent_instruction g spell slot change first second ht]
        simp [Effect,SpellInstruction.Effect,selected,hv,ht]
      | some target =>
        cases target with
        | Player player =>
          cases slot <;>
            simp_all [spells.Game.execute_instruction,Effect,SpellInstruction.Effect,selected,enabled,
              SpellCharacteristics.target_slot_refines]
        | Creature id =>
          step with SharedModify.instruction g spell slot change first second id hv ht h.1
            (fun i p hp _ => h.2 i p hp) as ⟨after,hfailed,he⟩
          simpa [Effect,SpellInstruction.Effect,selected,hv,ht,hfailed] using he
  | CreateTokens binding definition quantity =>
    cases binding
    cases quantity with
    | Fixed amount =>
      simp only [spells.Game.execute_instruction, spells.PlayerBinding.resolve, bind_ok]
      step with TokenObjects.exact_objects g spell.card definition spell.controller amount h.1 h.2
        as ⟨after,board,next,result,advanced,objects⟩
      exact ⟨rfl,board,next,result,advanced,objects⟩
  | AddCounters slot quantity =>
    cases quantity with
    | Fixed amount =>
      cases hv : enabled slot first second with
      | false =>
        rw [CounterInstruction.illegal_instruction g spell slot amount first second hv]
        simp [Effect,SpellInstruction.Effect,selected,hv]
      | true =>
        cases ht : SpellCharacteristics.selectedTarget slot spell.targets with
        | none =>
          cases slot <;> simp_all [spells.Game.execute_instruction, Effect, SpellInstruction.Effect, selected, enabled,
            SpellCharacteristics.target_slot_refines]
        | some target =>
          cases target with
          | Player player =>
            cases slot <;> simp_all [spells.Game.execute_instruction, Effect, SpellInstruction.Effect, selected, enabled,
              SpellCharacteristics.target_slot_refines]
          | Creature id =>
            step with CounterInstruction.instruction g spell slot amount first second id hv ht
              (fun i p hp _ => h i p hp) as ⟨after,failed,effect⟩
            simpa [Effect,SpellInstruction.Effect,selected,hv,ht,failed] using effect

#print axioms execute
end SharedInstruction
