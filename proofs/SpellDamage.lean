import SpellCharacteristics
import SpellTargets
import InteractionEffects

open Aeneas Aeneas.Std mtg_engine
namespace SpellDamage

/-- The typed instruction applies its quantity to the selected target through
    the actual shared damage operation and preserves the remaining budget. -/
@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (source : spells.SourceBinding) (amount : U16) (first second : Bool) (target : Target)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (selected : SpellCharacteristics.selectedTarget slot spell.targets = some target)
    (remaining : Nat) (hd : InteractionEffects.Ready g (amount.val + remaining)) :
    spells.Game.execute_instruction g spell (.Damage source slot (.Fixed amount)) first second ⦃ r =>
      r.1 = false ∧ InteractionCreatureTargets.Effect g target amount r.2 ∧
        InteractionEffects.Ready r.2 remaining ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,selected,SpellCharacteristics.quantity_refines]
  all_goals
    step with InteractionEffects.damage_ready g target amount remaining hd as ⟨after,he,hr⟩
    exact ⟨he,hr⟩

@[simp] theorem illegal_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (source : spells.SourceBinding) (amount : U16) (first second : Bool)
    (invalid : (match slot with | .First => first | .Second => second) = false) :
    spells.Game.execute_instruction g spell (.Damage source slot (.Fixed amount)) first second = .ok (false,g) := by
  cases slot <;> simp [spells.Game.execute_instruction,invalid]

@[simp] theorem absent_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (source : spells.SourceBinding) (amount : U16) (first second : Bool)
    (selected : SpellCharacteristics.selectedTarget slot spell.targets = none) :
    spells.Game.execute_instruction g spell (.Damage source slot (.Fixed amount)) first second = .ok (false,g) := by
  cases slot <;> cases first <;> cases second <;>
    simp [spells.Game.execute_instruction,SpellCharacteristics.target_slot_refines,selected]

/-- Damage semantics for all registered battlefield definitions, including the
    additional basic land. Damage marks objects; it does not destroy them. -/
def Effect (g : Game) (target : Target) (amount : U16) (r : Game) : Prop :=
  match target with
  | .Player p => ∃ life,
      life.val = (TwoDeck.atPlayer g.seats (TwoDeck.player p)).life.val - amount.val ∧
      r = {g with seats := g.seats.set (match p with | .One => 0#usize | .Two => 1#usize) {TwoDeck.atPlayer g.seats (TwoDeck.player p) with life := life}}
  | .Creature id =>
      if SpellTargets.legal g .AnyTarget target then
        ∃ s0 s1, r = {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} ∧
          InteractionCreatureTargets.SeatEffect g.seats[0] s0 id amount ∧
          InteractionCreatureTargets.SeatEffect g.seats[1] s1 id amount
      else r = g

@[step] theorem damage (g : Game) (target : Target) (amount : U16)
    (h : SpellTargets.Ready g)
    (ha : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + amount.val ≤ 65535) :
    Game.damage_target g target amount ⦃ r => Effect g target amount r ⦄ := by
  cases target with
  | Player p => exact InteractionTargets.player_damage g p amount
  | Creature id =>
    unfold Game.damage_target
    step with SpellTargets.damage_target_refines g (.Creature id) h as ⟨valid,hvalid⟩
    subst valid
    split_ifs with legal
    · step with InteractionCreatureTargets.both_seats g amount id h.bound
        (fun i p hp => by have := h.cards i p hp; omega)
        (fun i p hp _ => ha i p hp) as ⟨r,s0,s1,hr,h0,h1⟩
      simp only [Effect,legal,↓reduceIte]
      exact ⟨s0,s1,hr,h0,h1⟩
    · simp [Effect,legal]

@[step] theorem catalog_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (source : spells.SourceBinding) (amount : U16) (first second : Bool) (target : Target)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (selected : SpellCharacteristics.selectedTarget slot spell.targets = some target)
    (h : SpellTargets.Ready g)
    (ha : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + amount.val ≤ 65535) :
    spells.Game.execute_instruction g spell (.Damage source slot (.Fixed amount)) first second ⦃ r =>
      r.1 = false ∧ Effect g target amount r.2 ⦄ := by
  cases slot <;>
    simp only [spells.Game.execute_instruction,valid,bind_ok,↓reduceIte,
      SpellCharacteristics.target_slot_refines,selected,SpellCharacteristics.quantity_refines]
  all_goals
    step with damage g target amount h ha as ⟨after,he⟩
    exact he

#print axioms damage
#print axioms catalog_instruction
#print axioms instruction
#print axioms illegal_instruction
#print axioms absent_instruction
end SpellDamage
