import SharedCreatureDamage
import SharedTargets
import SpellDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamage
open InteractionCreatureTargets (SeatEffect)
open InteractionCreatureDamage (fields)
open SpellDamage

@[step] theorem second_seat (g : Game) (amount : U16) (id : U8)
    (hb : g.seats[1].board.length ≤ 240)
    (catalog : ∀ p ∈ g.seats[1].board.val, p.card.val < 60)
    (hadd : ∀ p ∈ g.seats[1].board.val, p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target_loop0 g amount id 1#usize ⦃ r =>
      ∃ s, r = {g with seats := g.seats.set 1#usize s} ∧ SeatEffect g.seats[1] s id amount ⦄ := by
  unfold Game.damage_target_loop0
  unfold loop
  simp only [Game.damage_target_loop0.body, show 1#usize < 2#usize by decide, ↓reduceIte]
  step with SharedCreatureDamage.scan g amount id 1#usize (by decide) g.seats[1] rfl hb catalog hadd
    as ⟨result, s, hr, hl, hh, hlib, hg, hboard⟩
  simp only [hr, fields]
  step as ⟨next, hnext⟩
  have hn : next = 2#usize := by scalar_tac
  subst next
  unfold loop
  simp only [Game.damage_target_loop0.body, show ¬ (2#usize < 2#usize) by decide, ↓reduceIte, bind_ok, WP.spec_ok]
  exact ⟨s, rfl, hl, hh, hlib, hg, hboard⟩

/-- Actual creature damage scans both seats exactly once, including all
    duplicate matches if malformed identities were supplied. Uniqueness is
    a separate reachable-state condition, not silently assumed here. -/
@[step] theorem both_seats (g : Game) (amount : U16) (id : U8)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (catalog : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (hadd : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      p.id = id → p.damage.val + amount.val ≤ 65535) :
    Game.damage_target_loop0 g amount id 0#usize ⦃ r =>
      ∃ s0 s1, r = {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} ∧
        SeatEffect g.seats[0] s0 id amount ∧ SeatEffect g.seats[1] s1 id amount ⦄ := by
  unfold Game.damage_target_loop0
  unfold loop
  simp only [Game.damage_target_loop0.body, show 0#usize < 2#usize by decide, ↓reduceIte]
  step with SharedCreatureDamage.scan g amount id 0#usize (by decide) g.seats[0] rfl (hb 0) (catalog 0) (hadd 0)
    as ⟨result, s0, hr, hl, hh, hlib, hg, hboard⟩
  simp only [hr, fields]
  step as ⟨next, hnext⟩
  have hn : next = 1#usize := by scalar_tac
  subst next
  change Game.damage_target_loop0 {g with seats := g.seats.set 0#usize s0} amount id 1#usize ⦃ r => _ ⦄
  step with second_seat {g with seats := g.seats.set 0#usize s0} amount id
    (by simpa [Array.set_val_eq] using hb 1)
    (by simpa [Array.set_val_eq] using catalog 1)
    (by simpa [Array.set_val_eq] using hadd 1) as ⟨r, s1, he, hseat⟩
  refine ⟨s0, s1, he, ⟨hl, hh, hlib, hg, hboard⟩, ?_⟩
  simpa [Array.set_val_eq] using hseat

/-- Legal creature-target damage is the checked two-seat scan. -/
@[step] theorem damage (g : Game) (target : Target) (amount : U16)
    (h : SharedTargets.Ready g)
    (ha : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.damage.val + amount.val ≤ 65535) :
    Game.damage_target g target amount ⦃ r => Effect g target amount r ⦄ := by
  cases target with
  | Player p => exact InteractionTargets.player_damage g p amount
  | Creature id =>
    unfold Game.damage_target
    step with SharedTargets.damage_target_refines g (.Creature id) h as ⟨valid,hvalid⟩
    subst valid
    split_ifs with legal
    · step with both_seats g amount id h.bound
        (fun i p hp => by have := h.cards i p hp; omega)
        (fun i p hp _ => ha i p hp) as ⟨r,s0,s1,hr,h0,h1⟩
      simp only [Effect,legal,↓reduceIte]
      exact ⟨s0,s1,hr,h0,h1⟩
    · simp [Effect,legal]

@[step] theorem catalog_instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (source : spells.SourceBinding) (amount : U16) (first second : Bool) (target : Target)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (selected : SpellCharacteristics.selectedTarget slot spell.targets = some target)
    (h : SharedTargets.Ready g)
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
end SharedDamage
