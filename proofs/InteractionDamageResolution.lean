import InteractionResolution
import InteractionTargets
import TriggerLegacyDeaths

open Aeneas Aeneas.Std mtg_engine

namespace InteractionDamageResolution
open OpeningTransition OpeningActions

/-- The selected damage instructions run in order, without intervening SBAs. -/
def effects (g : Game) (targets : Targets) (first second : U16) : Result Game :=
  match targets with
  | .None => .ok g
  | .One a => Game.damage_target g a first
  | .Two a b => do
    let next ← Game.damage_target g a first
    Game.damage_target next b second

/-- The selected real damage cards execute the shared typed instruction. The
    compatibility encoding preserves the established ordered damage semantics. -/
theorem instructions (g : Game) (spell : StackSpell) (first second : U16) :
    (Targets.read_discriminant.match_1 (fun _ => Result Game) spell.targets
      (fun _ => .ok g)
      (fun _ => do
        let (_,after) ← spells.Game.execute_instruction g spell
          (.Damage .ThisSpell .First (.Fixed first)) true false
        .ok after)
      (fun _ _ => do
        let (_,after) ← spells.Game.execute_instruction g spell
          (.Damage .ThisSpell .First (.Fixed first)) true true
        let (_,last) ← spells.Game.execute_instruction after spell
          (.Damage .ThisSpell .Second (.Fixed second)) true true
        .ok last)) = effects g spell.targets first second := by
  cases ht : spell.targets <;>
    simp [spells.Game.execute_instruction,spells.TargetSlot.select,spells.Quantity.value,ht,effects]


theorem all_illegal (g : Game) (a b : Target) (first second : U16)
    (ha : Game.target_legal g a = .ok false)
    (hb : Game.target_legal g b = .ok false) :
    effects g (.Two a b) first second = .ok g := by
  simp [effects, InteractionTargets.illegal_target_unchanged g a first ha,
    InteractionTargets.illegal_target_unchanged g b second hb]

theorem first_illegal (g : Game) (a b : Target) (first second : U16)
    (ha : Game.target_legal g a = .ok false) :
    effects g (.Two a b) first second = Game.damage_target g b second := by
  simp [effects, InteractionTargets.illegal_target_unchanged g a first ha]

theorem second_illegal (g next : Game) (a b : Target) (first second : U16)
    (ha : Game.damage_target g a first = .ok next)
    (hb : Game.target_legal next b = .ok false) :
    effects g (.Two a b) first second = .ok next := by
  simp [effects, ha, InteractionTargets.illegal_target_unchanged next b second hb]

/-- Life-based SBAs after the entire spell: simultaneous loss is a draw. -/
def finish (g : Game) : Game :=
  if g.seats[0].life = 0#u16 then
    {g with outcome := some ⟨if g.seats[1].life = 0#u16 then none else some .Two, .Life⟩}
  else if g.seats[1].life = 0#u16 then
    {g with outcome := some ⟨some .One, .Life⟩}
  else g

/-- Exact composition of the extracted spell resolver. Effect, lethal-removal
    and combat-pruning contracts are explicit premises, not reachability claims. -/
theorem damage_resolves (g after : Game) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (hc : spell.card.val < 37)
    (hab : (Mana.facts spell.card).ability = .Damage first second)
    (he : effects g spell.targets first second = .ok after)
    (hg : (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.length < Usize.max)
    (grave : alloc.vec.Vec cards.Card)
    (hgrave : grave.val = (TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller)).graveyard.val ++ [spell.card])
    (boards : ∀ i : Fin 2, after.seats[i.val].board.length ≤ 40)
    (cards : ∀ i : Fin 2, ∀ p ∈ after.seats[i.val].board.val, p.card.val < 52)
    (ids : ∀ i : Fin 2, ∀ p ∈ after.seats[i.val].board.val, p.id.val < 80)
    (toughness : ∀ i : Fin 2, ∀ p ∈ after.seats[i.val].board.val,
      ∃ toughness, Permanent.lethal_toughness p = .ok toughness)
    (cleared0 cleared1 : Seat) (pruned : Game)
    (hpost :
      let seated := after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave}
      let zero := Array.repeat 240#usize false
      let both := (seated.set 0#usize cleared0).set 1#usize cleared1
      Seat.remove_lethal seated.val[0] zero = .ok cleared0 ∧
        Seat.remove_lethal (seated.set 0#usize cleared0).val[1] zero = .ok cleared1 ∧
        Game.surviving_combat {after with seats := both} = .ok pruned) :
    Game.resolve_spell g spell ⦃ r => r = finish pruned ⦄ := by
  unfold Game.resolve_spell
  simp only [ordinary]
  rw [player_index_exact, InteractionCasting.catalog_facts spell.card (by omega)]
  simp only [bind_ok, hab]
  rw [instructions g spell first second]
  change (do
    let after ← effects g spell.targets first second
    _) ⦃ r => r = finish pruned ⦄
  rw [he]
  simp only [bind_ok]
  have ha := actor_index_bound spell.controller
  step as ⟨seat, back, hs, hback⟩
  have hseat : seat = TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) := by
    cases hp : spell.controller <;> simpa [actorIndex, TwoDeck.atPlayer, TwoDeck.player, hp] using hs
  rw [hseat]
  step as ⟨actual, hactual⟩
  have hsame : actual = grave := (alloc.vec.Vec.eq_iff _ _).mpr (hactual.trans hgrave.symm)
  simp only [hsame, hback]
  have sameBoard (i : Fin 2) :
      (after.seats.set (actorIndex spell.controller)
        {TwoDeck.atPlayer after.seats (TwoDeck.player spell.controller) with graveyard := grave})[i.val].board =
        after.seats[i.val].board := by
    fin_cases i <;> cases controller : spell.controller <;>
      simp [actorIndex, TwoDeck.atPlayer, TwoDeck.player, controller, Array.set_val_eq]
  rw [TriggerLegacyDeaths.removal_eq _ _
    (fun i => by simpa only [sameBoard] using boards i)
    (fun i => by simpa only [sameBoard] using cards i)
    (fun i => by simpa only [sameBoard] using ids i)
    (fun i => by simpa only [sameBoard] using toughness i)]
  obtain ⟨h0, h1, hp⟩ := hpost
  simp only [h0, h1, bind_ok]
  rw [hp]
  simp only [bind_ok]
  step as ⟨s0, hs0⟩
  rw [hs0]
  by_cases h0z : pruned.seats.val[0].life = 0#u16
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp [h0z, h1z, finish]
  · simp only [h0z, ↓reduceIte]
    step as ⟨s1, hs1⟩
    rw [hs1]
    by_cases h1z : pruned.seats.val[1].life = 0#u16 <;>
      simp [h0z, h1z, finish]

#print axioms instructions
#print axioms damage_resolves
end InteractionDamageResolution
