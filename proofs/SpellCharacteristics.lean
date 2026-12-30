import generated.MtgEngine
import CounterCharacteristics

open Aeneas Aeneas.Std mtg_engine

namespace SpellCharacteristics

/-- The selected layer-6 subset only adds abilities. -/
def grants (a b : keywords.Keywords) : keywords.Keywords :=
  { flying := a.flying || b.flying, reach := a.reach || b.reach,
    vigilance := a.vigilance || b.vigilance, haste := a.haste || b.haste,
    first_strike := a.first_strike || b.first_strike,
    double_strike := a.double_strike || b.double_strike,
    trample := a.trample || b.trample, deathtouch := a.deathtouch || b.deathtouch,
    lifelink := a.lifelink || b.lifelink }

@[simp] theorem union_refines (a b : keywords.Keywords) :
    spells.union a b = .ok (grants a b) := by
  unfold spells.union grants
  split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem grants_commute (a b : keywords.Keywords) : grants a b = grants b a := by
  simp [grants, Bool.or_comm]

theorem grants_associate (a b c : keywords.Keywords) :
    grants (grants a b) c = grants a (grants b c) := by
  simp [grants, Bool.or_assoc]

theorem grants_idempotent (a : keywords.Keywords) : grants a a = a := by
  cases a
  simp [grants]

/-- Quantities retain the exact registry parameter. -/
@[simp] theorem quantity_refines (n : U16) :
    spells.Quantity.value (.Fixed n) = .ok n := rfl

/-- Slot lookup never invents a target for an absent choice. -/
def selectedTarget (slot : spells.TargetSlot) (targets : Targets) : Option Target :=
  match slot, targets with
  | .First, .One a | .First, .Two a _ => some a
  | .Second, .Two _ b => some b
  | _, _ => none

@[simp] theorem target_slot_refines (slot : spells.TargetSlot) (targets : Targets) :
    spells.TargetSlot.select slot targets = .ok (selectedTarget slot targets) := by
  cases slot <;> cases targets <;> rfl

@[simp] theorem controller_refines (b : spells.PlayerBinding) (p : Player) :
    spells.PlayerBinding.resolve b p = .ok p := rfl

/-- Additive layer-7c changes preserve their mathematical sum whenever the
    composition budget fits the actual signed runtime representation. -/
@[step] theorem modification_refines (t : spells.Temporary) (m : spells.Modification)
    (hp : -32768 ≤ t.power.val + m.power.val ∧ t.power.val + m.power.val ≤ 32767)
    (ht : -32768 ≤ t.toughness.val + m.toughness.val ∧ t.toughness.val + m.toughness.val ≤ 32767) :
    spells.Temporary.apply t m ⦃ r =>
      r.power.val = t.power.val + m.power.val ∧
      r.toughness.val = t.toughness.val + m.toughness.val ∧
      r.grants = grants t.grants m.grant ⦄ := by
  unfold spells.Temporary.apply
  step
  step
  simp_all [union_refines]

@[simp] theorem player_filter_refines (f : spells.TargetFilter) :
    spells.TargetFilter.accepts_player f =
      .ok (match f with | .AnyTarget => true | .Creature _ => false) := by
  cases f <;> rfl

/-- The selected filter reads current characteristics supplied at resolution. -/
def creatureAllowed (f : spells.TargetFilter) (color : cards.Color)
    (tapped : Bool) (k : keywords.Keywords) : Bool :=
  match f with
  | .AnyTarget | .Creature .Any => true
  | .Creature .Flying => k.flying
  | .Creature .Tapped => tapped
  | .Creature (.NonColor excluded) =>
    match color, excluded with
    | .Green, .Green | .White, .White | .Red, .Red | .Blue, .Blue => false
    | _, _ => true

theorem creature_filter_refines (f : spells.TargetFilter) (color : cards.Color)
    (tapped : Bool) (k : keywords.Keywords) :
    spells.TargetFilter.accepts_creature f color tapped k =
      .ok (creatureAllowed f color tapped k) := by
  cases f with
  | AnyTarget => rfl
  | Creature f =>
    cases f with
    | Any => rfl
    | Flying => rfl
    | Tapped => rfl
    | NonColor excluded =>
      cases color <;> cases excluded <;>
        simp [spells.TargetFilter.accepts_creature, creatureAllowed,
          core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          cards.Color.Insts.CoreCmpPartialEqColor.eq, cards.Color.read_discriminant]

/-- Effective abilities combine the immutable definition with this object's grants. -/
@[simp] theorem permanent_keywords_refines (p : Permanent) (base : keywords.Keywords)
    (hbase : cards.Card.keywords p.card = .ok base) (physical : p.token = none) :
    Permanent.keywords p = .ok (grants base p.temporary.grants) := by
  simp [Permanent.keywords, physical, hbase, union_refines]

/-- Signed effective toughness is exact under the composition's arithmetic budget. -/
@[step] theorem toughness_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.toughness.val ≤ 32767)
    (hc : p.plus_one_counters.val ≤ 32767)
    (ht : -32768 ≤ (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ∧
      (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.toughness p ⦃ r =>
      r.val = (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ⦄ := by
  apply CounterCharacteristics.toughness p base (by simp [Permanent.printed_toughness, physical, hf]) hb hc ?_ ht
  scalar_tac

/-- The state-based lethal threshold clamps nonpositive toughness to zero. -/
@[step] theorem lethal_toughness_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.toughness.val ≤ 32767)
    (hc : p.plus_one_counters.val ≤ 32767)
    (ht : -32768 ≤ (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ∧
      (base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.lethal_toughness p ⦃ r =>
      r.val = ((base.toughness.val : Int) + p.temporary.toughness.val + p.plus_one_counters.val).toNat ⦄ := by
  unfold Permanent.lethal_toughness
  step with toughness_refines p base hf physical hb hc ht as ⟨t, he⟩
  split_ifs with h
  · have hc := IScalar.hcast_inBounds_spec .U16 t (by scalar_tac)
    simp only [lift, WP.spec_ok] at hc
    simp only [WP.spec_ok]
    omega
  · simp only [WP.spec_ok]
    scalar_tac

/-- Signed effective power is exact under the composition's arithmetic budget. -/
@[step] theorem power_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.power.val ≤ 32767)
    (hc : p.plus_one_counters.val ≤ 32767)
    (ht : -32768 ≤ (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ∧
      (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.power p ⦃ r =>
      r.val = (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ⦄ := by
  apply CounterCharacteristics.power p base (by simp [Permanent.printed_power, physical, hf]) hb hc ?_ ht
  scalar_tac

/-- The state-based combat damage amount clamps nonpositive power to zero. -/
@[step] theorem combat_power_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.power.val ≤ 32767)
    (hc : p.plus_one_counters.val ≤ 32767)
    (ht : -32768 ≤ (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ∧
      (base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.combat_power p ⦃ r =>
      r.val = ((base.power.val : Int) + p.temporary.power.val + p.plus_one_counters.val).toNat ⦄ := by
  unfold Permanent.combat_power
  step with power_refines p base hf physical hb hc ht as ⟨t, he⟩
  split_ifs with h
  · have hc := IScalar.hcast_inBounds_spec .U16 t (by scalar_tac)
    simp only [lift, WP.spec_ok] at hc
    simp only [WP.spec_ok]
    omega
  · simp only [WP.spec_ok]
    scalar_tac

#print axioms power_refines
#print axioms combat_power_refines

#print axioms lethal_toughness_refines

#print axioms toughness_refines

#print axioms permanent_keywords_refines

#print axioms creature_filter_refines
#print axioms union_refines
#print axioms grants_commute
#print axioms grants_associate
#print axioms grants_idempotent
#print axioms modification_refines
#print axioms quantity_refines
#print axioms target_slot_refines
#print axioms controller_refines
#print axioms player_filter_refines

/-- Clearing temporary grants restores exactly the immutable base abilities. -/
@[simp] theorem grants_none (base : keywords.Keywords) :
    grants base keywords.Keywords.NONE = base := by
  cases base
  simp [grants, keywords.Keywords.NONE]

@[simp] theorem cleared_keywords_refines (p : Permanent) (base : keywords.Keywords)
    (hf : cards.Card.keywords p.card = .ok base) (physical : p.token = none) :
    Permanent.keywords { p with temporary := spells.Temporary.NONE } = .ok base := by
  simp [Permanent.keywords, physical, hf, spells.Temporary.NONE, union_refines]

#print axioms grants_none
#print axioms cleared_keywords_refines

/-- Cleanup expires temporary power while retaining persistent counters. -/
@[step] theorem cleared_power_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.power.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.combat_power { p with temporary := spells.Temporary.NONE } ⦃ r =>
      r.val = base.power.val + p.plus_one_counters.val ⦄ := by
  step with combat_power_refines { p with temporary := spells.Temporary.NONE } base hf physical (by omega) (by dsimp only; omega)
    (by simp [spells.Temporary.NONE]; omega)
  simp_all [spells.Temporary.NONE]
  omega

/-- Cleanup expires temporary toughness while retaining persistent counters. -/
@[step] theorem cleared_toughness_refines (p : Permanent) (base : cards.Facts)
    (hf : cards.Card.facts p.card = .ok base)
    (physical : p.token = none)
    (hb : base.toughness.val + p.plus_one_counters.val ≤ 32767) :
    Permanent.lethal_toughness { p with temporary := spells.Temporary.NONE } ⦃ r =>
      r.val = base.toughness.val + p.plus_one_counters.val ⦄ := by
  step with lethal_toughness_refines { p with temporary := spells.Temporary.NONE } base hf physical (by omega) (by dsimp only; omega)
    (by simp [spells.Temporary.NONE]; omega)
  simp_all [spells.Temporary.NONE]
  omega

#print axioms cleared_power_refines
#print axioms cleared_toughness_refines

end SpellCharacteristics
