import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace PreventionSemantics

/-- The selected representation has one unconditional self-prevention effect.
No iteration, shield consumption or arbitrary replacement ordering is claimed. -/
def dealt (ability : registry.Ability) (amount : U16) : U16 :=
  match ability with
  | .PreventDamage _ _ => 0#u16
  | _ => amount

theorem effect (prevention : effects.Prevention) (amount : U16) :
    effects.Prevention.damage prevention amount = .ok 0#u16 := rfl

/-- The actual target helper selects prevention from the immutable definition. -/
theorem target (p : Permanent) (base : cards.Facts) (amount : U16)
    (physical : p.token = none)
    (facts : cards.Card.facts p.card = .ok base) :
    Permanent.damage_after_prevention p amount = .ok (dealt base.ability amount) := by
  cases ability : base.ability <;>
    simp [Permanent.damage_after_prevention, Permanent.intrinsic_ability, physical, facts, ability, dealt, effect]

/-- The real data-loaded Dawn Elemental uses the same shared helper. -/
theorem dawn (p : Permanent) (amount : U16) (identity : p.card = 56#usize)
    (physical : p.token = none) :
    Permanent.damage_after_prevention p amount = .ok 0#u16 := by
  simp [Permanent.damage_after_prevention, Permanent.intrinsic_ability, physical, identity, cards.Card.facts,
    cards.CATALOG, cards.DEFINITION_56, Array.index_usize, effect]

/-- Prevented combat damage leaves the entire actual ledger unchanged,
including prior damage, prior deathtouch marks and both players' life gains. -/
@[step] theorem zero_ledger (ledger : DamageLedger) (controller : Usize)
    (id : U8) (source : keywords.Keywords)
    (owner : controller.val < 2) (object : id.val < 240) :
    DamageLedger.creature ledger controller id source 0#u16 ⦃ r => r = ledger ⦄ := by
  have death : keywords.Keywords.deathtouch_hit source 0#u16 = .ok false := by
    simp [keywords.Keywords.deathtouch_hit]
  have life : keywords.Keywords.lifelink_gain source 0#u16 = .ok 0#u16 := by
    simp [keywords.Keywords.lifelink_gain]
  unfold DamageLedger.creature
  step with UScalar.cast_inBounds_spec as ⟨index, hindex⟩
  step as ⟨damage, hdamage⟩
  step as ⟨sum, hsum⟩
  have sum_eq : sum = damage := by
    apply UScalar.eq_of_val_eq
    omega
  step as ⟨damages, hdamages⟩
  simp only [death, life, bind_ok, Bool.false_eq_true, ↓reduceIte]
  step as ⟨gain, hgain⟩
  step as ⟨sumGain, hsumGain⟩
  have sum_gain : sumGain = gain := by
    apply UScalar.eq_of_val_eq
    omega
  step as ⟨gains, hgains⟩
  have same_damage : damages = ledger.damage := by
    rw [hdamages, sum_eq, hdamage]
    apply Aeneas.Std.Array.ext
    simp [Array.set_val_eq, List.set_getElem_self]
  have same_gain : gains = ledger.gain := by
    rw [hgains, sum_gain, hgain]
    apply Aeneas.Std.Array.ext
    simp [Array.set_val_eq, List.set_getElem_self]
  simp [same_damage, same_gain]

#print axioms effect
#print axioms target
#print axioms dawn
#print axioms zero_ledger
end PreventionSemantics
