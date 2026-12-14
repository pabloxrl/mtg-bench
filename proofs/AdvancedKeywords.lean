import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine

namespace AdvancedKeywords

/-- Independent participation rule, including the first-step eligibility snapshot.
    Whether the participant is still in combat is a separate state obligation. -/
def participates (firstStep initiallyEarly doubleStrike : Bool) : Bool :=
  if firstStep then initiallyEarly else !initiallyEarly || doubleStrike

@[simp] theorem early_refines (k : keywords.Keywords) :
    keywords.Keywords.early_damage k = .ok (k.first_strike || k.double_strike) := by
  cases h : k.first_strike <;> simp [keywords.Keywords.early_damage, h]

@[simp] theorem participation_refines (k : keywords.Keywords) (firstStep initiallyEarly : Bool) :
    keywords.Keywords.deals_in_step k firstStep initiallyEarly =
      .ok (participates firstStep initiallyEarly k.double_strike) := by
  cases firstStep <;> cases initiallyEarly <;>
    simp [keywords.Keywords.deals_in_step, participates]

/-- CR 702.19 and 702.2: no blocker ordering; marked damage and positive
    deathtouch assignment contribute to lethal allocation. Naturals avoid
    assuming the runtime subtraction is already safe. -/
def lethalAllocation (deathtouch : Bool) (toughness marked assigned : Nat) : Bool :=
  decide (toughness ≤ marked + assigned ∨ (deathtouch = true ∧ 0 < assigned))

@[step] theorem lethal_refines (k : keywords.Keywords) (t m a : U16) :
    keywords.Keywords.lethal_assignment k t m a
      ⦃ r => r = lethalAllocation k.deathtouch t.val m.val a.val ⦄ := by
  unfold keywords.Keywords.lethal_assignment
  by_cases h : m ≥ t
  · simp only [h, ↓reduceIte, WP.spec_ok]
    simp [lethalAllocation, show t.val ≤ m.val + a.val by scalar_tac]
  · simp only [h, ↓reduceIte]
    step as ⟨remaining, hr⟩
    by_cases ha : a ≥ remaining
    · simp only [ha, ↓reduceIte, WP.spec_ok]
      simp [lethalAllocation, show t.val ≤ m.val + a.val by scalar_tac]
    · have hn : ¬t.val ≤ m.val + a.val := by scalar_tac
      cases hd : k.deathtouch <;> simp [ha, lethalAllocation, hn]

/-- An early participant losing first strike does not acquire a normal hit. -/
theorem no_second_hit_without_double (k : keywords.Keywords) (h : k.double_strike = false) :
    keywords.Keywords.deals_in_step k false true = .ok false := by
  simp [participates, h]

/-- Zero assigned damage never creates deathtouch lethality. -/
theorem zero_deathtouch (t m : Nat) (h : m < t) :
    lethalAllocation true t m 0 = false := by simp [lethalAllocation]; omega

/-- Any positive deathtouch assignment satisfies the trample lethal threshold. -/
theorem positive_deathtouch (t m a : Nat) (h : 0 < a) :
    lethalAllocation true t m a = true := by simp [lethalAllocation, h]

@[simp] theorem deathtouch_refines (k : keywords.Keywords) (amount : U16) :
    keywords.Keywords.deathtouch_hit k amount =
      .ok (k.deathtouch && decide (0 < amount.val)) := by
  cases h : k.deathtouch <;> simp [keywords.Keywords.deathtouch_hit, h]

@[simp] theorem lifelink_refines (k : keywords.Keywords) (amount : U16) :
    keywords.Keywords.lifelink_gain k amount = .ok (if k.lifelink then amount else 0#u16) := by
  cases h : k.lifelink <;> simp [keywords.Keywords.lifelink_gain, h]

end AdvancedKeywords
