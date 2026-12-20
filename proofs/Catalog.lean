import Mana

open Aeneas Aeneas.Std mtg_engine

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Catalog


def DefinitionWF (f : cards.Facts) : Prop :=
  f.generic.val + f.colored.val ≤ 6 ∧ f.power.val ≤ 5 ∧ f.toughness.val ≤ 6 ∧
  f.cost.generic = f.generic ∧
  f.cost.symbols.val = (if f.color = .Green then
    [0#u16,0#u16,0#u16,0#u16,f.colored] else if f.color = .Red then [0#u16,0#u16,0#u16,f.colored,0#u16] else [f.colored,0#u16,0#u16,0#u16,0#u16]) ∧
  f.face.val = 0 ∧ f.registry_revision = toStr "teaching-v1" ∧
  f.rules_date = toStr "2026-12-13" ∧
  (match f.card_type with
    | .BasicLand => f.stats = none ∧ f.generic.val = 0 ∧ f.colored.val = 0 ∧
        match f.ability with | .BasicMana c => c = f.color | .Vanilla | .Keywords _ | .GraveyardTrample _ | .Damage _ _ => False
    | .Creature => f.stats = some (f.power,f.toughness) ∧ 0 < f.toughness.val ∧
        match f.ability with | .Vanilla | .Keywords _ | .GraveyardTrample _ => True | .BasicMana _ | .Damage _ _ => False
    | .Instant | .Sorcery => f.stats = none ∧ f.power.val = 0 ∧ f.toughness.val = 0 ∧
        match f.ability with
        | .Damage first second => 0 < first.val ∧ first.val + second.val ≤ 3 ∧ second.val ≤ 1
        | _ => False)

/-- The approved registry boundary is finite and revision-bound, not an axiom
about arbitrary parsed data. This checks the actual extracted executable table. -/
theorem registry_well_formed :
    (cards.CATALOG.val.map (·.oracle_id)).Nodup ∧
    (cards.CATALOG.val.map (·.name)).Nodup ∧
    ∀ i : Fin 37, let f := cards.CATALOG.val[i.val]'(by simpa [cards.CATALOG] using i.isLt)
      DefinitionWF f ∧ ∃ (kind : registry.CardType) (layout : registry.Layout)
        (ability : registry.Ability) (cost : registry.ManaCost),
        f.card_type = kind ∧ f.layout = layout ∧ f.ability = ability ∧ f.cost = cost := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.Nodup.of_map (fun s : Str => (s.val.take 4).map (·.val))
    simp only [cards.CATALOG]
    decide +kernel
  · apply List.Nodup.of_map (fun s : Str => (s.val.take 4).map (·.val))
    simp only [cards.CATALOG]
    decide +kernel
  intro i
  constructor
  · fin_cases i <;> simp [DefinitionWF, cards.CATALOG]
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩



/-- Derived comparisons are exact equality on the two closed enums. -/
theorem color_eq (a b : cards.Color) :
    ∃ result, cards.Color.Insts.CoreCmpPartialEqColor.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [cards.Color.Insts.CoreCmpPartialEqColor.eq,cards.Color.read_discriminant]

theorem deck_eq (a b : cards.Deck) :
    ∃ result, cards.Deck.Insts.CoreCmpPartialEqDeck.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [cards.Deck.Insts.CoreCmpPartialEqDeck.eq,cards.Deck.read_discriminant]

theorem card_clone (c : cards.Card) : cards.Card.Insts.CoreCloneClone.clone c = .ok c := by
  rfl

/-- Audit the actual extracted constant as well as its lookup function. -/
theorem table :
    cards.CATALOG.val.length = 37 ∧
    cards.CATALOG.val.map (fun (f : cards.Facts) =>
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val)) = Foundation.numericFacts := by
  decide +kernel

/-- Closed-index facts and land classification, with exact numeric facts, names
and colors. Fin 37 is the supported card domain, including the internal spell fixture, not a per-move premise. -/
theorem card (id : Fin 37) :
    (∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val) = Foundation.numericFacts[id.val]!) ∧
    (∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      f.name = toStr Foundation.cardNames[id.val]!
        (by fin_cases id <;> rw [U32.max_eq] <;> decide +kernel) ∧
      f.color = (if (id.val = 19 || id.val = 20 || id.val = 21 || id.val = 25 || id.val = 27 || id.val = 34 || id.val = 35 || id.val = 36) then .Red else if (id.val < 7 || id.val = 14 || id.val = 17 || id.val = 18 || id.val = 26 || id.val = 28 || id.val = 29 || id.val = 32 || id.val = 33) then .Green else .White)) ∧
    cards.Card.is_land (Usize.ofNat id.val (by scalar_tac)) = .ok (id.val = 0 || id.val = 7 || id.val = 19) := by
  exact ⟨Foundation.catalog_all_refines id,Foundation.catalog_identity_all_refines id,Foundation.land_all_refines id⟩

/-- All supported deck constructors return the exact 40-card ordered multiset,
with sixteen lands and twenty-four nonlands (creatures or internal supported spells). -/
theorem deck (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧ v.val = Foundation.deckList d ∧
      v.val.length = 40 ∧
      (v.val.filter (fun c => c.val = 0 || c.val = 7 || c.val = 19)).length = 16 ∧
      (v.val.filter (fun c => !(c.val = 0 || c.val = 7 || c.val = 19))).length = 24 := by
  obtain ⟨v,hv,he⟩ := Foundation.deck_refines d
  obtain ⟨w,hw,hsize⟩ := Foundation.deck_size_and_lands d
  have hwv : w = v := by rw [hv] at hw; exact (Result.ok_injective hw).symm
  subst w
  exact ⟨v,hv,he,hsize⟩

/-- The actual data arrays agree with independently specified ordered recipes. -/
theorem deck_data :
    cards.GREEN_DECK.val = Foundation.deckList .Green ∧
    cards.WHITE_DECK.val = Foundation.deckList .White ∧
    cards.REGISTRY_FIXTURE_DECK.val = Foundation.deckList .RegistryFixture ∧
    cards.REACH_FIXTURE_DECK.val = Foundation.deckList .ReachFixture ∧
    cards.FLYING_FIXTURE_DECK.val = Foundation.deckList .FlyingFixture ∧
    cards.HASTE_FIXTURE_DECK.val = Foundation.deckList .HasteFixture ∧
    cards.STRIKE_FIXTURE_DECK.val = Foundation.deckList .StrikeFixture ∧
    cards.VENOM_FIXTURE_DECK.val = Foundation.deckList .VenomFixture ∧
    cards.RAPTOR_FIXTURE_DECK.val = Foundation.deckList .RaptorFixture ∧
    cards.STACK_FIXTURE_DECK.val = Foundation.deckList .StackFixture := by
  simp [cards.GREEN_DECK, cards.WHITE_DECK, cards.REGISTRY_FIXTURE_DECK, cards.REACH_FIXTURE_DECK, cards.FLYING_FIXTURE_DECK, cards.HASTE_FIXTURE_DECK, cards.STRIKE_FIXTURE_DECK, cards.VENOM_FIXTURE_DECK, cards.RAPTOR_FIXTURE_DECK, cards.STACK_FIXTURE_DECK, Foundation.deckList]

/-- The small extracted data constants are exactly the executable table entries. -/
theorem definition_data : cards.CATALOG.val =
    [cards.DEFINITION_0, cards.DEFINITION_1, cards.DEFINITION_2, cards.DEFINITION_3, cards.DEFINITION_4, cards.DEFINITION_5, cards.DEFINITION_6, cards.DEFINITION_7, cards.DEFINITION_8, cards.DEFINITION_9, cards.DEFINITION_10, cards.DEFINITION_11, cards.DEFINITION_12, cards.DEFINITION_13, cards.DEFINITION_14, cards.DEFINITION_15, cards.DEFINITION_16, cards.DEFINITION_17, cards.DEFINITION_18, cards.DEFINITION_19, cards.DEFINITION_20, cards.DEFINITION_21, cards.DEFINITION_22, cards.DEFINITION_23, cards.DEFINITION_24, cards.DEFINITION_25, cards.DEFINITION_26, cards.DEFINITION_27, cards.DEFINITION_28, cards.DEFINITION_29, cards.DEFINITION_30, cards.DEFINITION_31, cards.DEFINITION_32, cards.DEFINITION_33, cards.DEFINITION_34, cards.DEFINITION_35, cards.DEFINITION_36] := by
  simp [cards.CATALOG]

/-- The safe query guard agrees with the actual extracted table extent. -/
theorem definition_count : cards.DEFINITION_BOUND.val = cards.CATALOG.val.length ∧
    cards.CATALOG.val.length = 37 := by
  decide +kernel

end Catalog
