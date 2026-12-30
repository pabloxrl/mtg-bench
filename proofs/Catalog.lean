import Mana
import SpellRegistry
import ActivatedRegistry

open Aeneas Aeneas.Std mtg_engine

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Catalog


/-- The selected activation schema has checked typed costs and closed effect forms. -/
def ActivationWF (ability : activated.Ability) : Prop :=
  activated.Ability.valid ability = .ok true ∧ ability.timing = .Priority ∧
    match ability.effect with
    | .Mana kind amount => kind.val = 4 ∧ amount.val = 1
    | .Program program => ActivatedRegistry.SelectedProgram program

def activatedNumericFacts : List (Nat × Nat × Nat × Nat) :=
  [(0,1,1,1),(0,1,1,1),(2,1,1,1),(2,1,1,1),(2,2,1,1),(1,1,2,1)]

def triggeredNumericFacts : List (Nat × Nat × Nat × Nat) :=
  [(1,1,1,1),(1,1,1,3),(1,1,1,1),(0,1,0,0)]

def effectsNumericFacts : List (Nat × Nat × Nat × Nat) :=
  [(0,4,3,3),(0,1,1,1),(1,1,0,0),(1,1,0,0)]

/-- Exact selected nonrecursive token programs. -/
def TokenWF (program : spells.Program) : Prop :=
  program.condition = .Always ∧ program.second = none ∧ program.targets = .None ∧
  (program.first = .CreateTokens .Controller .Spirit (.Fixed 1#u16) ∨
   program.first = .CreateTokens .Controller .Soldier (.Fixed 2#u16) ∨
   program.first = .CreateTokens .Controller .Goblin (.Fixed 2#u16))

/-- Exact selected counter template, not an arbitrary parsed program. -/
def CounterWF (program : spells.Program) : Prop :=
  program.condition = .Always ∧ program.second = none ∧
  program.targets = .One (.Creature .Any) ∧
  program.first = .AddCounters .First (.Fixed 1#u16)

def TriggerWF (ability : triggers.Ability) : Prop :=
  TokenWF ability.program ∨ CounterWF ability.program ∨
    (ability.program.condition = .Always ∧ ability.program.second = none ∧
      ability.program.targets = .None ∧
      ability.program.first = .Draw .Controller (.Fixed 1#u16))

def DefinitionWF (f : cards.Facts) : Prop :=
  f.generic.val + f.colored.val ≤ 6 ∧ f.power.val ≤ 5 ∧ f.toughness.val ≤ 6 ∧
  f.cost.generic = f.generic ∧
  f.cost.symbols.val = (if f.color = .Green then
    [0#u16,0#u16,0#u16,0#u16,f.colored] else if f.color = .Red then [0#u16,0#u16,0#u16,f.colored,0#u16] else if f.color = .Blue then [0#u16,f.colored,0#u16,0#u16,0#u16] else [f.colored,0#u16,0#u16,0#u16,0#u16]) ∧
  f.face.val = 0 ∧ f.registry_revision = toStr "teaching-v1" ∧
  f.rules_date = toStr "2026-12-13" ∧
  (match f.card_type with
    | .BasicLand => f.stats = none ∧ f.generic.val = 0 ∧ f.colored.val = 0 ∧
        match f.ability with | .BasicMana c => c = f.color | .Vanilla | .Keywords _ | .GraveyardTrample _ | .Damage _ _ | .Spell _ | .Activated _ | .Triggered _ | .PreventDamage _ _ => False
    | .Creature => f.stats = some (f.power,f.toughness) ∧ 0 < f.toughness.val ∧
        (match f.ability with
        | .Vanilla | .Keywords _ | .GraveyardTrample _ | .PreventDamage .AllDamageToSelf _ => True
        | .Activated ability => ActivationWF ability
        | .Triggered ability => TriggerWF ability
        | .BasicMana _ | .Damage _ _ | .Spell _ => False)
    | .Instant | .Sorcery => f.stats = none ∧ f.power.val = 0 ∧ f.toughness.val = 0 ∧
        match f.ability with
        | .Damage first second => 0 < first.val ∧ first.val + second.val ≤ 3 ∧ second.val ≤ 1
        | .Spell program => TokenWF program ∨ CounterWF program ∨ (program.second = none ∧ SpellRegistry.SupportedInstruction program.first ∧
            match program.first with
            | .Draw _ _ => program.targets = .None
            | .Destroy .First | .Modify .First _ =>
                ∃ filter, program.targets = .One (.Creature filter)
            | _ => False)
        | _ => False)

/-- The approved registry boundary is finite and revision-bound, not an axiom
about arbitrary parsed data. This checks the actual extracted executable table. -/
theorem registry_well_formed :
    cards.CATALOG = Mana.catalog ∧
    (Mana.catalog.val.map (·.oracle_id)).Nodup ∧
    (Mana.catalog.val.map (·.name)).Nodup ∧
    ∀ i : Fin 60, let f := Mana.catalog.val[i.val]'(by rw [Array.property]; scalar_tac)
      DefinitionWF f ∧ ∃ (kind : registry.CardType) (layout : registry.Layout)
        (ability : registry.Ability) (cost : registry.ManaCost),
        f.card_type = kind ∧ f.layout = layout ∧ f.ability = ability ∧ f.cost = cost := by
  refine ⟨Mana.catalog_ok,?_⟩
  have evaluated := Mana.catalog_ok
  simp [cards.CATALOG] at evaluated
  rw [← evaluated]
  refine ⟨?_, ?_, ?_⟩
  · apply List.Nodup.of_map (fun s : Str => (s.val.take 12).map (·.val))
    decide +kernel
  · apply List.Nodup.of_map (fun s : Str => (s.val.take 12).map (·.val))
    decide +kernel
  intro i
  constructor
  · fin_cases i <;> simp [DefinitionWF,TokenWF,CounterWF,TriggerWF,SpellRegistry.SupportedInstruction,cards.CATALOG]
    all_goals
      unfold ActivationWF
      refine ⟨?_, by simp [ActivatedRegistry.SelectedProgram]⟩
      first
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (0 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (1 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (2 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (3 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (4 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (5 : Fin 6))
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
    cards.CATALOG = Mana.catalog ∧
    Mana.catalog.val.length = 60 ∧
    Mana.catalog.val.map (fun (f : cards.Facts) =>
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val)) = Foundation.numericFacts ++ Foundation.spellNumericFacts ++ activatedNumericFacts ++ triggeredNumericFacts ++ effectsNumericFacts := by
  refine ⟨Mana.catalog_ok,?_⟩
  have evaluated := Mana.catalog_ok
  simp [cards.CATALOG] at evaluated
  rw [← evaluated]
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

def selectedNames : List String := Foundation.cardNames ++
  ["Island","Divination","Concentrate","Plummet","Vengeance","Giant Growth","Titanic Growth","Jump","Mighty Leap","Llanowar Elves","Elvish Mystic","Prodigal Sorcerer","Prodigal Pyromancer","Archivist","Azure Mage","Elvish Visionary","Feral Prowler","Ironshell Beetle","Battlegrowth","Dawn Elemental","Doomed Traveler","Raise the Alarm","Dragon Fodder"]

/-- The expanded closed catalog has exact independent numeric/name/color
    parameters and land classification for every one of its 60 indices. -/
theorem selected_card (id : Fin 60) :
    (∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      (f.generic.val,f.colored.val,f.power.val,f.toughness.val) =
        (Foundation.numericFacts ++ Foundation.spellNumericFacts ++ activatedNumericFacts ++ triggeredNumericFacts ++ effectsNumericFacts)[id.val]! ∧
      f.name = toStr selectedNames[id.val]!
        (by fin_cases id <;> rw [U32.max_eq] <;> decide +kernel) ∧
      f.color = (if id.val = 37 || id.val = 38 || id.val = 39 || id.val = 44 || id.val = 48 || id.val = 50 || id.val = 51 then .Blue
        else if id.val = 19 || id.val = 20 || id.val = 21 || id.val = 25 || id.val = 27 || id.val = 34 || id.val = 35 || id.val = 36 || id.val = 49 || id.val = 59 then .Red
        else if id.val < 7 || id.val = 14 || id.val = 17 || id.val = 18 || id.val = 26 || id.val = 28 || id.val = 29 || id.val = 32 || id.val = 33 || id.val = 40 || id.val = 42 || id.val = 43 || id.val = 46 || id.val = 47 || (52 ≤ id.val && id.val < 56) then .Green else .White)) ∧
    cards.Card.is_land (Usize.ofNat id.val (by scalar_tac)) =
      .ok (decide (id.val = 0 ∨ id.val = 7 ∨ id.val = 19 ∨ id.val = 37)) := by
  constructor
  · fin_cases id <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize,
      Foundation.numericFacts,Foundation.spellNumericFacts,activatedNumericFacts,triggeredNumericFacts,effectsNumericFacts,selectedNames,Foundation.cardNames]
  · exact Mana.expanded_land_refines _ id.isLt

/-- All supported deck constructors return the exact 40-card ordered multiset,
with exact land/nonland counts: 24/16 for the spell and activated fixtures,
16/24 for every earlier constructor. -/
theorem deck (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧ v.val = Foundation.deckList d ∧
      v.val.length = 40 ∧
      (v.val.filter (fun c => c.val = 0 || c.val = 7 || c.val = 19 || c.val = 37)).length =
        (if d = .SpellFixture ∨ d = .ActivatedFixture ∨ d = .EffectsFixture then 24 else if d = .TriggeredFixture then 20 else 16) ∧
      (v.val.filter (fun c => !(c.val = 0 || c.val = 7 || c.val = 19 || c.val = 37))).length =
        (if d = .SpellFixture ∨ d = .ActivatedFixture ∨ d = .EffectsFixture then 16 else if d = .TriggeredFixture then 20 else 24) := by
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
    cards.STACK_FIXTURE_DECK.val = Foundation.deckList .StackFixture ∧
    cards.SPELL_FIXTURE_DECK.val = Foundation.deckList .SpellFixture ∧
    cards.ACTIVATED_FIXTURE_DECK.val = Foundation.deckList .ActivatedFixture ∧
    cards.TRIGGERED_FIXTURE_DECK.val = Foundation.deckList .TriggeredFixture ∧
    cards.EFFECTS_FIXTURE_DECK.val = Foundation.deckList .EffectsFixture := by
  simp [cards.GREEN_DECK, cards.WHITE_DECK, cards.REGISTRY_FIXTURE_DECK, cards.REACH_FIXTURE_DECK, cards.FLYING_FIXTURE_DECK, cards.HASTE_FIXTURE_DECK, cards.STRIKE_FIXTURE_DECK, cards.VENOM_FIXTURE_DECK, cards.RAPTOR_FIXTURE_DECK, cards.STACK_FIXTURE_DECK,cards.SPELL_FIXTURE_DECK,cards.ACTIVATED_FIXTURE_DECK,cards.TRIGGERED_FIXTURE_DECK,cards.EFFECTS_FIXTURE_DECK,Foundation.deckList]

/-- The small extracted data constants are exactly the executable table entries. -/
theorem definition_data : cards.CATALOG = Mana.catalog ∧
    Mana.catalog.val =
    [cards.DEFINITION_0, cards.DEFINITION_1, cards.DEFINITION_2, cards.DEFINITION_3, cards.DEFINITION_4, cards.DEFINITION_5, cards.DEFINITION_6, cards.DEFINITION_7, cards.DEFINITION_8, cards.DEFINITION_9, cards.DEFINITION_10, cards.DEFINITION_11, cards.DEFINITION_12, cards.DEFINITION_13, cards.DEFINITION_14, cards.DEFINITION_15, cards.DEFINITION_16, cards.DEFINITION_17, cards.DEFINITION_18, cards.DEFINITION_19, cards.DEFINITION_20, cards.DEFINITION_21, cards.DEFINITION_22, cards.DEFINITION_23, cards.DEFINITION_24, cards.DEFINITION_25, cards.DEFINITION_26, cards.DEFINITION_27, cards.DEFINITION_28, cards.DEFINITION_29, cards.DEFINITION_30, cards.DEFINITION_31, cards.DEFINITION_32, cards.DEFINITION_33, cards.DEFINITION_34, cards.DEFINITION_35, cards.DEFINITION_36, cards.DEFINITION_37, cards.DEFINITION_38, cards.DEFINITION_39, cards.DEFINITION_40, cards.DEFINITION_41, cards.DEFINITION_42, cards.DEFINITION_43, cards.DEFINITION_44, cards.DEFINITION_45, cards.DEFINITION_46, cards.DEFINITION_47, cards.DEFINITION_48, cards.DEFINITION_49, cards.DEFINITION_50, cards.DEFINITION_51, cards.DEFINITION_52, cards.DEFINITION_53, cards.DEFINITION_54, cards.DEFINITION_55, cards.DEFINITION_56, cards.DEFINITION_57, cards.DEFINITION_58, cards.DEFINITION_59] := by
  exact ⟨rfl,by simp only [Mana.catalog,cards.CATALOG,Array.make_val]⟩

/-- The safe query guard agrees with the actual extracted table extent. -/
theorem definition_count : cards.CATALOG = Mana.catalog ∧
    cards.DEFINITION_BOUND.val = Mana.catalog.val.length ∧
    Mana.catalog.val.length = 60 := by
  refine ⟨Mana.catalog_ok,?_⟩
  simp [Array.property,cards.DEFINITION_BOUND]

#print axioms selected_card
#print axioms registry_well_formed
#print axioms table
#print axioms definition_data
#print axioms definition_count
end Catalog
