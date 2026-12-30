use super::*;
use crate::cards::{ARTIFACT, CATALOG, DEFINITION_COUNT};

#[test]
fn shipped_table_is_exactly_the_validated_artifact() {
    let registry = Registry::<DEFINITION_COUNT>::load(ARTIFACT, "teaching-v1").unwrap();
    assert_eq!(registry.definitions(), &CATALOG);
    assert!(Registry::<DEFINITION_COUNT>::load(ARTIFACT, "another-revision").is_err());
    assert!(Registry::<13>::load(ARTIFACT, "teaching-v1").is_err());
    assert!(Registry::<16>::load(ARTIFACT, "teaching-v1").is_err());
}

#[test]
fn reviewed_loader_rejects_relabelled_semantic_drift() {
    let input = String::from(ARTIFACT);
    assert_eq!(load_reviewed(&input).unwrap().definitions(), &CATALOG);
    // Same IDs and claimed revisions, different executable semantics.
    for (old, new) in [
        ("{1}{G}\t2\t2", "{1}{G}\t3\t2"),
        ("teaching-v1", "teaching-v2"),
        ("2026-12-13", "2026-12-14"),
    ] {
        assert_eq!(
            load_reviewed(&input.replacen(old, new, 1)),
            Err(RegistryError::Revision)
        );
    }
}

#[test]
fn constructors_reject_missing_or_changed_definitions() {
    use crate::cards::{
        DECK_ARTIFACT, FLYING_FIXTURE_DECK, GREEN_DECK, HASTE_FIXTURE_DECK, RAPTOR_FIXTURE_DECK,
        REACH_FIXTURE_DECK, REGISTRY_FIXTURE_DECK, STACK_FIXTURE_DECK, STRIKE_FIXTURE_DECK,
        VENOM_FIXTURE_DECK, WHITE_DECK,
    };
    let decks = [
        GREEN_DECK,
        WHITE_DECK,
        REGISTRY_FIXTURE_DECK,
        REACH_FIXTURE_DECK,
        FLYING_FIXTURE_DECK,
        HASTE_FIXTURE_DECK,
        STRIKE_FIXTURE_DECK,
        VENOM_FIXTURE_DECK,
        RAPTOR_FIXTURE_DECK,
        STACK_FIXTURE_DECK,
        crate::cards::SPELL_FIXTURE_DECK,
        crate::cards::ACTIVATED_FIXTURE_DECK,
        crate::cards::TRIGGERED_FIXTURE_DECK,
        crate::cards::EFFECTS_FIXTURE_DECK,
    ];
    assert!(valid_decks(DECK_ARTIFACT, &decks, DEFINITION_COUNT));
    let last_required = decks.iter().flatten().map(|card| card.0).max().unwrap();
    assert!(!valid_decks(DECK_ARTIFACT, &decks, last_required));
    for changed in [
        DECK_ARTIFACT.replacen("green", "unknown", 1),
        DECK_ARTIFACT.replacen("0,", "999,", 1),
        DECK_ARTIFACT.replacen("0,", "1,", 1),
        DECK_ARTIFACT.replacen("0,", "", 1),
    ] {
        assert!(!valid_decks(&changed, &decks, DEFINITION_COUNT));
    }
}

#[test]
fn symbols_and_cost_syntax_fail_closed() {
    assert_eq!(parse_cost("{W}{U}{B}{R}{G}").unwrap().symbols, [1; 5]);
    for malformed in [
        "",
        "G",
        "{}",
        "{X}",
        "{S}",
        "{C}",
        "{W/U}",
        "{G/P}",
        "{1}{1}{G}",
        "{G}{1}",
        "{01}{G}",
        "{7}",
        "{65536}",
        "{G}junk",
        "{G",
        "{2}}",
        "{6}{G}",
    ] {
        assert!(parse_cost(malformed).is_err(), "{malformed}");
    }
}

fn reject_change(from: &str, to: &str) {
    // Tests allocate a bounded immutable input, just as include_str supplies
    // the shipped artifact; production parsing itself performs no allocation.
    let changed = Box::leak(ARTIFACT.replacen(from, to, 1).into_boxed_str());
    assert_ne!(changed, ARTIFACT, "mutation must alter its input");
    assert!(
        Registry::<DEFINITION_COUNT>::load(changed, "teaching-v1").is_err(),
        "{from} -> {to}"
    );
}

#[test]
fn malformed_definitions_are_rejected() {
    for (from, to) in [
        ("mtg-registry-v1", "mtg-registry-v9"),
        ("teaching-v1", "unreviewed-v1"),
        ("\n1\t", "\n0\t"),
        ("normal", "transform"),
        ("2026-12-13", "2026-02-30"),
        ("normal\t0", "normal\t1"),
        ("\tcreature\t", "\tinstant\t"),
        ("\tvanilla\n", "\tdraw:1\n"),
        ("\tmana:G\n", "\tdraw:1\n"),
        ("{1}{G}", "{1}{U}"),
        ("{1}{G}", "{1}{X}"),
        ("{1}{G}\t2\t2", "{1}{G}\t-1\t2"),
        ("{1}{G}\t2\t2", "{1}{G}\t2\t0"),
        ("{1}{G}\t2\t2", "{1}{G}\t2\t*"),
        ("\tland\t-\t-\t-", "\tland\t-\t0\t0"),
        ("Grizzly Bears", "Forest"),
        (
            "14c8f55d-d177-4c25-a931-ebeb9e6062a0",
            "b34bb2dc-c1af-4d77-b0b3-a0fb342a5fc6",
        ),
    ] {
        reject_change(from, to);
    }
    let oversized = Box::leak("x".repeat(MAX_REGISTRY_BYTES + 1).into_boxed_str());
    assert_eq!(
        Registry::<DEFINITION_COUNT>::load(oversized, "teaching-v1"),
        Err(RegistryError::Size)
    );
}

#[test]
fn keywords_are_canonical_and_fail_closed() {
    for text in [
        "flying",
        "reach",
        "vigilance",
        "haste",
        "flying,vigilance",
        "flying,reach,vigilance,haste",
    ] {
        assert!(matches!(parse_ability(text), Ok(Ability::Keywords(_))));
    }
    for text in [
        "",
        "Flying",
        "flying,flying",
        "flying,",
        "haste,flying",
        "flying, ward",
        "trample_over_planeswalkers",
        "conditional:haste",
        "vanilla,haste",
        "tap:draw",
    ] {
        assert_eq!(parse_ability(text), Err(RegistryError::Operation));
    }
}

#[test]
fn advanced_keyword_flags_are_part_of_the_compiled_boundary() {
    let registry = Registry::<DEFINITION_COUNT>::load(ARTIFACT, "teaching-v1").unwrap();
    let index = CATALOG
        .iter()
        .position(|c| c.name == "Serra Angel")
        .unwrap();
    for flag in 0..5 {
        let mut table = CATALOG;
        let Ability::Keywords(mut k) = table[index].ability else {
            panic!("keyword fixture")
        };
        match flag {
            0 => k.first_strike = true,
            1 => k.double_strike = true,
            2 => k.trample = true,
            3 => k.deathtouch = true,
            _ => k.lifelink = true,
        }
        table[index].ability = Ability::Keywords(k);
        assert!(!compiled_matches(&registry, &table));
    }
    for text in [
        "first_strike",
        "double_strike",
        "trample",
        "deathtouch",
        "lifelink",
        "first_strike,double_strike,trample,deathtouch,lifelink",
    ] {
        assert!(parse_ability(text).is_ok(), "{text}");
    }
    for text in [
        "first strike",
        "firststrike",
        "trample,trample",
        "deathtouch,trample",
        "lifelink,",
        "trample_over_planeswalkers",
        "conditional:lifelink",
    ] {
        assert_eq!(parse_ability(text), Err(RegistryError::Operation), "{text}");
    }
}

#[test]
fn static_grant_is_typed_and_bound_to_reviewed_definitions() {
    for op in [
        "graveyard_trample_if_forest",
        "trample,graveyard_trample_if_forest",
    ] {
        assert!(matches!(
            parse_ability(op),
            Ok(Ability::GraveyardTrample(_))
        ));
    }
    for op in [
        "graveyard_trample_if_forest,trample",
        "graveyard_trample_if_forest,graveyard_trample_if_forest",
        "graveyard_trample_if_mountain",
    ] {
        assert_eq!(parse_ability(op), Err(RegistryError::Operation));
    }
    let registry = Registry::<DEFINITION_COUNT>::load(ARTIFACT, "teaching-v1").unwrap();
    let mut table = CATALOG;
    let index = table.iter().position(|c| c.name == "Brawn").unwrap();
    let Ability::GraveyardTrample(keywords) = table[index].ability else {
        panic!("grant definition")
    };
    table[index].ability = Ability::Keywords(keywords);
    assert!(!compiled_matches(&registry, &table));
}

#[test]
fn damage_spells_are_typed_and_reviewed_without_public_deck_selection() {
    for (name, kind, first, second) in [
        ("Shock", CardType::Instant, 2, 0),
        ("Lightning Strike", CardType::Instant, 3, 0),
        ("Arc Trail", CardType::Sorcery, 2, 1),
    ] {
        let c = crate::cards::Card::named(name).unwrap();
        assert_eq!(c.facts().card_type, kind);
        assert_eq!(c.facts().stats, None);
        assert_eq!(c.facts().ability, Ability::Damage { first, second });
    }
    for bad in [
        "damage:4",
        "damage:2,2",
        "damage:2,1,1",
        "destroy",
        "vanilla",
    ] {
        let input = Box::leak(
            crate::cards::ARTIFACT
                .replacen("damage:2,1", bad, 1)
                .into_boxed_str(),
        );
        assert!(Registry::<DEFINITION_COUNT>::load(input, "teaching-v1").is_err());
    }
    let changed = crate::cards::ARTIFACT.replacen("damage:2,1", "damage:3", 1);
    // A recognized operation is still rejected if it changes a reviewed card.
    assert!(load_reviewed(&changed).is_err());
    assert!(crate::cards::Deck::parse("stack_internal").is_err());
}

#[test]
fn trigger_programs_share_bounded_spell_vocabulary() {
    for event in ["enter", "dies"] {
        for amount in [1, 2, 3] {
            assert!(matches!(
                parse_ability(&format!("trigger:{event}:draw:{amount}")),
                Ok(Ability::Triggered(_))
            ));
        }
    }
    for text in [
        "trigger",
        "trigger:attack:draw:1",
        "trigger:dies:draw:0",
        "trigger:enter:draw:4",
        "trigger:dies:draw:1:extra",
        "trigger:enter:target:draw:1",
    ] {
        assert_eq!(parse_ability(text), Err(RegistryError::Operation));
    }
}

#[test]
fn targeted_trigger_ingestion_preserves_filters_and_rejects_unknown_templates() {
    for event in ["enter", "dies"] {
        let parsed = parse_ability(&format!("trigger:{event}:destroy:tapped")).unwrap();
        let Ability::Triggered(ability) = parsed else {
            panic!("expected trigger")
        };
        assert_eq!(
            ability.program,
            crate::spells::Program::destroy(crate::spells::CreatureFilter::Tapped)
        );
        assert!(ability.program.valid());
    }
    for text in [
        "trigger:enter:destroy:any",
        "trigger:dies:may:draw:1",
        "trigger:other_dies:draw:1",
        "trigger:enter:destroy:tapped:draw:1",
    ] {
        assert_eq!(parse_ability(text), Err(RegistryError::Operation));
    }
    let changed = crate::cards::ARTIFACT.replacen("vanilla", "trigger:enter:draw:1", 1);
    assert!(load_reviewed(&changed).is_err());
}

#[test]
fn counter_trigger_ingestion_is_typed_bounded_and_not_reviewed_admission() {
    for (event, text) in [
        (
            crate::triggers::EventKind::EntersBattlefield,
            "trigger:enter:counters:1",
        ),
        (crate::triggers::EventKind::Dies, "trigger:dies:counters:1"),
    ] {
        assert_eq!(
            parse_ability(text),
            Ok(Ability::Triggered(crate::triggers::Ability {
                event,
                program: crate::spells::Program::counters(1),
            }))
        );
    }
    for text in [
        "trigger:enter:counters:0",
        "trigger:enter:counters:2",
        "trigger:enter:counters:01",
        "trigger:enter:counters:1:player",
        "activate:tap|-|priority|counters:1",
    ] {
        assert!(parse_ability(text).is_err());
    }
    let changed = crate::cards::ARTIFACT.replacen("\tvanilla\n", "\ttrigger:enter:counters:1\n", 1);
    assert!(load_reviewed(Box::leak(changed.into_boxed_str())).is_err());
}

#[test]
fn prevention_ingestion_is_exact_and_rejects_competing_effects() {
    for input in [
        "prevent_all_damage_to_self",
        "flying,prevent_all_damage_to_self",
    ] {
        assert!(matches!(
            parse_ability(input),
            Ok(Ability::PreventDamage(
                crate::effects::Prevention::AllDamageToSelf,
                _
            ))
        ));
    }
    for input in [
        "prevent_all_damage_to_self,flying",
        "prevent_all_damage_to_self,prevent_all_damage_to_self",
        "graveyard_trample_if_forest,prevent_all_damage_to_self",
        "prevent_all_damage_to_self,graveyard_trample_if_forest",
        "prevent_combat_damage_to_self",
        "prevent_damage:1",
    ] {
        assert!(parse_ability(input).is_err(), "{input}");
    }
    let changed = crate::cards::ARTIFACT.replace("flying,prevent_all_damage_to_self", "flying");
    assert!(load_reviewed(&changed).is_err());
}
