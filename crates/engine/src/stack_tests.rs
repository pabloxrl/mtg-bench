use super::*;

fn card(name: &str) -> Card {
    Card::named(name).unwrap()
}
fn ready() -> Game {
    let mut g = Game::new(1, [Deck::StackFixture; 2]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    while g.priority_point.is_some() {
        g.apply(g.actor(), Action::Pass).unwrap();
    }
    g
}
fn pay(red: u16) -> interaction::ManaPool {
    interaction::ManaPool {
        amounts: [0, 0, 0, red, 0, 0],
    }
}
fn creature(g: &mut Game, owner: Player, name: &str) -> Target {
    let id = g.next_id;
    g.next_id += 1;
    g.seats[owner.index()].board.push(Permanent {
        id,
        card: card(name),
        tapped: false,
        sick: false,
        damage: 0,
        temporary: spells::Temporary::NONE,
    });
    Target::Creature(id)
}
fn cast(g: &mut Game, name: &str, targets: Targets) {
    let o = g.observe(g.actor());
    let action = o
        .actions
        .iter()
        .find(|a| match a {
            Action::CastTargeted {
                hand, targets: ts, ..
            } => o.hand[*hand] == card(name) && *ts == targets,
            _ => false,
        })
        .expect("legal targeted cast")
        .clone();
    g.apply(g.actor(), action).unwrap();
}
fn resolve(g: &mut Game) {
    g.apply(g.actor(), Action::Pass).unwrap();
    g.apply(g.actor(), Action::Pass).unwrap();
}
#[test]
fn response_rechecks_all_targets_and_resolves_only_one_object() {
    let mut g = ready();
    let target = creature(&mut g, Player::Two, "Goblin Chariot");
    g.seats[0].hand = vec![card("Lightning Strike")];
    g.seats[1].hand = vec![card("Shock")];
    g.mana = [pay(2), pay(1)];
    cast(&mut g, "Lightning Strike", Targets::One(target));
    g.apply(Player::One, Action::Pass).unwrap();
    assert!(g.observe(Player::One).actions.is_empty());
    cast(&mut g, "Shock", Targets::One(target));
    assert_eq!(g.actor(), Player::Two);
    assert_eq!(g.stack.len(), 2);
    resolve(&mut g);
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.stack.len(), 1);
    assert!(!g.target_legal(target));
    assert!(g.seats[1].graveyard.contains(&card("Shock")));
    resolve(&mut g);
    assert!(g.stack.is_empty());
    assert!(g.seats[0].graveyard.contains(&card("Lightning Strike")));
    assert_eq!([g.seats[0].life, g.seats[1].life], [20, 20]);
}
#[test]
fn arc_trail_partial_targets_preserve_each_instruction_amount() {
    for first_illegal in [true, false] {
        let mut g = ready();
        let dead = creature(&mut g, Player::Two, "Goblin Chariot");
        let live = creature(&mut g, Player::Two, "Charging Monstrosaur");
        g.seats[0].hand = vec![card("Arc Trail")];
        g.seats[1].hand = vec![card("Shock")];
        g.mana = [pay(2), pay(1)];
        cast(
            &mut g,
            "Arc Trail",
            if first_illegal {
                Targets::Two(dead, live)
            } else {
                Targets::Two(live, dead)
            },
        );
        g.apply(Player::One, Action::Pass).unwrap();
        cast(&mut g, "Shock", Targets::One(dead));
        resolve(&mut g);
        assert!(!g.target_legal(dead));
        resolve(&mut g);
        assert_eq!(
            g.seats[1].board[0].damage,
            if first_illegal { 1 } else { 2 }
        );
        assert!(g.seats[0].graveyard.contains(&card("Arc Trail")));
    }
}
#[test]
fn arc_trail_all_illegal_targets_have_no_effect() {
    let mut g = ready();
    let a = creature(&mut g, Player::Two, "Raging Goblin");
    let b = creature(&mut g, Player::Two, "Goblin Chariot");
    g.seats[0].hand = vec![card("Arc Trail")];
    g.seats[1].hand = vec![card("Shock"), card("Shock")];
    g.mana = [pay(2), pay(2)];
    cast(&mut g, "Arc Trail", Targets::Two(a, b));
    g.apply(Player::One, Action::Pass).unwrap();
    cast(&mut g, "Shock", Targets::One(a));
    cast(&mut g, "Shock", Targets::One(b));
    resolve(&mut g);
    resolve(&mut g);
    assert!(!g.target_legal(a) && !g.target_legal(b));
    let before = g.seats.clone();
    resolve(&mut g);
    assert_eq!(g.seats[1], before[1]);
    assert_eq!(g.seats[0].life, before[0].life);
    assert!(g.stack.is_empty());
}
#[test]
fn targeting_timing_and_payment_rejections_are_atomic() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Arc Trail"), card("Shock")];
    g.mana[0] = pay(3);
    let player = Target::Player(Player::Two);
    for (hand, payment, targets) in [
        (0, pay(2), Targets::One(player)),
        (0, pay(2), Targets::Two(player, player)),
        (0, pay(2), Targets::Two(player, Target::Creature(79))),
        (1, pay(1), Targets::Two(player, Target::Player(Player::One))),
        (1, pay(1), Targets::None),
        (1, pay(2), Targets::One(player)),
        (1, pay(0), Targets::One(player)),
    ] {
        let before = g.clone();
        assert!(g
            .apply(
                Player::One,
                Action::CastTargeted {
                    hand,
                    payment,
                    targets
                }
            )
            .is_err());
        assert_eq!(g, before);
    }
    // A land is not an "any target" object in the supported registry.
    let land = creature(&mut g, Player::Two, "Mountain");
    assert!(!g.target_legal(land));
    cast(&mut g, "Shock", Targets::One(player));
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::CastTargeted { hand: 0, .. })));
    g.apply(Player::One, Action::Pass).unwrap();
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::CastTargeted {
                hand: 0,
                payment: pay(2),
                targets: Targets::Two(player, Target::Player(Player::One))
            }
        )
        .is_err());
    assert_eq!(g, before);
}
#[test]
fn instants_are_available_in_every_priority_window_but_not_declarations() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Arc Trail"), card("Shock")];
    g.mana[0] = pay(3);
    for point in [
        PriorityPoint::Upkeep,
        PriorityPoint::Draw,
        PriorityPoint::BeginningCombat,
        PriorityPoint::AfterAttackers,
        PriorityPoint::AfterBlockers,
        PriorityPoint::AfterFirstDamage,
        PriorityPoint::AfterDamage,
        PriorityPoint::EndCombat,
        PriorityPoint::EndStep,
    ] {
        g.open_priority(point);
        assert!(g
            .legal_actions()
            .iter()
            .any(|a| matches!(a, Action::CastTargeted { hand: 1, .. })));
        assert!(!g
            .legal_actions()
            .iter()
            .any(|a| matches!(a, Action::CastTargeted { hand: 0, .. })));
    }
    g.priority_point = None;
    for phase in [Phase::Attack, Phase::Block, Phase::Cleanup] {
        g.phase = phase;
        assert!(!g
            .legal_actions()
            .iter()
            .any(|a| matches!(a, Action::CastTargeted { .. } | Action::ActivateMana(_))));
    }
}
#[test]
fn lethal_player_damage_and_creature_damage_share_the_sba_check() {
    let mut g = ready();
    let target = creature(&mut g, Player::Two, "Ridgetop Raptor");
    g.seats[0].hand = vec![card("Arc Trail")];
    g.mana[0] = pay(2);
    g.seats[1].life = 1;
    cast(
        &mut g,
        "Arc Trail",
        Targets::Two(Target::Player(Player::Two), target),
    );
    resolve(&mut g);
    assert_eq!(g.outcome().unwrap().winner, Some(Player::One));
    assert!(g.seats[1].graveyard.contains(&card("Ridgetop Raptor")));
    assert!(!g.target_legal(target));
    assert!(g.seats[0].graveyard.contains(&card("Arc Trail")));
    assert!(g.legal_actions().is_empty());
}
#[test]
fn spell_finishes_before_simultaneous_life_state_based_actions() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Arc Trail")];
    g.mana[0] = pay(2);
    g.seats[0].life = 1;
    g.seats[1].life = 2;
    cast(
        &mut g,
        "Arc Trail",
        Targets::Two(Target::Player(Player::Two), Target::Player(Player::One)),
    );
    assert!(g.outcome().is_none());
    resolve(&mut g);
    assert_eq!(
        g.outcome(),
        Some(Outcome {
            winner: None,
            reason: Loss::Life
        })
    );
    assert!(g.legal_actions().is_empty());
    assert!(g.seats[0].graveyard.contains(&card("Arc Trail")));
}
#[test]
fn killing_a_blocker_in_response_retains_blocked_history() {
    let mut g = ready();
    let Target::Creature(a) = creature(&mut g, Player::One, "Goblin Chariot") else {
        unreachable!()
    };
    let Target::Creature(b) = creature(&mut g, Player::Two, "Raging Goblin") else {
        unreachable!()
    };
    g.combat = vec![Combat {
        attacker: a,
        blockers: vec![b],
        blocked: true,
        assigned: vec![0],
        assigned_player: 0,
    }];
    g.phase = Phase::Block;
    g.open_priority(PriorityPoint::AfterBlockers);
    g.seats[0].hand = vec![card("Shock")];
    g.mana[0] = pay(1);
    cast(&mut g, "Shock", Targets::One(Target::Creature(b)));
    resolve(&mut g);
    assert!(g.combat[0].blocked && g.combat[0].blockers.is_empty());
    resolve(&mut g);
    assert_eq!(g.seats[1].life, 20);
}
#[test]
fn internal_stack_composition_complete_games_and_exact_replay() {
    assert!(Deck::parse("stack_internal").is_err());
    assert_eq!(Deck::StackFixture.cards().len(), 40);
    let opponents = [
        Deck::Green,
        Deck::White,
        Deck::RegistryFixture,
        Deck::ReachFixture,
        Deck::FlyingFixture,
        Deck::HasteFixture,
        Deck::StrikeFixture,
        Deck::VenomFixture,
        Deck::RaptorFixture,
        Deck::StackFixture,
    ];
    let mut responses = 0;
    let mut spells = 0;
    for other in opponents {
        for decks in [[Deck::StackFixture, other], [other, Deck::StackFixture]] {
            for seed in 0..8 {
                let mut g = Game::new(seed, decks);
                let mut replay = g.clone();
                for _ in 0..10000 {
                    g.check_invariants().unwrap();
                    if g.outcome().is_some() {
                        break;
                    }
                    let actor = g.actor();
                    let o = g.observe(actor);
                    assert!(g.observe(actor.other()).actions.is_empty());
                    let a = bot(&o).unwrap();
                    if matches!(a, Action::CastTargeted { .. }) {
                        spells += 1;
                        if !g.stack.is_empty() {
                            responses += 1;
                        }
                    }
                    let before = g.clone();
                    assert!(g.apply(actor.other(), a.clone()).is_err());
                    assert_eq!(g, before);
                    g.apply(actor, a.clone()).unwrap();
                    replay.apply(actor, a).unwrap();
                    assert_eq!(g, replay);
                }
                assert!(g.outcome().is_some(), "seed {seed}, {decks:?}");
            }
        }
    }
    assert!(
        spells > 100 && responses > 0,
        "spells {spells}, responses {responses}"
    );
}

fn spell_mana(g: &mut Game) {
    g.mana = [interaction::ManaPool {
        amounts: [10, 10, 0, 10, 10, 0],
    }; 2];
}
fn cast_untargeted(g: &mut Game, name: &str) {
    let o = g.observe(g.actor());
    let action = o
        .actions
        .iter()
        .find(|a| matches!(a, Action::CastPaid { hand, .. } if o.hand[*hand] == card(name)))
        .unwrap()
        .clone();
    g.apply(g.actor(), action).unwrap();
}
#[test]
fn growth_response_saves_creature_and_expires_with_damage_at_cleanup() {
    let mut g = ready();
    let target = creature(&mut g, Player::One, "Grizzly Bears");
    let original = card("Grizzly Bears").facts();
    g.seats[0].hand = vec![card("Giant Growth")];
    g.seats[1].hand = vec![card("Lightning Strike")];
    spell_mana(&mut g);
    g.apply(Player::One, Action::Pass).unwrap();
    cast(&mut g, "Lightning Strike", Targets::One(target));
    g.apply(Player::Two, Action::Pass).unwrap();
    cast(&mut g, "Giant Growth", Targets::One(target));
    resolve(&mut g);
    assert_eq!(g.seats[0].board[0].power(), 5);
    resolve(&mut g);
    assert_eq!(g.seats[0].board[0].damage, 3);
    assert_eq!(card("Grizzly Bears").facts(), original);
    g.phase = Phase::Cleanup;
    g.priority_point = None;
    g.cleanup();
    let p = &g.seats[0].board[0];
    assert_eq!((p.power(), p.toughness(), p.damage), (2, 2, 0));
    assert_eq!(p.temporary, spells::Temporary::NONE);
}
#[test]
fn temporary_grants_and_additions_commute_and_drive_blocking_legality() {
    let mut results = Vec::new();
    for reverse in [false, true] {
        let mut g = ready();
        let target = creature(&mut g, Player::One, "Grizzly Bears");
        let Target::Creature(id) = target else {
            unreachable!()
        };
        creature(&mut g, Player::Two, "Grizzly Bears");
        g.seats[0].hand = vec![card("Mighty Leap"), card("Titanic Growth")];
        spell_mana(&mut g);
        let order = if reverse {
            ["Titanic Growth", "Mighty Leap"]
        } else {
            ["Mighty Leap", "Titanic Growth"]
        };
        for name in order {
            cast(&mut g, name, Targets::One(target));
            resolve(&mut g);
        }
        let p = &g.seats[0].board[0];
        assert_eq!(
            (p.power(), p.toughness(), p.keywords().flying),
            (8, 8, true)
        );
        assert!(!g.flying_block_legal(&g.seats[1].board[0], id));
        results.push(p.clone());
    }
    assert_eq!(results[0], results[1]);
}
#[test]
fn granting_flying_to_a_blocker_changes_the_actual_block_menu() {
    let mut g = ready();
    let Target::Creature(attacker) = creature(&mut g, Player::One, "Serra Angel") else {
        unreachable!()
    };
    let target = creature(&mut g, Player::Two, "Grizzly Bears");
    let Target::Creature(blocker) = target else {
        unreachable!()
    };
    g.seats[0].hand = vec![card("Jump")];
    spell_mana(&mut g);
    let block_window = |mut game: Game| {
        game.phase = Phase::Block;
        game.actor = Player::Two;
        game.priority_point = None;
        game.combat = vec![Combat {
            attacker,
            blockers: vec![],
            blocked: false,
            assigned: vec![],
            assigned_player: 0,
        }];
        game
    };
    let action = Action::Block { attacker, blocker };
    let mut before = block_window(g.clone());
    assert!(!before.legal_actions().contains(&action));
    let unchanged = before.clone();
    assert!(before.apply(Player::Two, action.clone()).is_err());
    assert_eq!(before, unchanged);
    cast(&mut g, "Jump", Targets::One(target));
    resolve(&mut g);
    let mut after = block_window(g);
    assert!(after.legal_actions().contains(&action));
    after.apply(Player::Two, action).unwrap();
    assert_eq!(after.combat[0].blockers, vec![blocker]);
}
#[test]
fn destruction_rechecks_flying_and_does_not_depend_on_damage_or_toughness() {
    let mut g = ready();
    let target = creature(&mut g, Player::One, "Grizzly Bears");
    g.seats[0].hand = vec![card("Jump"), card("Titanic Growth"), card("Plummet")];
    spell_mana(&mut g);
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::CastTargeted { hand: 2, .. })));
    cast(&mut g, "Jump", Targets::One(target));
    resolve(&mut g);
    cast(&mut g, "Titanic Growth", Targets::One(target));
    resolve(&mut g);
    assert_eq!(g.seats[0].board[0].toughness(), 6);
    cast(&mut g, "Plummet", Targets::One(target));
    resolve(&mut g);
    assert!(g.seats[0].board.is_empty());
    assert!(g.seats[0].graveyard.contains(&card("Grizzly Bears")));
}
#[test]
fn vanished_target_counters_modification_and_removal_requires_tapped_target() {
    let mut g = ready();
    let target = creature(&mut g, Player::Two, "Grizzly Bears");
    g.seats[0].hand = vec![card("Giant Growth"), card("Vengeance")];
    g.seats[1].hand = vec![card("Shock")];
    spell_mana(&mut g);
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::CastTargeted { hand: 1, .. })));
    cast(&mut g, "Giant Growth", Targets::One(target));
    g.apply(Player::One, Action::Pass).unwrap();
    cast(&mut g, "Shock", Targets::One(target));
    resolve(&mut g);
    resolve(&mut g);
    assert!(g.seats[1].board.is_empty());
    assert!(g.seats[0].graveyard.contains(&card("Giant Growth")));
    let target = creature(&mut g, Player::Two, "Grizzly Bears");
    g.seats[1].board[0].tapped = true;
    cast(&mut g, "Vengeance", Targets::One(target));
    resolve(&mut g);
    assert!(g.seats[1].board.is_empty());
}
#[test]
fn draw_spell_uses_its_controller_and_loses_only_on_an_unfulfilled_draw() {
    for (name, count) in [("Divination", 2), ("Concentrate", 3)] {
        for available in [count - 1, count] {
            let mut g = ready();
            g.seats[0].hand = vec![card(name)];
            g.seats[0].library = vec![card("Forest"); available];
            spell_mana(&mut g);
            let before_other = g.seats[1].clone();
            cast_untargeted(&mut g, name);
            assert!(g.outcome().is_none());
            resolve(&mut g);
            assert_eq!(g.seats[0].hand.len(), available);
            assert!(g.seats[0].library.is_empty());
            assert!(g.seats[0].graveyard.contains(&card(name)));
            assert_eq!(g.seats[1], before_other);
            assert_eq!(g.outcome().is_some(), available < count);
            if available < count {
                assert_eq!(
                    g.outcome().unwrap(),
                    Outcome {
                        winner: Some(Player::Two),
                        reason: Loss::EmptyLibrary
                    }
                );
            }
            assert!(g
                .observe(Player::Two)
                .hand
                .iter()
                .all(|c| before_other.hand.contains(c)));
        }
    }
}
#[test]
fn spell_fixture_complete_games_replay_and_rejection_atomicity() {
    assert!(Deck::parse("spells_internal").is_err());
    assert_eq!(Deck::SpellFixture.cards().len(), 40);
    for other in [
        Deck::Green,
        Deck::White,
        Deck::RegistryFixture,
        Deck::ReachFixture,
        Deck::FlyingFixture,
        Deck::HasteFixture,
        Deck::StrikeFixture,
        Deck::VenomFixture,
        Deck::RaptorFixture,
        Deck::StackFixture,
        Deck::SpellFixture,
    ] {
        for decks in [[Deck::SpellFixture, other], [other, Deck::SpellFixture]] {
            for seed in 0..4 {
                let mut g = Game::new(seed, decks);
                let mut replay = g.clone();
                for _ in 0..10000 {
                    g.check_invariants().unwrap();
                    if g.outcome().is_some() {
                        break;
                    }
                    let actor = g.actor();
                    let action = bot(&g.observe(actor)).unwrap();
                    assert!(g.observe(actor.other()).actions.is_empty());
                    let before = g.clone();
                    assert!(g.apply(actor.other(), action.clone()).is_err());
                    assert_eq!(g, before);
                    g.apply(actor, action.clone()).unwrap();
                    replay.apply(actor, action).unwrap();
                    assert_eq!(g, replay);
                }
                assert!(g.outcome().is_some(), "{seed}, {decks:?}");
            }
        }
    }
}

#[test]
fn activated_stack_payload_survives_source_removal_without_moving_a_card() {
    let mut g = ready();
    let source = creature(&mut g, Player::One, "Grizzly Bears");
    let Target::Creature(id) = source else {
        unreachable!()
    };
    let ability = registry::parse_activation("tap|-|priority|damage:1").unwrap();
    let activated::Effect::Program(program) = ability.effect else {
        unreachable!()
    };
    g.stack.push(StackSpell {
        ability: Some((id, program)),
        card: card("Grizzly Bears"),
        controller: Player::One,
        targets: Targets::One(Target::Player(Player::Two)),
    });
    g.seats[0].board.retain(|p| p.id != id);
    g.seats[0].graveyard.push(card("Grizzly Bears"));
    let graveyard = g.seats[0].graveyard.clone();
    resolve(&mut g);
    assert_eq!(g.seats[1].life, 19);
    assert_eq!(g.seats[0].graveyard, graveyard);
    assert!(g.stack.is_empty());
}

#[test]
fn activated_stack_payload_with_missing_target_has_no_effect() {
    let mut g = ready();
    let target = creature(&mut g, Player::Two, "Grizzly Bears");
    let ability = registry::parse_activation("tap|-|priority|damage:1").unwrap();
    let activated::Effect::Program(program) = ability.effect else {
        unreachable!()
    };
    g.stack.push(StackSpell {
        ability: Some((79, program)),
        card: card("Grizzly Bears"),
        controller: Player::One,
        targets: Targets::One(target),
    });
    g.seats[1].board.clear();
    let before = g.seats.clone();
    resolve(&mut g);
    assert_eq!(g.seats, before);
}

#[test]
fn activation_of_a_definition_without_an_ability_rejects_atomically() {
    let mut g = ready();
    let Target::Creature(source) = creature(&mut g, Player::One, "Grizzly Bears") else {
        unreachable!()
    };
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::Activate {
                source,
                payment: interaction::ManaPool::empty(),
                targets: Targets::One(Target::Player(Player::Two)),
            }
        )
        .is_err());
    assert_eq!(g, before);
}

#[test]
fn real_mana_creatures_pay_tap_cost_obey_sickness_and_skip_stack() {
    for name in ["Llanowar Elves", "Elvish Mystic"] {
        let mut g = ready();
        let Target::Creature(id) = creature(&mut g, Player::One, name) else {
            unreachable!()
        };
        let action = Action::Activate {
            source: id,
            payment: interaction::ManaPool::empty(),
            targets: Targets::None,
        };
        g.seats[0].board.last_mut().unwrap().sick = true;
        let before = g.clone();
        assert!(g.apply(Player::One, action.clone()).is_err());
        assert_eq!(g, before);
        g.seats[0].board.last_mut().unwrap().temporary.grants.haste = true;
        g.apply(Player::One, action.clone()).unwrap();
        assert!(g.stack.is_empty());
        assert_eq!(g.actor(), Player::One);
        assert_eq!(g.mana[0].amounts[4], 1);
        assert!(g.seats[0].board.last().unwrap().tapped);
        let before = g.clone();
        assert!(g.apply(Player::One, action).is_err());
        assert_eq!(g, before);
    }
}

#[test]
fn real_damage_abilities_allow_responses_and_survive_source_destruction() {
    for name in ["Prodigal Sorcerer", "Prodigal Pyromancer"] {
        let mut g = ready();
        let target = creature(&mut g, Player::One, name);
        let Target::Creature(id) = target else {
            unreachable!()
        };
        g.seats[1].hand = vec![card("Shock")];
        g.mana[1] = pay(1);
        g.apply(
            Player::One,
            Action::Activate {
                source: id,
                payment: interaction::ManaPool::empty(),
                targets: Targets::One(Target::Player(Player::Two)),
            },
        )
        .unwrap();
        assert_eq!(g.seats[1].life, 20);
        assert!(g.seats[0].board.last().unwrap().tapped);
        g.apply(Player::One, Action::Pass).unwrap();
        cast(&mut g, "Shock", Targets::One(target));
        resolve(&mut g);
        assert!(g.permanent(Player::One, id).is_none());
        assert_eq!(g.stack.len(), 1);
        resolve(&mut g);
        assert_eq!(g.seats[1].life, 19);
        assert_eq!(
            g.seats[0]
                .graveyard
                .iter()
                .filter(|c| **c == card(name))
                .count(),
            1
        );
    }
}

#[test]
fn real_draw_abilities_pay_costs_before_resolution_and_reject_bad_choices() {
    for name in ["Archivist", "Azure Mage"] {
        let mut g = ready();
        let Target::Creature(id) = creature(&mut g, Player::One, name) else {
            unreachable!()
        };
        let payment = if name == "Azure Mage" {
            interaction::ManaPool {
                amounts: [0, 1, 0, 0, 0, 3],
            }
        } else {
            interaction::ManaPool::empty()
        };
        let action = Action::Activate {
            source: id,
            payment,
            targets: Targets::None,
        };
        if name == "Azure Mage" {
            let before = g.clone();
            assert!(g.apply(Player::One, action.clone()).is_err());
            assert_eq!(g, before);
            g.mana[0] = payment;
            // A non-tap ability is available even on a sick, tapped creature.
            let p = g.seats[0].board.last_mut().unwrap();
            p.sick = true;
            p.tapped = true;
        }
        let before = g.clone();
        assert!(g
            .apply(
                Player::One,
                Action::Activate {
                    source: id,
                    payment,
                    targets: Targets::One(Target::Player(Player::Two))
                }
            )
            .is_err());
        assert_eq!(g, before);
        let hand = g.seats[0].hand.len();
        g.apply(Player::One, action).unwrap();
        assert_eq!(g.seats[0].hand.len(), hand);
        assert_eq!(g.mana[0], interaction::ManaPool::empty());
        resolve(&mut g);
        assert_eq!(g.seats[0].hand.len(), hand + 1);
    }
}

#[test]
fn tapping_a_declared_blocker_for_an_ability_keeps_its_combat_damage() {
    for name in [
        "Llanowar Elves",
        "Elvish Mystic",
        "Prodigal Sorcerer",
        "Prodigal Pyromancer",
    ] {
        let mut g = Game::new(1, [Deck::ActivatedFixture; 2]);
        g.apply(Player::One, Action::Keep).unwrap();
        g.apply(Player::Two, Action::Keep).unwrap();
        resolve(&mut g);
        // Move physical cards from the exact forty-card fixtures into the
        // focused combat position, retaining all inventory and identities.
        for (owner, name) in [(Player::One, "Azure Mage"), (Player::Two, name)] {
            let seat = &mut g.seats[owner.index()];
            if let Some(index) = seat.hand.iter().position(|c| *c == card(name)) {
                seat.hand.remove(index);
            } else {
                let index = seat.library.iter().position(|c| *c == card(name)).unwrap();
                seat.library.remove(index);
            }
            creature(&mut g, owner, name);
        }
        let attacker = g.seats[0].board[0].id;
        let blocker = g.seats[1].board[0].id;
        g.check_invariants().unwrap();
        resolve(&mut g); // Main phase to beginning of combat.
        resolve(&mut g); // Beginning of combat to declaration.
        g.apply(Player::One, Action::Attack(attacker)).unwrap();
        g.apply(Player::One, Action::FinishAttacks).unwrap();
        resolve(&mut g);
        g.apply(Player::Two, Action::Block { attacker, blocker })
            .unwrap();
        g.apply(Player::Two, Action::FinishBlocks).unwrap();
        g.apply(Player::One, Action::Pass).unwrap();
        let mana = matches!(name, "Llanowar Elves" | "Elvish Mystic");
        g.apply(
            Player::Two,
            Action::Activate {
                source: blocker,
                payment: interaction::ManaPool::empty(),
                targets: if mana {
                    Targets::None
                } else {
                    Targets::One(Target::Player(Player::One))
                },
            },
        )
        .unwrap();
        assert!(g.permanent(Player::Two, blocker).unwrap().tapped);
        assert_eq!(g.combat[0].blockers, vec![blocker]);
        assert!(g.combat[0].blocked);
        if mana {
            assert!(g.stack.is_empty());
            assert_eq!(g.mana[1].amounts[4], 1);
        } else {
            resolve(&mut g);
            assert_eq!(g.seats[0].life, 19);
        }
        g.check_invariants().unwrap();
        resolve(&mut g); // Close the after-blockers window.
        while g.phase == Phase::Damage && g.priority_point.is_none() {
            g.apply(Player::One, Action::Assign { attacker, blocker })
                .unwrap();
        }
        assert!(g.permanent(Player::One, attacker).is_none());
        assert!(g.permanent(Player::Two, blocker).is_none());
        assert!(g.seats[0].graveyard.contains(&card("Azure Mage")));
        assert!(g.seats[1].graveyard.contains(&card(name)));
        assert_eq!(g.seats[1].life, 20);
        g.check_invariants().unwrap();
    }
}

#[test]
fn activated_fixture_complete_games_replay_information_and_atomicity() {
    assert!(Deck::parse("activated_internal").is_err());
    assert_eq!(Deck::ActivatedFixture.cards().len(), 40);
    let mut activations = 0;
    for other in [
        Deck::Green,
        Deck::White,
        Deck::RegistryFixture,
        Deck::ReachFixture,
        Deck::FlyingFixture,
        Deck::HasteFixture,
        Deck::StrikeFixture,
        Deck::VenomFixture,
        Deck::RaptorFixture,
        Deck::StackFixture,
        Deck::SpellFixture,
        Deck::ActivatedFixture,
    ] {
        for decks in [
            [Deck::ActivatedFixture, other],
            [other, Deck::ActivatedFixture],
        ] {
            for seed in 0..2 {
                let mut g = Game::new(seed, decks);
                let mut replay = g.clone();
                for _ in 0..12000 {
                    g.check_invariants().unwrap();
                    if g.outcome().is_some() {
                        break;
                    }
                    let actor = g.actor();
                    let view = g.observe(actor);
                    let action = view
                        .actions
                        .iter()
                        .find(|action| match action {
                            Action::Activate {
                                targets: Targets::None,
                                ..
                            } => true,
                            Action::Activate {
                                targets: Targets::One(Target::Player(target)),
                                ..
                            } => *target == actor.other(),
                            _ => false,
                        })
                        .cloned()
                        .or_else(|| bot(&view))
                        .unwrap();
                    if matches!(action, Action::Activate { .. }) {
                        activations += 1;
                    }
                    assert!(g.observe(actor.other()).actions.is_empty());
                    let before = g.clone();
                    assert!(g.apply(actor.other(), action.clone()).is_err());
                    assert_eq!(g, before);
                    g.apply(actor, action.clone()).unwrap();
                    replay.apply(actor, action).unwrap();
                    assert_eq!(g, replay);
                }
                assert!(g.outcome().is_some(), "incomplete game {seed} {decks:?}");
            }
        }
    }
    assert!(activations > 0);
}
