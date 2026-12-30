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
        plus_one_counters: 0,
        token: None,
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

#[test]
fn captured_triggers_place_before_priority_and_resolve_without_source() {
    let mut g = ready();
    let definition = card("Archivist");
    let event = |controller| triggers::Captured {
        source: triggers::Source {
            object: 79,
            card: definition,
            controller,
        },
        event: triggers::EventKind::Dies,
        program: spells::Program::draw(1),
    };
    g.triggers = triggers::Batch::new(Player::One, vec![event(Player::Two), event(Player::One)]);
    let before = g.clone();
    assert!(g.apply(Player::One, Action::Pass).is_err());
    assert!(g
        .apply(
            Player::One,
            Action::PlaceTrigger {
                index: 0,
                targets: Targets::None
            }
        )
        .is_err());
    assert_eq!(g, before);
    g.apply(
        Player::One,
        Action::PlaceTrigger {
            index: 1,
            targets: Targets::None,
        },
    )
    .unwrap();
    assert_eq!(g.actor(), Player::Two);
    assert_eq!(g.observe(Player::One).actions, vec![]);
    g.apply(
        Player::Two,
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::None,
        },
    )
    .unwrap();
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.stack.len(), 2);
    let hands = [g.seats[0].hand.len(), g.seats[1].hand.len()];
    let graves = [g.seats[0].graveyard.clone(), g.seats[1].graveyard.clone()];
    resolve(&mut g);
    assert_eq!(g.seats[1].hand.len(), hands[1] + 1);
    assert_eq!(g.seats[0].hand.len(), hands[0]);
    resolve(&mut g);
    assert_eq!(g.seats[0].hand.len(), hands[0] + 1);
    assert_eq!(
        [g.seats[0].graveyard.clone(), g.seats[1].graveyard.clone()],
        graves
    );
}

#[test]
fn repeated_triggers_remain_separate_stack_objects_and_replay_exactly() {
    let mut g = ready();
    let captured = triggers::Captured {
        source: triggers::Source {
            object: 79,
            card: card("Archivist"),
            controller: Player::One,
        },
        event: triggers::EventKind::Dies,
        program: spells::Program::draw(1),
    };
    g.triggers = triggers::Batch::new(Player::One, vec![captured, captured]);
    let mut replay = g.clone();
    let hand = g.seats[0].hand.len();
    for action in [
        Action::PlaceTrigger {
            index: 1,
            targets: Targets::None,
        },
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::None,
        },
    ] {
        let actor = g.actor();
        g.apply(actor, action.clone()).unwrap();
        replay.apply(actor, action).unwrap();
        assert_eq!(g, replay);
    }
    assert_eq!(g.stack.len(), 2);
    for resolved in 1..=2 {
        for _ in 0..2 {
            let actor = g.actor();
            g.apply(actor, Action::Pass).unwrap();
            replay.apply(actor, Action::Pass).unwrap();
            assert_eq!(g, replay);
        }
        assert_eq!(g.seats[0].hand.len(), hand + resolved);
        assert_eq!(g.stack.len(), 2 - resolved);
    }
}

#[test]
fn trigger_targets_are_chosen_at_placement_and_rechecked_at_resolution() {
    let mut g = ready();
    g.triggers = triggers::Batch::new(
        Player::One,
        vec![triggers::Captured {
            source: triggers::Source {
                object: 79,
                card: card("Archivist"),
                controller: Player::One,
            },
            event: triggers::EventKind::Dies,
            program: spells::Program::destroy(spells::CreatureFilter::Any),
        }],
    );
    assert!(g
        .legal_actions()
        .contains(&Action::RemoveUnplaceableTrigger(0)));
    let target = creature(&mut g, Player::Two, "Goblin Chariot");
    assert!(!g
        .legal_actions()
        .contains(&Action::RemoveUnplaceableTrigger(0)));
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::PlaceTrigger {
                index: 0,
                targets: Targets::One(Target::Player(Player::Two))
            }
        )
        .is_err());
    assert_eq!(g, before);
    g.apply(
        Player::One,
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::One(target),
        },
    )
    .unwrap();
    g.seats[1].board.clear();
    let replacement = creature(&mut g, Player::Two, "Goblin Chariot");
    assert_ne!(target, replacement);
    resolve(&mut g);
    assert_eq!(g.seats[1].board.len(), 1);
    assert!(g.stack.is_empty());
}

#[test]
fn trigger_without_legal_targets_is_removed_without_resolving() {
    let mut g = ready();
    let mut program = spells::Program::destroy(spells::CreatureFilter::Any);
    program.second = Some(spells::Instruction::Draw {
        player: spells::PlayerBinding::Controller,
        amount: spells::Quantity::Fixed(1),
    });
    g.triggers = triggers::Batch::new(
        Player::One,
        vec![triggers::Captured {
            source: triggers::Source {
                object: 79,
                card: card("Archivist"),
                controller: Player::One,
            },
            event: triggers::EventKind::Dies,
            program,
        }],
    );
    let hand = g.seats[0].hand.clone();
    g.apply(Player::One, Action::RemoveUnplaceableTrigger(0))
        .unwrap();
    assert!(g.triggers.pending().is_empty());
    assert!(g.stack.is_empty());
    assert_eq!(g.seats[0].hand, hand);
}

#[test]
fn pending_trigger_observations_preserve_information_boundaries_and_clone_isolation() {
    let mut g = ready();
    let captured = triggers::Captured {
        source: triggers::Source {
            object: 79,
            card: card("Archivist"),
            controller: Player::One,
        },
        event: triggers::EventKind::Dies,
        program: spells::Program::draw(1),
    };
    g.triggers = triggers::Batch::new(Player::One, vec![captured, captured]);
    for viewer in [Player::One, Player::Two] {
        let observed = g.observe(viewer);
        assert_eq!(observed.triggers.pending(), &[captured, captured]);
        assert_eq!(observed.actions.is_empty(), viewer != g.actor());
        let mut hidden = g.clone();
        let opponent = viewer.other().index();
        hidden.seats[opponent].hand.reverse();
        hidden.seats[opponent].hand[0] = card("Forest");
        hidden.seats[0].library.reverse();
        hidden.seats[1].library.reverse();
        hidden.rng ^= u64::MAX;
        assert_eq!(hidden.observe(viewer), observed);

        let mut detached = observed.clone();
        assert_eq!(detached.triggers.take(Player::One, 0), Some(captured));
        assert_eq!(detached.triggers.pending(), &[captured]);
        assert_eq!(g.observe(viewer), observed);
    }
}

#[test]
fn simultaneous_trigger_choices_resolve_in_apnap_stack_order_above_existing_objects() {
    for active in [Player::One, Player::Two] {
        let mut g = ready();
        g.active = active;
        g.actor = active;
        g.priority = interaction::PriorityWindow::new(active);
        let other = active.other();
        let captured = |controller, object, amount| triggers::Captured {
            source: triggers::Source {
                object,
                card: card("Archivist"),
                controller,
            },
            event: triggers::EventKind::Dies,
            program: spells::Program::draw(amount),
        };
        let events = [
            captured(other, 76, 1),
            captured(active, 77, 1),
            captured(other, 78, 2),
            captured(active, 79, 2),
        ];
        let existing = StackSpell {
            ability: Some((75, spells::Program::draw(1))),
            targets: Targets::None,
            card: card("Archivist"),
            controller: active,
        };
        g.stack.push(existing.clone());
        g.triggers = triggers::Batch::new(active, events.to_vec());
        let mut replay = g.clone();
        for (controller, index) in [(active, 3), (active, 1), (other, 0), (other, 0)] {
            assert_eq!(g.actor(), controller);
            // No priority pass may interleave with either controller's choices.
            let before = g.clone();
            assert!(g.apply(controller, Action::Pass).is_err());
            assert_eq!(g, before);
            let action = Action::PlaceTrigger {
                index,
                targets: Targets::None,
            };
            g.apply(controller, action.clone()).unwrap();
            replay.apply(controller, action).unwrap();
            assert_eq!(g, replay);
        }
        assert_eq!(g.stack[0], existing);
        assert_eq!(g.actor(), active);
        assert!(g.triggers.pending().is_empty());
        let mut hands = [g.seats[0].hand.len(), g.seats[1].hand.len()];
        // Each controller selected their own order, then the stack reverses it.
        for (controller, amount) in [
            (other, 2),
            (other, 1),
            (active, 1),
            (active, 2),
            (active, 1),
        ] {
            for _ in 0..2 {
                let actor = g.actor();
                g.apply(actor, Action::Pass).unwrap();
                replay.apply(actor, Action::Pass).unwrap();
                assert_eq!(g, replay);
            }
            hands[controller.index()] += amount;
            assert_eq!([g.seats[0].hand.len(), g.seats[1].hand.len()], hands);
        }
        assert!(g.stack.is_empty());
    }
}

#[test]
fn counter_instruction_is_persistent_and_composes_with_temporary_modifiers() {
    let mut g = ready();
    let target = creature(&mut g, Player::One, "Grizzly Bears");
    let mut program = spells::Program::counters(2);
    program.second = Some(spells::Instruction::Modify {
        target: spells::TargetSlot::First,
        change: spells::Modification {
            power: -1,
            toughness: -1,
            grant: keywords::Keywords::NONE,
            duration: spells::Duration::UntilCleanup,
        },
    });
    assert!(program.valid());
    g.triggers = triggers::Batch::new(
        Player::One,
        vec![triggers::Captured {
            source: triggers::Source {
                object: 79,
                card: card("Archivist"),
                controller: Player::One,
            },
            event: triggers::EventKind::Dies,
            program,
        }],
    );
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::PlaceTrigger {
                index: 0,
                targets: Targets::One(Target::Player(Player::One)),
            }
        )
        .is_err());
    assert_eq!(g, before);
    g.apply(
        Player::One,
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::One(target),
        },
    )
    .unwrap();
    let mut replay = g.clone();
    for _ in 0..2 {
        let actor = g.actor();
        g.apply(actor, Action::Pass).unwrap();
        replay.apply(actor, Action::Pass).unwrap();
        assert_eq!(g, replay);
    }
    let p = &g.seats[0].board[0];
    assert_eq!((p.plus_one_counters, p.power(), p.toughness()), (2, 3, 3));
    assert_eq!(g.observe(Player::Two).boards[0][0].plus_one_counters, 2);
    g.seats[0].board[0].damage = 2;
    g.remove_lethal_with_triggers(&[false; OBJECT_CAPACITY]);
    assert_eq!(g.seats[0].board.len(), 1);
    g.seats[0].hand.clear();
    g.cleanup();
    let p = &g.seats[0].board[0];
    assert_eq!(
        (p.plus_one_counters, p.power(), p.toughness(), p.damage),
        (2, 4, 4, 0)
    );
    assert_eq!(p.temporary, spells::Temporary::NONE);
}

#[test]
fn counter_program_rechecks_object_identity_and_rejects_bad_shapes() {
    for amount in [0, 5, u16::MAX] {
        assert!(!spells::Program::counters(amount).valid());
    }
    let mut program = spells::Program::counters(1);
    program.targets = spells::TargetChoices::One(spells::TargetFilter::AnyTarget);
    assert!(!program.valid());
    let mut g = ready();
    let old = creature(&mut g, Player::One, "Grizzly Bears");
    let original_card = g.seats[0].board[0].card;
    g.stack.push(StackSpell {
        ability: Some((79, spells::Program::counters(1))),
        targets: Targets::One(old),
        card: card("Archivist"),
        controller: Player::One,
    });
    // A vanished target cannot transfer its counters to a later object with
    // the same definition. Object replacement here is scenario setup only.
    g.seats[0].board.clear();
    let new = creature(&mut g, Player::One, "Grizzly Bears");
    assert_ne!(old, new);
    assert_eq!(g.seats[0].board[0].card, original_card);
    resolve(&mut g);
    assert_eq!(g.seats[0].board[0].plus_one_counters, 0);
    assert_eq!(g.seats[0].board[0].power(), 2);
}

#[test]
fn actual_creature_entry_initializes_counters_per_object() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Grizzly Bears"); 2];
    g.mana[0].amounts[4] = 4;
    for _ in 0..2 {
        let cast = g
            .legal_actions()
            .into_iter()
            .find(|action| matches!(action, Action::CastPaid { hand: 0, .. }))
            .unwrap();
        g.apply(Player::One, cast).unwrap();
        resolve(&mut g);
        assert_eq!(g.seats[0].board.last().unwrap().plus_one_counters, 0);
        if g.seats[0].board.len() == 1 {
            let id = g.seats[0].board[0].id;
            g.stack.push(StackSpell {
                ability: Some((79, spells::Program::counters(2))),
                targets: Targets::One(Target::Creature(id)),
                card: card("Archivist"),
                controller: Player::One,
            });
            resolve(&mut g);
            assert_eq!(g.seats[0].board[0].plus_one_counters, 2);
        }
    }
    assert_ne!(g.seats[0].board[0].id, g.seats[0].board[1].id);
    assert_eq!(g.seats[0].board[0].card, g.seats[0].board[1].card);
    assert_eq!(g.seats[0].board[0].plus_one_counters, 2);
    assert_eq!(g.seats[0].board[1].plus_one_counters, 0);
}

#[test]
fn counter_after_temporary_reduction_finishes_before_lethal_cleanup() {
    let mut g = ready();
    let target = creature(&mut g, Player::One, "Grizzly Bears");
    let mut program = spells::Program::modify(0, -2, keywords::Keywords::NONE);
    program.second = Some(spells::Instruction::AddCounters {
        target: spells::TargetSlot::First,
        amount: spells::Quantity::Fixed(1),
    });
    assert!(program.valid());
    g.stack.push(StackSpell {
        ability: Some((79, program)),
        targets: Targets::One(target),
        card: card("Archivist"),
        controller: Player::One,
    });
    resolve(&mut g);
    // Toughness becomes zero during the first instruction, then one during
    // the second. State-based actions occur after the whole program.
    assert_eq!(g.seats[0].board.len(), 1);
    assert_eq!(g.seats[0].board[0].plus_one_counters, 1);
    assert_eq!(g.seats[0].board[0].toughness(), 1);
    assert!(!g.seats[0].graveyard.contains(&card("Grizzly Bears")));
}

fn trigger_ready() -> Game {
    let mut g = Game::new(1, [Deck::TriggeredFixture, Deck::StackFixture]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    resolve(&mut g);
    g
}

// Move a physical copy within the complete fixture, preserving inventory.
fn into_hand(g: &mut Game, owner: Player, name: &str) {
    let seat = &mut g.seats[owner.index()];
    if !seat.hand.contains(&card(name)) {
        let index = seat.library.iter().position(|c| *c == card(name)).unwrap();
        seat.hand.push(seat.library.remove(index));
    }
}

fn cast_creature(g: &mut Game, name: &str) {
    let view = g.observe(g.actor());
    let action = view
        .actions
        .iter()
        .find(|action| match action {
            Action::CastPaid { hand, .. } => view.hand[*hand] == card(name),
            _ => false,
        })
        .expect("legal creature cast")
        .clone();
    g.apply(g.actor(), action).unwrap();
    resolve(g);
}

#[test]
fn real_entry_and_death_draw_triggers_survive_their_source() {
    for (name, removal, enters) in [
        ("Elvish Visionary", "Shock", true),
        ("Feral Prowler", "Lightning Strike", false),
    ] {
        let mut g = trigger_ready();
        into_hand(&mut g, Player::One, name);
        into_hand(&mut g, Player::Two, removal);
        g.mana[0].amounts[4] = 2;
        g.mana[1] = pay(2);
        cast_creature(&mut g, name);
        let id = g.seats[0].board.last().unwrap().id;
        assert_eq!(g.triggers.pending().len(), usize::from(enters));
        if enters {
            let before = g.clone();
            assert!(g.apply(Player::One, Action::Pass).is_err());
            assert_eq!(g, before);
            g.apply(
                Player::One,
                Action::PlaceTrigger {
                    index: 0,
                    targets: Targets::None,
                },
            )
            .unwrap();
        }
        g.apply(Player::One, Action::Pass).unwrap();
        cast(&mut g, removal, Targets::One(Target::Creature(id)));
        resolve(&mut g);
        assert!(g.permanent(Player::One, id).is_none());
        assert!(g.seats[0].graveyard.contains(&card(name)));
        if !enters {
            assert_eq!(g.triggers.pending().len(), 1);
            let event = g.triggers.pending()[0];
            assert_eq!(event.source.object, id);
            assert_eq!(event.source.controller, Player::One);
            assert_eq!(event.event, triggers::EventKind::Dies);
            g.apply(
                Player::One,
                Action::PlaceTrigger {
                    index: 0,
                    targets: Targets::None,
                },
            )
            .unwrap();
        }
        let hand = g.seats[0].hand.len();
        let library = g.seats[0].library.len();
        let mut replay = g.clone();
        resolve(&mut g);
        resolve(&mut replay);
        assert_eq!(g, replay);
        assert_eq!(g.seats[0].hand.len(), hand + 1);
        assert_eq!(g.seats[0].library.len(), library - 1);
        assert!(g.triggers.pending().is_empty());
        g.check_invariants().unwrap();
    }
}

#[test]
fn real_counter_trigger_and_spell_share_persistent_object_state() {
    let mut g = trigger_ready();
    for name in ["Grizzly Bears", "Ironshell Beetle", "Battlegrowth"] {
        into_hand(&mut g, Player::One, name);
    }
    into_hand(&mut g, Player::Two, "Shock");
    g.mana[0].amounts[4] = 5;
    g.mana[1] = pay(1);
    cast_creature(&mut g, "Grizzly Bears");
    let bear = g.seats[0].board.last().unwrap().id;
    cast_creature(&mut g, "Ironshell Beetle");
    let beetle = g.seats[0].board.last().unwrap().id;
    // Targets are chosen only after the Beetle exists; self-target is legal.
    assert!(g.legal_actions().contains(&Action::PlaceTrigger {
        index: 0,
        targets: Targets::One(Target::Creature(beetle))
    }));
    g.apply(
        Player::One,
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::One(Target::Creature(bear)),
        },
    )
    .unwrap();
    g.apply(Player::One, Action::Pass).unwrap();
    cast(&mut g, "Shock", Targets::One(Target::Creature(beetle)));
    resolve(&mut g);
    assert!(g.permanent(Player::One, beetle).is_none());
    resolve(&mut g);
    assert_eq!(g.permanent(Player::One, bear).unwrap().plus_one_counters, 1);
    cast(&mut g, "Battlegrowth", Targets::One(Target::Creature(bear)));
    resolve(&mut g);
    let permanent = g.permanent(Player::One, bear).unwrap();
    assert_eq!(
        (
            permanent.plus_one_counters,
            permanent.power(),
            permanent.toughness()
        ),
        (2, 4, 4)
    );
    g.check_invariants().unwrap();
    assert!(Deck::parse("triggered_internal").is_err());
    assert_eq!(Deck::TriggeredFixture.cards().len(), 40);
}

#[test]
fn triggered_fixture_complete_games_replay_information_and_atomicity() {
    let mut placed = 0;
    let mut counters = 0;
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
        Deck::TriggeredFixture,
        Deck::EffectsFixture,
    ] {
        for decks in [
            [Deck::TriggeredFixture, other],
            [other, Deck::TriggeredFixture],
        ] {
            for seed in 0..2 {
                let mut game = Game::new(seed, decks);
                let mut replay = game.clone();
                for _ in 0..12000 {
                    game.check_invariants().unwrap();
                    if game.outcome().is_some() {
                        break;
                    }
                    let actor = game.actor();
                    let view = game.observe(actor);
                    let action = bot(&view).unwrap();
                    if matches!(action, Action::PlaceTrigger { .. }) {
                        placed += 1;
                    }
                    counters += game
                        .seats
                        .iter()
                        .flat_map(|s| &s.board)
                        .filter(|p| p.plus_one_counters > 0)
                        .count();
                    assert!(game.observe(actor.other()).actions.is_empty());
                    let before = game.clone();
                    assert!(game.apply(actor.other(), action.clone()).is_err());
                    assert_eq!(game, before);
                    game.apply(actor, action.clone()).unwrap();
                    replay.apply(actor, action).unwrap();
                    assert_eq!(game, replay);
                }
                assert!(game.outcome().is_some(), "incomplete game {seed} {decks:?}");
            }
        }
    }
    assert!(placed > 0);
    assert!(counters > 0);
}

#[test]
fn dawn_elemental_prevents_real_spells_but_not_destruction() {
    for (other, spell, payment, destroyed) in [
        (Deck::StackFixture, "Shock", pay(1), false),
        (Deck::StackFixture, "Lightning Strike", pay(2), false),
        (
            Deck::SpellFixture,
            "Vengeance",
            interaction::ManaPool {
                amounts: [4, 0, 0, 0, 0, 0],
            },
            true,
        ),
    ] {
        let mut g = Game::new(1, [Deck::EffectsFixture, other]);
        g.apply(Player::One, Action::Keep).unwrap();
        g.apply(Player::Two, Action::Keep).unwrap();
        resolve(&mut g);
        into_hand(&mut g, Player::One, "Dawn Elemental");
        into_hand(&mut g, Player::Two, spell);
        g.mana[0].amounts[0] = 4;
        cast_creature(&mut g, "Dawn Elemental");
        let id = g.seats[0].board.last().unwrap().id;
        assert!(g.seats[0].board.last().unwrap().keywords().flying);
        // Vengeance's native target condition is tested independently of damage.
        if destroyed {
            g.seats[0].board.last_mut().unwrap().tapped = true;
        }
        if destroyed {
            // Vengeance is a sorcery: advance actual turns to its controller's
            // main phase rather than granting an illegal response window.
            while g.active != Player::Two || g.priority_point.is_some() {
                let actor = g.actor();
                let action = bot(&g.observe(actor)).unwrap();
                g.apply(actor, action).unwrap();
            }
        } else {
            g.apply(Player::One, Action::Pass).unwrap();
        }
        g.mana[1] = payment;
        cast(&mut g, spell, Targets::One(Target::Creature(id)));
        let mut replay = g.clone();
        resolve(&mut g);
        resolve(&mut replay);
        assert_eq!(g, replay);
        if destroyed {
            assert!(g.permanent(Player::One, id).is_none());
            assert!(g.seats[0].graveyard.contains(&card("Dawn Elemental")));
        } else {
            assert_eq!(g.permanent(Player::One, id).unwrap().damage, 0);
        }
        g.check_invariants().unwrap();
    }
}

fn fixture_permanent(g: &mut Game, owner: Player, name: &str) -> u8 {
    into_hand(g, owner, name);
    let hand = &mut g.seats[owner.index()].hand;
    let index = hand.iter().position(|c| *c == card(name)).unwrap();
    hand.remove(index);
    let Target::Creature(id) = creature(g, owner, name) else {
        unreachable!()
    };
    id
}

#[test]
fn prevention_precedes_lifelink_deathtouch_and_both_strike_steps() {
    for (deck, source, double) in [
        (Deck::StrikeFixture, "Daybreak Chaplain", false),
        (Deck::VenomFixture, "Sedge Scorpion", false),
        (Deck::StrikeFixture, "Fencing Ace", true),
    ] {
        let mut g = Game::new(1, [deck, Deck::EffectsFixture]);
        let attacker = fixture_permanent(&mut g, Player::One, source);
        let blocker = fixture_permanent(&mut g, Player::Two, "Dawn Elemental");
        g.combat = vec![Combat {
            attacker,
            blockers: vec![blocker],
            blocked: true,
            assigned: vec![1],
            assigned_player: 0,
        }];
        g.begin_damage();
        assert_eq!(g.first_damage_step, double);
        g.resolve_damage_step();
        assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 0);
        if double {
            assert!(g.permanent(Player::One, attacker).is_some());
            g.first_damage_step = false;
            g.resolve_damage_step();
            assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 0);
        }
        assert!(g.permanent(Player::One, attacker).is_none());
        assert_eq!(g.seats[0].life, 20, "prevented damage grants no lifelink");
        g.check_invariants().unwrap();
    }
}

#[test]
fn prevention_does_not_reduce_trample_assignment_requirement() {
    let mut g = Game::new(1, [Deck::VenomFixture, Deck::EffectsFixture]);
    let attacker = fixture_permanent(&mut g, Player::One, "Stampeding Rhino");
    let blocker = fixture_permanent(&mut g, Player::Two, "Dawn Elemental");
    g.combat = vec![Combat {
        attacker,
        blockers: vec![blocker],
        blocked: true,
        assigned: vec![3],
        assigned_player: 1,
    }];
    g.begin_damage();
    g.resolve_damage_step();
    assert_eq!(g.seats[1].life, 19);
    assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 0);
    assert_eq!(g.permanent(Player::One, attacker).unwrap().damage, 3);
    g.check_invariants().unwrap();
}

#[test]
fn effects_fixture_complete_games_replay_information_and_atomicity() {
    let mut protected = 0;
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
        Deck::TriggeredFixture,
        Deck::EffectsFixture,
    ] {
        for decks in [[Deck::EffectsFixture, other], [other, Deck::EffectsFixture]] {
            for seed in 0..2 {
                let mut game = Game::new(seed, decks);
                let mut replay = game.clone();
                for _ in 0..12000 {
                    game.check_invariants().unwrap();
                    if game.outcome().is_some() {
                        break;
                    }
                    let actor = game.actor();
                    let view = game.observe(actor);
                    let action = bot(&view).unwrap();
                    protected += game
                        .seats
                        .iter()
                        .flat_map(|s| &s.board)
                        .filter(|p| p.card == card("Dawn Elemental"))
                        .count();
                    assert!(game.observe(actor.other()).actions.is_empty());
                    let before = game.clone();
                    assert!(game.apply(actor.other(), action.clone()).is_err());
                    assert_eq!(game, before);
                    game.apply(actor, action.clone()).unwrap();
                    replay.apply(actor, action).unwrap();
                    assert_eq!(game, replay);
                }
                assert!(game.outcome().is_some(), "incomplete game {seed} {decks:?}");
            }
        }
    }
    assert!(protected > 0);
    assert!(Deck::parse("effects_internal").is_err());
    assert_eq!(Deck::EffectsFixture.cards().len(), 40);
}

#[test]
fn static_graveyard_trample_and_deathtouch_assign_before_prevention() {
    let mut g = Game::new(1, [Deck::VenomFixture, Deck::EffectsFixture]);
    let attacker = fixture_permanent(&mut g, Player::One, "Greater Basilisk");
    let blocker = fixture_permanent(&mut g, Player::Two, "Dawn Elemental");
    assert!(!g.attacker_trample(card("Greater Basilisk")));
    into_hand(&mut g, Player::One, "Brawn");
    let index = g.seats[0]
        .hand
        .iter()
        .position(|c| *c == card("Brawn"))
        .unwrap();
    let brawn = g.seats[0].hand.remove(index);
    g.seats[0].graveyard.push(brawn);
    assert!(!g.attacker_trample(card("Greater Basilisk")));
    fixture_permanent(&mut g, Player::One, "Forest");
    assert!(g.attacker_trample(card("Greater Basilisk")));
    // Deathtouch makes one assigned damage lethal for trample assignment.
    // Prevention is applied later, so two damage still reaches the player.
    g.combat = vec![Combat {
        attacker,
        blockers: vec![blocker],
        blocked: true,
        assigned: vec![1],
        assigned_player: 2,
    }];
    g.begin_damage();
    g.resolve_damage_step();
    assert_eq!(g.seats[1].life, 18);
    assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 0);
    assert_eq!(g.permanent(Player::One, attacker).unwrap().damage, 3);
    g.check_invariants().unwrap();
}

#[test]
fn real_counter_spell_preserves_prevention_and_intrinsic_flying() {
    let mut g = Game::new(1, [Deck::EffectsFixture, Deck::TriggeredFixture]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    resolve(&mut g);
    into_hand(&mut g, Player::One, "Dawn Elemental");
    into_hand(&mut g, Player::Two, "Battlegrowth");
    g.mana[0].amounts[0] = 4;
    g.mana[1].amounts[4] = 1;
    cast_creature(&mut g, "Dawn Elemental");
    let id = g.seats[0].board.last().unwrap().id;
    g.apply(Player::One, Action::Pass).unwrap();
    cast(&mut g, "Battlegrowth", Targets::One(Target::Creature(id)));
    resolve(&mut g);
    let dawn = g.permanent(Player::One, id).unwrap();
    assert_eq!(
        (dawn.plus_one_counters, dawn.power(), dawn.toughness()),
        (1, 4, 4)
    );
    assert!(dawn.keywords().flying);
    assert_eq!(dawn.damage_after_prevention(4), 0);
    g.check_invariants().unwrap();
}

#[test]
fn real_token_spells_create_typed_fresh_objects_and_leave_only_the_spell_in_graveyard() {
    for (name, definition, color) in [
        ("Raise the Alarm", tokens::Definition::Soldier, Color::White),
        ("Dragon Fodder", tokens::Definition::Goblin, Color::Red),
    ] {
        let mut g = Game::new(1, [Deck::EffectsFixture; 2]);
        g.apply(Player::One, Action::Keep).unwrap();
        g.apply(Player::Two, Action::Keep).unwrap();
        resolve(&mut g);
        into_hand(&mut g, Player::One, name);
        g.mana[0].amounts = [2, 0, 0, 2, 0, 0];
        let next = g.next_id;
        let view = g.observe(g.actor());
        let action = view
            .actions
            .iter()
            .find(|action| {
                matches!(action,
            Action::CastPaid { hand, .. } if view.hand[*hand] == card(name))
            })
            .expect("legal untargeted token spell")
            .clone();
        g.apply(g.actor(), action).unwrap();
        assert!(g.seats[0].board.is_empty());
        resolve(&mut g);
        assert_eq!(g.next_id, next + 2);
        assert_eq!(g.seats[0].board.len(), 2);
        for (n, token) in g.seats[0].board.iter().enumerate() {
            assert_eq!(token.id, next + n as u8);
            assert_eq!(token.token, Some(definition));
            assert_eq!(token.color(), color);
            assert_eq!((token.power(), token.toughness()), (1, 1));
            assert!(!token.is_land());
            assert!(!token.keywords().flying);
            assert!(token.sick);
            assert_eq!(token.intrinsic_ability(), registry::Ability::Vanilla);
        }
        assert_eq!(g.seats[0].graveyard, vec![card(name)]);
        g.check_invariants().unwrap();
        // Both lethal tokens cease to exist. Their origin card is not duplicated
        // into the graveyard, and their fresh IDs remain consumed.
        for p in &mut g.seats[0].board {
            p.damage = 1;
        }
        g.remove_lethal_with_triggers(&[false; OBJECT_CAPACITY]);
        assert!(g.seats[0].board.is_empty());
        assert!(g.triggers.pending().is_empty());
        assert_eq!(g.next_id, next + 2);
        assert_eq!(g.seats[0].graveyard, vec![card(name)]);
        g.check_invariants().unwrap();
    }
}

#[test]
fn doomed_traveler_death_creates_flying_spirit_after_source_disappears_without_recursion() {
    let mut g = Game::new(1, [Deck::EffectsFixture, Deck::StackFixture]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    resolve(&mut g);
    into_hand(&mut g, Player::One, "Doomed Traveler");
    into_hand(&mut g, Player::Two, "Shock");
    g.mana[0].amounts[0] = 1;
    cast_creature(&mut g, "Doomed Traveler");
    let source = g.seats[0].board[0].id;
    assert!(!g.seats[0].board[0].keywords().flying);
    g.apply(Player::One, Action::Pass).unwrap();
    g.mana[1] = pay(1);
    cast(&mut g, "Shock", Targets::One(Target::Creature(source)));
    resolve(&mut g);
    assert!(g.seats[0].board.is_empty());
    let event = g.triggers.pending()[0];
    assert_eq!(event.source.object, source);
    assert_eq!(event.source.controller, Player::One);
    assert_eq!(event.source.card, card("Doomed Traveler"));
    g.apply(
        Player::One,
        Action::PlaceTrigger {
            index: 0,
            targets: Targets::None,
        },
    )
    .unwrap();
    resolve(&mut g);
    let spirit = &g.seats[0].board[0];
    assert_ne!(spirit.id, source);
    assert_eq!(spirit.token, Some(tokens::Definition::Spirit));
    assert_eq!(spirit.name(), "Spirit token");
    assert_eq!(spirit.color(), Color::White);
    assert!(spirit.keywords().flying);
    assert_eq!(spirit.intrinsic_ability(), registry::Ability::Vanilla);
    g.check_invariants().unwrap();
    // The second real removal must not recapture the originating card's death
    // ability. A token's characteristics come from its typed definition.
    let id = spirit.id;
    into_hand(&mut g, Player::Two, "Shock");
    g.apply(Player::One, Action::Pass).unwrap();
    g.mana[1] = pay(1);
    cast(&mut g, "Shock", Targets::One(Target::Creature(id)));
    resolve(&mut g);
    assert!(g.seats[0].board.is_empty());
    assert!(g.triggers.pending().is_empty());
    assert!(g.stack.is_empty());
    assert_eq!(g.seats[0].graveyard, vec![card("Doomed Traveler")]);
    g.check_invariants().unwrap();
}

#[test]
fn real_counter_spell_targets_a_token_and_cleanup_preserves_its_identity_and_counter() {
    let mut g = Game::new(1, [Deck::EffectsFixture, Deck::TriggeredFixture]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    resolve(&mut g);
    into_hand(&mut g, Player::One, "Raise the Alarm");
    g.mana[0].amounts[0] = 2;
    cast_creature(&mut g, "Raise the Alarm");
    let id = g.seats[0].board[0].id;
    into_hand(&mut g, Player::Two, "Battlegrowth");
    g.apply(Player::One, Action::Pass).unwrap();
    g.mana[1].amounts[4] = 1;
    cast(&mut g, "Battlegrowth", Targets::One(Target::Creature(id)));
    resolve(&mut g);
    let token = g.permanent(Player::One, id).unwrap();
    assert_eq!(
        (token.power(), token.toughness(), token.plus_one_counters),
        (2, 2, 1)
    );
    assert_eq!(token.token, Some(tokens::Definition::Soldier));
    assert_eq!(g.seats[0].board[1].plus_one_counters, 0);
    g.seats[0].clear_damage();
    let token = g.permanent(Player::One, id).unwrap();
    assert_eq!(
        (token.power(), token.toughness(), token.plus_one_counters),
        (2, 2, 1)
    );
    assert_eq!(token.token, Some(tokens::Definition::Soldier));
    g.check_invariants().unwrap();
}

#[test]
fn token_fixture_exceeds_old_object_capacity_without_losing_physical_cards() {
    let mut g = Game::new(4, [Deck::EffectsFixture; 2]);
    let mut largest_board = 0;
    let mut saw_pair = false;
    for _ in 0..20000 {
        g.check_invariants().unwrap();
        largest_board = largest_board
            .max(g.seats[0].board.len())
            .max(g.seats[1].board.len());
        if g.outcome().is_some() {
            break;
        }
        let actor = g.actor();
        let view = g.observe(actor);
        let main = actor == g.active
            && matches!(g.phase, Phase::Main1 | Phase::Main2)
            && g.priority_point.is_none()
            && g.stack.is_empty();
        let chosen = view
            .actions
            .iter()
            .find(|a| matches!(a, Action::Keep | Action::PlaceTrigger { .. }))
            .or_else(|| {
                view.actions
                    .iter()
                    .find(|a| matches!(a, Action::PlayLand(_)))
            })
            .or_else(|| {
                view.actions
                    .iter()
                    .find(|a| main && matches!(a, Action::ActivateMana(_)))
            })
            .or_else(|| {
                view.actions
                    .iter()
                    .find(|a| matches!(a, Action::CastPaid { .. }))
            })
            .or_else(|| {
                view.actions.iter().find(|a| {
                    matches!(
                        a,
                        Action::FinishAttacks | Action::FinishBlocks | Action::Pass
                    )
                })
            })
            .cloned()
            .or_else(|| bot(&view))
            .unwrap();
        // Exercise the preservation premises on a real, legal play prefix.
        let start = g.next_id;
        let mut seen = [false; OBJECT_CAPACITY];
        for permanent in g.seats.iter().flat_map(|seat| &seat.board) {
            assert!(permanent.id < start);
            assert!(!std::mem::replace(&mut seen[permanent.id as usize], true));
        }
        g.apply(actor, chosen).unwrap();
        if g.next_id == start + 2 {
            let pair = g.seats.iter().any(|seat| {
                seat.board.windows(2).any(|p| {
                    p[0].token.is_some()
                        && p[1].token.is_some()
                        && p[0].id == start
                        && p[1].id == start + 1
                })
            });
            saw_pair |= pair;
        }
    }
    assert!(saw_pair, "expected a reachable two-token allocation");
    assert!(g.outcome().is_some(), "passive token game must terminate");
    assert!(
        largest_board > 40,
        "fixture did not exercise a token-expanded board: {largest_board}"
    );
    assert!(
        g.next_id > 80,
        "fixture did not cross the old global identity bound: {}",
        g.next_id
    );
    assert!(usize::from(g.next_id) <= OBJECT_CAPACITY);
}
