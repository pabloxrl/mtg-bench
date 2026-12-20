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
