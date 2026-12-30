use super::*;
fn ready() -> Game {
    let mut g = Game::new(42, [Deck::Green, Deck::White]);
    g.apply_quiet(Player::One, Action::Keep).unwrap();
    g.apply_quiet(Player::Two, Action::Keep).unwrap();
    g
}
// Complete one quiet window with both players' actual decisions.
fn pass_window(g: &mut Game, first: Player) {
    g.apply(first, Action::Pass).unwrap();
    g.apply(first.other(), Action::Pass).unwrap();
    quiet_windows(g);
}
// Older mechanic fixtures choose no responses. Every omitted quiet-window
// decision is executed through the real runtime; focused priority tests below
// use apply directly to inspect the intermediate states.
fn quiet_windows(g: &mut Game) {
    while g.priority_point.is_some() && g.outcome().is_none() {
        g.apply(g.actor(), Action::Pass).unwrap();
    }
}
impl Game {
    fn apply_quiet(&mut self, player: Player, action: Action) -> Result<(), ActionError> {
        self.apply(player, action)?;
        quiet_windows(self);
        Ok(())
    }
}
fn card(n: &str) -> Card {
    Card::named(n).unwrap()
}
fn put(g: &mut Game, p: Player, n: &str) -> u8 {
    let id = g.next_id;
    g.next_id += 1;
    g.seats[p.index()].board.push(Permanent {
        id,
        card: card(n),
        tapped: false,
        sick: false,
        damage: 0,
        plus_one_counters: 0,
        token: None,
        temporary: spells::Temporary::NONE,
    });
    id
}
#[test]
fn catalog_and_decks() {
    assert!(Card::named("Black Lotus").is_err());
    assert!(Deck::parse("blue").is_err());
    for d in [Deck::Green, Deck::White, Deck::RegistryFixture] {
        let cs = d.cards();
        assert_eq!(cs.len(), 40);
        assert_eq!(cs.iter().filter(|c| c.is_land()).count(), 16);
        for c in cs.iter().filter(|c| !c.is_land()) {
            assert_eq!(cs.iter().filter(|x| *x == c).count(), 4);
        }
    }
    assert_eq!(card("Rumbling Baloth").facts().colored, 2);
    assert_eq!(card("Vastwood Gorger").facts().toughness, 6);
}
#[test]
fn mulligan_rounds_bottom_order_and_zero() {
    let mut g = Game::new(7, [Deck::Green, Deck::White]);
    let original = g.seats[0].hand.clone();
    g.apply_quiet(Player::One, Action::Mulligan).unwrap();
    assert_eq!(g.seats[0].hand, original);
    g.apply_quiet(Player::Two, Action::Keep).unwrap();
    assert_eq!(g.phase, Phase::Bottom);
    let c = g.seats[0].hand[2];
    g.apply_quiet(Player::One, Action::Bottom(2)).unwrap();
    assert_eq!(g.seats[0].library[0], c);
    assert_eq!(g.seats[0].hand.len(), 6);
    for count in 2..=7 {
        g.apply_quiet(Player::One, Action::Mulligan).unwrap();
        assert_eq!(g.seats[0].hand.len(), 7);
        let chosen = g.seats[0].hand[..count].to_vec();
        for _ in 0..count {
            g.apply_quiet(Player::One, Action::Bottom(0)).unwrap();
        }
        assert_eq!(&g.seats[0].library[..count], chosen.as_slice());
        assert_eq!(g.seats[0].hand.len(), 7 - count);
        g.check_invariants().unwrap();
    }
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Mulligan).is_err());
    assert_eq!(g, before);
    g.apply_quiet(Player::One, Action::Keep).unwrap();
    assert_eq!(g.phase, Phase::Main1);
    assert_eq!(g.seats[0].hand.len(), 0);
}
#[test]
fn both_mulligan_then_keep() {
    let mut g = Game::new(1, [Deck::White, Deck::Green]);
    for p in [Player::One, Player::Two] {
        g.apply_quiet(p, Action::Mulligan).unwrap();
    }
    for p in [Player::One, Player::Two] {
        assert_eq!(g.actor(), p);
        g.apply_quiet(p, Action::Bottom(0)).unwrap();
    }
    for p in [Player::One, Player::Two] {
        g.apply_quiet(p, Action::Keep).unwrap();
    }
    assert_eq!(g.seats.each_ref().map(|s| s.hand.len()), [6, 6]);
    g.check_invariants().unwrap();
}
#[test]
fn mana_land_sickness_and_untap() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Forest"), card("Forest"), card("Rumbling Baloth")];
    g.apply_quiet(Player::One, Action::PlayLand(0)).unwrap();
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::PlayLand(0)).is_err());
    assert_eq!(before, g);
    put(&mut g, Player::One, "Plains");
    put(&mut g, Player::One, "Plains");
    put(&mut g, Player::One, "Plains");
    assert!(g
        .apply(
            Player::One,
            Action::CastPaid {
                hand: 1,
                payment: interaction::ManaPool::empty()
            }
        )
        .is_err());
    put(&mut g, Player::One, "Forest");
    for id in [0, 1, 2, 4] {
        g.apply_quiet(Player::One, Action::ActivateMana(id))
            .unwrap();
    }
    g.apply_quiet(
        Player::One,
        Action::CastPaid {
            hand: 1,
            payment: interaction::ManaPool {
                amounts: [2, 0, 0, 0, 2, 0],
            },
        },
    )
    .unwrap();
    assert_eq!(g.stack.len(), 1);
    pass_window(&mut g, Player::One);
    assert!(g.stack.is_empty());
    assert_eq!(g.seats[0].board.iter().filter(|p| p.tapped).count(), 4);
    let creature = g.seats[0].board.last().unwrap().id;
    pass_window(&mut g, Player::One);
    assert!(!g.legal_actions().contains(&Action::Attack(creature)));
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    pass_window(&mut g, Player::One);
    pass_window(&mut g, Player::Two);
    g.apply_quiet(Player::Two, Action::FinishAttacks).unwrap();
    pass_window(&mut g, Player::Two);
    g.apply_quiet(Player::Two, Action::Discard(0)).unwrap();
    assert!(g.seats[0].board.iter().all(|p| !p.tapped && !p.sick));
    pass_window(&mut g, Player::One);
    assert!(g.legal_actions().contains(&Action::Attack(creature)));
}
fn combat_setup() -> (Game, u8, u8, u8) {
    let mut g = ready();
    g.seats[0].board.clear();
    g.seats[1].board.clear();
    let a = put(&mut g, Player::One, "Rumbling Baloth");
    let b = put(&mut g, Player::Two, "Silvercoat Lion");
    let c = put(&mut g, Player::Two, "Silvercoat Lion");
    pass_window(&mut g, Player::One);
    g.apply_quiet(Player::One, Action::Attack(a)).unwrap();
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    g.apply_quiet(
        Player::Two,
        Action::Block {
            blocker: b,
            attacker: a,
        },
    )
    .unwrap();
    g.apply_quiet(
        Player::Two,
        Action::Block {
            blocker: c,
            attacker: a,
        },
    )
    .unwrap();
    g.apply_quiet(Player::Two, Action::FinishBlocks).unwrap();
    (g, a, b, c)
}
#[test]
fn multiple_blockers_simultaneous_deaths() {
    let (mut g, a, b, c) = combat_setup();
    for target in [b, c, b, c] {
        g.apply_quiet(
            Player::One,
            Action::Assign {
                attacker: a,
                blocker: target,
            },
        )
        .unwrap();
    }
    assert!(g.seats[0].board.is_empty());
    assert!(g.seats[1].board.is_empty());
    assert_eq!(g.seats[0].graveyard.len(), 1);
    assert_eq!(g.seats[1].graveyard.len(), 2);
    assert_eq!(g.seats[1].life, 20);
}
#[test]
fn damage_has_no_blocker_order_or_lethal_first_requirement() {
    let (mut g, a, b, c) = combat_setup();
    for target in [c, c, c, b] {
        g.apply_quiet(
            Player::One,
            Action::Assign {
                attacker: a,
                blocker: target,
            },
        )
        .unwrap();
    }
    assert!(g.seats[0].board.is_empty());
    assert_eq!(g.seats[1].board.len(), 1);
    assert_eq!(g.seats[1].board[0].id, b);
    assert_eq!(g.seats[1].board[0].damage, 1);
    assert_eq!(g.seats[1].life, 20);
    pass_window(&mut g, Player::One);
    assert_eq!(g.seats[1].board[0].damage, 0);
}
#[test]
fn blocked_attacker_without_blockers_does_not_hit_player() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Vastwood Gorger");
    g.combat = vec![Combat {
        attacker: a,
        blockers: vec![],
        blocked: true,
        assigned: vec![],
        assigned_player: 0,
    }];
    g.phase = Phase::Damage;
    g.advance_damage();
    assert_eq!(g.seats[1].life, 20);
}
#[test]
fn unblocked_lethal_and_terminal() {
    let mut g = ready();
    g.seats[1].life = 2;
    let a = put(&mut g, Player::One, "Grizzly Bears");
    pass_window(&mut g, Player::One);
    g.apply_quiet(Player::One, Action::Attack(a)).unwrap();
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    g.apply_quiet(Player::Two, Action::FinishBlocks).unwrap();
    assert_eq!(
        g.outcome(),
        Some(Outcome {
            winner: Some(Player::One),
            reason: Loss::Life
        })
    );
    assert!(g.legal_actions().is_empty());
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Pass).is_err());
    assert_eq!(g, before);
}
#[test]
fn cleanup_draw_skip_and_deck_out() {
    let mut g = ready();
    assert_eq!(g.seats[0].hand.len(), 7);
    assert_eq!(g.seats[0].library.len(), 33);
    g.seats[0].hand.extend([card("Forest"); 2]);
    let id = put(&mut g, Player::One, "Vastwood Gorger");
    g.seats[0].board[0].damage = 3;
    pass_window(&mut g, Player::One);
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    pass_window(&mut g, Player::One);
    assert_eq!(g.phase, Phase::Cleanup);
    assert_eq!(g.permanent(Player::One, id).unwrap().damage, 3);
    for _ in 0..2 {
        g.apply_quiet(Player::One, Action::Discard(0)).unwrap();
    }
    assert_eq!(g.seats[0].hand.len(), 7);
    assert_eq!(g.seats[1].hand.len(), 8);
    assert_eq!(g.permanent(Player::One, id).unwrap().damage, 0);
    g.seats[0].library.clear();
    pass_window(&mut g, Player::Two);
    g.apply_quiet(Player::Two, Action::FinishAttacks).unwrap();
    pass_window(&mut g, Player::Two);
    g.apply_quiet(Player::Two, Action::Discard(0)).unwrap();
    assert_eq!(
        g.outcome(),
        Some(Outcome {
            winner: Some(Player::Two),
            reason: Loss::EmptyLibrary
        })
    );
}
#[test]
fn observations_hide_opponent_hand_library_and_rng() {
    let g = ready();
    let view = g.observe(Player::One);
    let mut changed = g.clone();
    changed.seats[1].hand.reverse();
    changed.seats[1].hand[0] = card("Forest");
    changed.seats[0].library.reverse();
    changed.seats[1].library.reverse();
    changed.rng = 0;
    assert_eq!(view, changed.observe(Player::One));
    assert!(g.observe(Player::Two).actions.is_empty());
}
#[test]
fn seeded_games_atomicity_replay_and_bounds() {
    // Preserve every original seed/pairing and its deterministic policy stream.
    for seed in 0..512 {
        let decks = match seed % 4 {
            0 => [Deck::Green, Deck::White],
            1 => [Deck::White, Deck::Green],
            2 => [Deck::Green, Deck::Green],
            _ => [Deck::White, Deck::White],
        };
        check_seeded_game(seed, decks);
    }
}
#[test]
fn expanded_seeded_games_atomicity_replay_and_bounds() {
    // Additional coverage includes all nine ordered pairings, including mirrors.
    for seed in 0..512 {
        let choices = [Deck::Green, Deck::White, Deck::RegistryFixture];
        let decks = [
            choices[(seed % 3) as usize],
            choices[((seed / 3) % 3) as usize],
        ];
        check_seeded_game(seed, decks);
    }
}
fn check_seeded_game(seed: u64, decks: [Deck; 2]) {
    let mut g = Game::new(seed, decks);
    let mut replay = Game::new(seed, decks);
    let mut policy_rng = seed;
    let mut actions = 0;
    while g.outcome().is_none() && actions < 10000 {
        g.check_invariants().unwrap();
        let before = g.clone();
        assert!(g
            .apply(
                g.actor(),
                Action::CastPaid {
                    hand: usize::MAX,
                    payment: interaction::ManaPool::empty()
                }
            )
            .is_err());
        assert_eq!(g, before);
        assert!(g.apply(g.actor().other(), Action::Keep).is_err());
        assert_eq!(g, before);
        let o = g.observe(g.actor());
        let a = if seed.is_multiple_of(2) {
            bot(&o).unwrap()
        } else {
            let legal: Vec<_> = o
                .actions
                .iter()
                .filter(|a| !matches!(a, Action::Concede))
                .collect();
            legal[(random(&mut policy_rng) % legal.len() as u64) as usize].clone()
        };
        replay.apply(g.actor(), a.clone()).unwrap();
        g.apply(g.actor(), a).unwrap();
        assert_eq!(g, replay);
        actions += 1;
    }
    assert!(g.outcome().is_some(), "seed {seed} truncated");
    g.check_invariants().unwrap();
}
#[test]
fn maximum_battlefield_and_multi_block_capacity() {
    let mut g = ready();
    for s in &mut g.seats {
        s.hand.clear();
        s.library.clear();
        s.board.clear();
        s.graveyard.clear();
    }
    for p in [Player::One, Player::Two] {
        for c in Deck::Green.cards() {
            let id = g.next_id;
            g.next_id += 1;
            g.seats[p.index()].board.push(Permanent {
                id,
                card: c,
                tapped: false,
                sick: false,
                damage: 0,
                plus_one_counters: 0,
                token: None,
                temporary: spells::Temporary::NONE,
            });
        }
    }
    g.check_invariants().unwrap();
    pass_window(&mut g, Player::One);
    let a = g.seats[0].board[16].id;
    g.apply_quiet(Player::One, Action::Attack(a)).unwrap();
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    let bs: Vec<_> = g.seats[1]
        .board
        .iter()
        .filter(|p| !p.card.is_land())
        .map(|p| p.id)
        .collect();
    for b in &bs {
        g.apply_quiet(
            Player::Two,
            Action::Block {
                blocker: *b,
                attacker: a,
            },
        )
        .unwrap();
    }
    g.apply_quiet(Player::Two, Action::FinishBlocks).unwrap();
    for _ in 0..2 {
        g.apply_quiet(
            Player::One,
            Action::Assign {
                attacker: a,
                blocker: bs[0],
            },
        )
        .unwrap();
    }
    g.check_invariants().unwrap();
    assert_eq!(g.next_id, 80);
}

#[test]
fn blocker_eligibility_and_invalid_combat_choices_are_atomic() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Grizzly Bears");
    let b = put(&mut g, Player::Two, "Silvercoat Lion");
    let tapped = put(&mut g, Player::Two, "Siege Mastodon");
    g.seats[1].board[0].sick = true;
    g.seats[1].board[1].tapped = true;
    pass_window(&mut g, Player::One);
    g.apply_quiet(Player::One, Action::Attack(a)).unwrap();
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Attack(a)).is_err());
    assert_eq!(g, before);
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    let before = g.clone();
    assert!(g
        .apply(
            Player::Two,
            Action::Block {
                blocker: tapped,
                attacker: a
            }
        )
        .is_err());
    assert_eq!(g, before);
    // Summoning sickness does not prevent blocking.
    g.apply_quiet(
        Player::Two,
        Action::Block {
            blocker: b,
            attacker: a,
        },
    )
    .unwrap();
    let before = g.clone();
    assert!(g
        .apply(
            Player::Two,
            Action::Block {
                blocker: b,
                attacker: a
            }
        )
        .is_err());
    assert_eq!(g, before);
    g.apply_quiet(Player::Two, Action::FinishBlocks).unwrap();
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::Assign {
                attacker: a,
                blocker: tapped
            }
        )
        .is_err());
    assert_eq!(g, before);
    g.apply_quiet(
        Player::One,
        Action::Assign {
            attacker: a,
            blocker: b,
        },
    )
    .unwrap();
    assert_eq!(g.seats[0].board[0].damage, 0);
    assert_eq!(g.seats[1].board[0].damage, 0);
    g.apply_quiet(
        Player::One,
        Action::Assign {
            attacker: a,
            blocker: b,
        },
    )
    .unwrap();
    assert!(g.permanent(Player::One, a).is_none());
    assert!(g.permanent(Player::Two, b).is_none());
}

#[test]
fn mulligan_declarations_are_public_but_hands_remain_private() {
    let mut keep = Game::new(9, [Deck::Green, Deck::White]);
    let mut mulligan = keep.clone();
    keep.apply(Player::One, Action::Keep).unwrap();
    mulligan.apply(Player::One, Action::Mulligan).unwrap();
    let k = keep.observe(Player::Two);
    let m = mulligan.observe(Player::Two);
    assert_eq!(
        k.mulligan_declarations,
        [Some(MulliganDeclaration::Keep), None]
    );
    assert_eq!(
        m.mulligan_declarations,
        [Some(MulliganDeclaration::Mulligan), None]
    );
    assert_ne!(k, m);
    assert_eq!(k.hand, m.hand);
    assert_eq!(k.hand_sizes, m.hand_sizes);
    assert_eq!(k.library_sizes, m.library_sizes);
    // Opponent hidden-card changes do not affect either public declaration.
    keep.seats[0].hand.reverse();
    keep.seats[0].hand[0] = card("Plains");
    keep.seats[0].library.reverse();
    assert_eq!(k, keep.observe(Player::Two));
    keep.apply(Player::Two, Action::Mulligan).unwrap();
    keep.apply(Player::Two, Action::Bottom(0)).unwrap();
    assert_eq!(keep.observe(Player::Two).kept_hands, [true, false]);
    assert_eq!(keep.actor(), Player::Two);
}

#[test]
fn extraction_vector_helpers_preserve_order_and_empty_behavior() {
    for deck in [Deck::Green, Deck::White, Deck::RegistryFixture] {
        let original = deck.cards();
        for index in 0..original.len() {
            let mut expected = original.clone();
            let card = expected.remove(index);
            let mut actual = original.clone();
            assert_eq!(remove_card(&mut actual, index), card);
            assert_eq!(actual, expected);
        }
        let mut expected = original.clone();
        let mut actual = original;
        for _ in 0..41 {
            assert_eq!(pop_card(&mut actual), expected.pop());
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn typed_rejections_preserve_state_and_human_messages() {
    let mut game = Game::new(42, [Deck::Green, Deck::White]);
    let before = game.clone();
    assert_eq!(
        game.apply(Player::Two, Action::Keep),
        Err(ActionError::WrongPlayer {
            expected: Player::One,
            actual: Player::Two,
        })
    );
    let error = game.apply(Player::One, Action::Pass).unwrap_err();
    assert_eq!(
        error,
        ActionError::IllegalAction {
            action: Action::Pass,
            phase: Phase::Mulligan
        }
    );
    assert_eq!(
        error.to_string(),
        "Pass is not legal during Mulligan; choose a listed action"
    );
    assert_eq!(game, before);
    game.apply(Player::One, Action::Concede).unwrap();
    let terminal = game.clone();
    assert_eq!(
        game.apply(Player::One, Action::Keep),
        Err(ActionError::GameOver)
    );
    assert_eq!(game, terminal);
}

#[test]
fn reachable_information_boundaries_and_clone_isolation() {
    let mut phases = [false; 8];
    for first in [
        Deck::Green,
        Deck::White,
        Deck::RegistryFixture,
        Deck::ReachFixture,
        Deck::FlyingFixture,
        Deck::HasteFixture,
    ] {
        for second in [
            Deck::Green,
            Deck::White,
            Deck::RegistryFixture,
            Deck::ReachFixture,
            Deck::FlyingFixture,
            Deck::HasteFixture,
        ] {
            for seed in 0..16 {
                let mut game = Game::new(seed, [first, second]);
                let mut policy_rng = seed + 100;
                for _ in 0..2000 {
                    phases[game.phase as usize] = true;
                    for viewer in [Player::One, Player::Two] {
                        let expected = game.observe(viewer);
                        let mut hidden = game.clone();
                        hidden.rng ^= u64::MAX;
                        for seat in &mut hidden.seats {
                            seat.library.reverse();
                        }
                        let opponent = &mut hidden.seats[viewer.other().index()];
                        opponent.hand.reverse();
                        if let (Some(hand), Some(library)) =
                            (opponent.hand.first_mut(), opponent.library.first_mut())
                        {
                            std::mem::swap(hand, library);
                        }
                        assert_eq!(expected, hidden.observe(viewer));
                    }
                    if game.outcome().is_some() {
                        break;
                    }
                    let actions: Vec<_> = game
                        .legal_actions()
                        .into_iter()
                        .filter(|action| !matches!(action, Action::Concede))
                        .collect();
                    let action = if game.phase == Phase::Mulligan && seed % 2 == 0 {
                        if game.mulligans[game.actor.index()] == 0 {
                            Action::Mulligan
                        } else {
                            Action::Keep
                        }
                    } else if random(&mut policy_rng).is_multiple_of(4) {
                        actions[(random(&mut policy_rng) % actions.len() as u64) as usize].clone()
                    } else {
                        bot(&game.observe(game.actor())).unwrap()
                    };
                    let original = game.clone();
                    let sibling = game.clone();
                    let mut branch = game.clone();
                    branch.apply(game.actor(), action.clone()).unwrap();
                    assert_eq!(game, original);
                    assert_eq!(sibling, original);
                    game.apply(game.actor(), action).unwrap();
                    assert_eq!(branch, game);
                }
                assert!(game.outcome().is_some());
            }
        }
    }
    assert!(
        phases.into_iter().all(|seen| seen),
        "phase coverage: {phases:?}"
    );
}

#[test]
fn keyword_attack_eligibility_and_vigilance_are_atomic() {
    let mut g = ready();
    let angel = put(&mut g, Player::One, "Serra Angel");
    let goblin = put(&mut g, Player::One, "Raging Goblin");
    let bear = put(&mut g, Player::One, "Grizzly Bears");
    g.seats[0].board.iter_mut().for_each(|p| p.sick = true);
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Attack(goblin)).is_err());
    assert_eq!(g, before); // haste does not bypass main-phase timing
    pass_window(&mut g, Player::One);
    assert!(g.legal_actions().contains(&Action::Attack(goblin)));
    for id in [angel, bear] {
        let before = g.clone();
        assert!(g.apply_quiet(Player::One, Action::Attack(id)).is_err());
        assert_eq!(g, before);
    }
    let before = g.clone();
    assert!(g.apply_quiet(Player::Two, Action::Attack(goblin)).is_err());
    assert_eq!(g, before);
    g.apply_quiet(Player::One, Action::Attack(goblin)).unwrap();
    assert!(g.permanent(Player::One, goblin).unwrap().sick);
    assert!(g.permanent(Player::One, goblin).unwrap().tapped);
    let n = g.seats[0].board.iter().position(|p| p.id == angel).unwrap();
    g.seats[0].board[n].sick = false;
    g.apply_quiet(Player::One, Action::Attack(angel)).unwrap();
    assert!(!g.permanent(Player::One, angel).unwrap().tapped);
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Attack(angel)).is_err());
    assert_eq!(g, before); // vigilance cannot redeclare the same attacker
    assert!(!g
        .observe(Player::One)
        .actions
        .contains(&Action::Attack(angel)));
    assert_eq!(g.observe(Player::Two).boards[0], g.seats[0].board);
}

#[test]
fn flying_reach_and_sick_blockers_use_pairwise_legality() {
    for attacker_name in ["Serra Angel", "Abbey Griffin", "Grizzly Bears"] {
        for blocker_name in [
            "Serra Angel",
            "Abbey Griffin",
            "Giant Spider",
            "Canopy Spider",
            "Grizzly Bears",
        ] {
            for tapped in [false, true] {
                let mut g = ready();
                let attacker = put(&mut g, Player::One, attacker_name);
                let blocker = put(&mut g, Player::Two, blocker_name);
                g.seats[1].board[0].sick = true; // blocking ignores sickness
                g.seats[1].board[0].tapped = tapped;
                pass_window(&mut g, Player::One);
                g.apply_quiet(Player::One, Action::Attack(attacker))
                    .unwrap();
                g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
                let action = Action::Block { blocker, attacker };
                let allowed = !tapped
                    && (attacker_name == "Grizzly Bears" || blocker_name != "Grizzly Bears");
                assert_eq!(g.legal_actions().contains(&action), allowed);
                let before = g.clone();
                assert_eq!(g.apply_quiet(Player::Two, action.clone()).is_ok(), allowed);
                if allowed {
                    let after = g.clone();
                    assert!(g.apply_quiet(Player::Two, action).is_err());
                    assert_eq!(g, after);
                } else {
                    assert_eq!(g, before);
                }
            }
        }
    }
}

#[test]
fn keyword_eligibility_tracks_history_without_erasing_it() {
    use crate::keywords::Keywords;
    // These are characteristic-query tests, not a claim that the engine supports
    // effects which grant/remove abilities or change a permanent's controller.
    for sick in [false, true] {
        for haste in [false, true] {
            let k = Keywords {
                haste,
                ..Keywords::NONE
            };
            assert_eq!(k.control_eligible(sick), !sick || haste);
            for tapped in [false, true] {
                assert_eq!(
                    k.tap_symbol_eligible(true, sick, tapped),
                    !tapped && (!sick || haste)
                );
                assert_eq!(k.tap_symbol_eligible(false, sick, tapped), !tapped);
            }
            assert!(k.taps_to_attack());
            assert!(!k.can_block_flying(Keywords {
                flying: true,
                ..Keywords::NONE
            }));
        }
    }
    let mut g = ready();
    let goblin = put(&mut g, Player::One, "Raging Goblin");
    g.seats[0].board[0].sick = true;
    g.seats[0].board[0].tapped = true;
    pass_window(&mut g, Player::One);
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, Action::Attack(goblin)).is_err());
    assert_eq!(g, before); // haste never ignores tapped status
}

#[test]
fn combat_fixture_games_all_ordered_pairings() {
    let decks = [
        Deck::Green,
        Deck::White,
        Deck::RegistryFixture,
        Deck::ReachFixture,
        Deck::FlyingFixture,
        Deck::HasteFixture,
    ];
    for first in decks {
        assert_eq!(first.cards().len(), 40);
        assert_eq!(first.cards().iter().filter(|c| c.is_land()).count(), 16);
        for second in decks {
            for seed in 0..16 {
                check_seeded_game(seed, [first, second]);
            }
        }
    }
}

#[test]
fn data_defined_haste_tap_eligibility_does_not_grant_an_action() {
    for name in [
        "Raging Goblin",
        "Goblin Chariot",
        "Serra Angel",
        "Canopy Spider",
        "Mountain",
    ] {
        let c = card(name);
        for sick in [false, true] {
            for tapped in [false, true] {
                let expected = !tapped
                    && (c.is_land() || !sick || matches!(name, "Raging Goblin" | "Goblin Chariot"));
                assert_eq!(
                    c.keywords().tap_symbol_eligible(!c.is_land(), sick, tapped),
                    expected
                );
            }
        }
    }
}

fn start_combat(g: &mut Game, attackers: &[u8], blocks: &[(u8, u8)]) {
    pass_window(g, Player::One);
    for &a in attackers {
        g.apply_quiet(Player::One, Action::Attack(a)).unwrap();
    }
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    for &(blocker, attacker) in blocks {
        g.apply_quiet(Player::Two, Action::Block { blocker, attacker })
            .unwrap();
    }
    g.apply_quiet(Player::Two, Action::FinishBlocks).unwrap();
}
fn assign(g: &mut Game, attacker: u8, blocker: u8, amount: usize) {
    for _ in 0..amount {
        g.apply_quiet(Player::One, Action::Assign { attacker, blocker })
            .unwrap();
    }
}
#[test]
fn first_strike_kills_before_normal_damage_and_does_not_hit_twice() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Youthful Knight");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    start_combat(&mut g, &[a], &[(b, a)]);
    assert!(g.observe(Player::One).first_damage_step);
    assign(&mut g, a, b, 2);
    assert_eq!(g.phase, Phase::Main2);
    assert!(g.permanent(Player::Two, b).is_none());
    assert_eq!(g.permanent(Player::One, a).unwrap().damage, 0);
    assert_eq!(g.seats[1].life, 20);

    let mut g = ready();
    let a = put(&mut g, Player::One, "Youthful Knight");
    start_combat(&mut g, &[a], &[]);
    assert_eq!(g.seats[1].life, 18);
}
#[test]
fn first_strike_blocker_removes_attacker_before_normal_step() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Grizzly Bears");
    let b = put(&mut g, Player::Two, "Youthful Knight");
    start_combat(&mut g, &[a], &[(b, a)]);
    assert_eq!(g.phase, Phase::Main2);
    assert!(g.permanent(Player::One, a).is_none());
    assert_eq!(g.permanent(Player::Two, b).unwrap().damage, 0);
}
#[test]
fn first_strikers_deal_simultaneously() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Youthful Knight");
    let b = put(&mut g, Player::Two, "Youthful Knight");
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 2);
    assert!(g.permanent(Player::One, a).is_none());
    assert!(g.permanent(Player::Two, b).is_none());
}
#[test]
fn double_strike_survivors_and_blocked_history() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Ridgetop Raptor");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 2);
    assert_eq!(g.phase, Phase::Main2);
    assert_eq!(g.seats[1].life, 20); // blocker removed in a reachable first step
    assert_eq!(g.permanent(Player::One, a).unwrap().damage, 0);

    let mut g = ready();
    let a = put(&mut g, Player::One, "Ridgetop Raptor");
    let b = put(&mut g, Player::Two, "Giant Spider");
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 2);
    assert_eq!(g.phase, Phase::Damage);
    assert!(!g.first_damage_step);
    assert_eq!(g.permanent(Player::Two, b).unwrap().damage, 2);
    assign(&mut g, a, b, 2);
    assert!(g.permanent(Player::One, a).is_none());
    assert!(g.permanent(Player::Two, b).is_none());

    let mut g = ready();
    let a = put(&mut g, Player::One, "Fencing Ace");
    start_combat(&mut g, &[a], &[]);
    assert_eq!(g.seats[1].life, 18);
}
#[test]
fn second_step_only_offers_surviving_blockers() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Ridgetop Raptor");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    let c = put(&mut g, Player::Two, "Giant Spider");
    start_combat(&mut g, &[a], &[(b, a), (c, a)]);
    assign(&mut g, a, b, 2);
    assert_eq!(g.combat[0].blockers, vec![c]);
    assert_eq!(g.combat[0].assigned, vec![0]);
    let before = g.clone();
    assert!(g
        .apply(
            Player::One,
            Action::Assign {
                attacker: a,
                blocker: b
            }
        )
        .is_err());
    assert_eq!(g, before);
    assign(&mut g, a, c, 2);
    assert!(g.permanent(Player::One, a).is_none());
    assert_eq!(g.permanent(Player::Two, c).unwrap().damage, 2);
}
#[test]
fn trample_requires_every_blocker_lethal_but_does_not_require_damage_order() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Charging Monstrosaur");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    let c = put(&mut g, Player::Two, "Grizzly Bears");
    start_combat(&mut g, &[a], &[(b, a), (c, a)]);
    let face = Action::AssignPlayer { attacker: a };
    let before = g.clone();
    assert!(g.apply_quiet(Player::One, face.clone()).is_err());
    assert_eq!(g, before);
    assign(&mut g, a, c, 1); // later blocker before earlier blocker; neither lethal
    assign(&mut g, a, b, 1);
    assert!(!g.legal_actions().contains(&face));
    assign(&mut g, a, c, 1);
    assign(&mut g, a, b, 1);
    assert!(g.legal_actions().contains(&face));
    g.apply_quiet(Player::One, face).unwrap();
    assert_eq!(g.seats[1].life, 19);
    assert_eq!(g.permanent(Player::One, a).unwrap().damage, 4);
    assert!(g.permanent(Player::Two, b).is_none());
    assert!(g.permanent(Player::Two, c).is_none());
}
#[test]
fn trample_allows_overassignment_and_uses_marked_damage() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Stampeding Rhino");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    g.seats[1].board[0].damage = 1;
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 1);
    assert!(g
        .legal_actions()
        .contains(&Action::AssignPlayer { attacker: a }));
    assign(&mut g, a, b, 3); // choosing no damage to the player is legal
    assert_eq!(g.seats[1].life, 20);
}
#[test]
fn deathtouch_and_lifelink_damage_survive_source_death() {
    let mut g = ready();
    let a = put(&mut g, Player::One, "Stampeding Rhino");
    let b = put(&mut g, Player::Two, "Moss Viper");
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 4);
    assert!(g.permanent(Player::One, a).is_none());
    assert!(g.permanent(Player::Two, b).is_none());

    let mut g = ready();
    let a = put(&mut g, Player::One, "Trained Caracal");
    let b = put(&mut g, Player::Two, "Grizzly Bears");
    start_combat(&mut g, &[a], &[(b, a)]);
    assign(&mut g, a, b, 1);
    assert!(g.permanent(Player::One, a).is_none());
    assert_eq!(g.seats[0].life, 21);
}
#[test]
fn simultaneous_lifelink_offsets_damage_before_lethal_check() {
    for (life, expected, dead) in [(1, 0, true), (2, 0, true), (3, 1, false)] {
        let mut g = ready();
        g.seats[1].life = life;
        let a = put(&mut g, Player::One, "Centaur Courser");
        let b = put(&mut g, Player::One, "Grizzly Bears");
        let c = put(&mut g, Player::Two, "Trained Caracal");
        start_combat(&mut g, &[a, b], &[(c, b)]);
        assign(&mut g, b, c, 2);
        assert_eq!(g.seats[1].life, expected); // life + 1 - 3, not max(life - 3,0) + 1
        assert_eq!(g.outcome.is_some(), dead);
        assert!(g.permanent(Player::Two, c).is_none());
    }
}
#[test]
fn damage_keyword_queries_cover_zero_damage_and_combined_trample_deathtouch() {
    use crate::keywords::Keywords;
    let k = Keywords {
        deathtouch: true,
        trample: true,
        ..Keywords::NONE
    };
    assert!(!k.lethal_assignment(6, 0, 0));
    assert!(k.lethal_assignment(6, 0, 1));
    assert!(!Keywords::NONE.lethal_assignment(6, 0, 1));
    assert!(Keywords::NONE.lethal_assignment(6, 5, 1));
    assert!(Keywords::NONE.lethal_assignment(6, 6, 0));
    for first in [false, true] {
        for double in [false, true] {
            let k = Keywords {
                first_strike: first,
                double_strike: double,
                ..Keywords::NONE
            };
            assert_eq!(k.early_damage(), first || double);
            assert_eq!(k.deals_in_step(true, k.early_damage()), first || double);
            assert_eq!(k.deals_in_step(false, k.early_damage()), !first || double);
        }
    }
    // Losing first strike after the first step never grants a second hit;
    // gaining double strike does. These are query semantics, not playable effects.
    assert!(!Keywords::NONE.deals_in_step(false, true));
    assert!(Keywords {
        double_strike: true,
        ..Keywords::NONE
    }
    .deals_in_step(false, true));
}

// Production constructors: all nine supported fixture recipes have forty cards.
fn advanced_fixture(seed: u64, recipes: [usize; 2]) -> Game {
    let decks = [
        Deck::StrikeFixture,
        Deck::VenomFixture,
        Deck::RaptorFixture,
        Deck::Green,
        Deck::White,
        Deck::FlyingFixture,
        Deck::ReachFixture,
        Deck::HasteFixture,
        Deck::RegistryFixture,
    ];
    Game::new(seed, [decks[recipes[0]], decks[recipes[1]]])
}
#[test]
fn advanced_forty_card_fixture_complete_games_and_replay() {
    // All 81 ordered pairs, including mirrors and all earlier decks. Half use the
    // observation-only bot; half select seeded legal choices without concession.
    for first in 0..9 {
        for second in 0..9 {
            for seed in 0u64..8 {
                let mut g = advanced_fixture(seed, [first, second]);
                let mut replay = advanced_fixture(seed, [first, second]);
                let mut rng = seed;
                let mut actions = 0;
                while g.outcome().is_none() && actions < 10000 {
                    g.check_invariants().unwrap();
                    let before = g.clone();
                    assert!(g
                        .apply(
                            g.actor(),
                            Action::CastPaid {
                                hand: usize::MAX,
                                payment: interaction::ManaPool::empty()
                            }
                        )
                        .is_err());
                    assert_eq!(g, before);
                    let o = g.observe(g.actor());
                    assert!(g.observe(g.actor().other()).actions.is_empty());
                    let a = if seed.is_multiple_of(2) {
                        bot(&o).unwrap()
                    } else {
                        let legal: Vec<_> = o
                            .actions
                            .iter()
                            .filter(|a| !matches!(a, Action::Concede))
                            .collect();
                        legal[(random(&mut rng) % legal.len() as u64) as usize].clone()
                    };
                    assert!(g.apply(g.actor().other(), a.clone()).is_err());
                    assert_eq!(g, before);
                    replay.apply(replay.actor(), a.clone()).unwrap();
                    g.apply(g.actor(), a).unwrap();
                    assert_eq!(g, replay);
                    actions += 1;
                }
                assert!(g.outcome().is_some(), "truncated {first}/{second}/{seed}");
                g.check_invariants().unwrap();
            }
        }
    }
}

#[test]
fn graveyard_grant_enables_deathtouch_trample_against_multiple_blockers() {
    for forest in [false, true] {
        for own_grave in [false, true] {
            let mut g = ready();
            if forest {
                put(&mut g, Player::One, "Forest");
            }
            g.seats[if own_grave { 0 } else { 1 }]
                .graveyard
                .push(card("Brawn"));
            let a = put(&mut g, Player::One, "Greater Basilisk");
            let b = put(&mut g, Player::Two, "Giant Spider");
            let c = put(&mut g, Player::Two, "Grizzly Bears");
            start_combat(&mut g, &[a], &[(b, a), (c, a)]);
            let face = Action::AssignPlayer { attacker: a };
            assert!(!g.legal_actions().contains(&face));
            assign(&mut g, a, c, 1);
            assert!(!g.legal_actions().contains(&face));
            assign(&mut g, a, b, 1);
            assert_eq!(g.legal_actions().contains(&face), forest && own_grave);
            if forest && own_grave {
                g.apply_quiet(Player::One, face).unwrap();
                assert_eq!(g.seats[1].life, 19);
            } else {
                let before = g.clone();
                assert!(g.apply_quiet(Player::One, face).is_err());
                assert_eq!(g, before);
                assign(&mut g, a, b, 1);
                assert_eq!(g.seats[1].life, 20);
            }
            assert!(g.permanent(Player::Two, b).is_none());
            assert!(g.permanent(Player::Two, c).is_none());
            assert_eq!(g.permanent(Player::One, a).unwrap().damage, 4);
        }
    }
}

#[test]
fn graveyard_grant_begins_between_damage_steps() {
    // All cards belong to the venom/strike compositions. Brawn dies during the
    // automatically resolved early step; the Basilisk gets trample for normal.
    let mut g = ready();
    put(&mut g, Player::One, "Forest");
    let brawn = put(&mut g, Player::One, "Brawn");
    let basilisk = put(&mut g, Player::One, "Greater Basilisk");
    let knight = put(&mut g, Player::Two, "Youthful Knight");
    let wolves = put(&mut g, Player::Two, "Tundra Wolves");
    let other_wolves = put(&mut g, Player::Two, "Tundra Wolves");
    assert!(!g.attacker_trample(card("Greater Basilisk")));
    start_combat(
        &mut g,
        &[brawn, basilisk],
        &[(knight, brawn), (wolves, brawn), (other_wolves, basilisk)],
    );
    assert!(g.permanent(Player::One, brawn).is_none());
    assert_eq!(g.phase, Phase::Damage);
    assert!(!g.first_damage_step);
    assert!(g.attacker_trample(card("Greater Basilisk")));
    assert_eq!(g.permanent(Player::One, basilisk).unwrap().damage, 1);
    assign(&mut g, basilisk, other_wolves, 1);
    for _ in 0..2 {
        g.apply_quiet(Player::One, Action::AssignPlayer { attacker: basilisk })
            .unwrap();
    }
    assert_eq!(g.phase, Phase::Main2);
    assert_eq!(g.seats[1].life, 18);
    assert!(g.permanent(Player::Two, other_wolves).is_none());
}

#[test]
fn creature_spell_waits_for_both_players_and_observations_follow_priority() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Runeclaw Bear")];
    put(&mut g, Player::One, "Forest");
    put(&mut g, Player::One, "Forest");
    let board = g.seats[0].board.len();
    g.apply(Player::One, Action::ActivateMana(0)).unwrap();
    g.apply(Player::One, Action::ActivateMana(1)).unwrap();
    g.apply(
        Player::One,
        Action::CastPaid {
            hand: 0,
            payment: interaction::ManaPool {
                amounts: [0, 0, 0, 0, 2, 0],
            },
        },
    )
    .unwrap();
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.seats[0].board.len(), board);
    assert_eq!(g.stack[0].card, card("Runeclaw Bear"));
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::CastPaid { .. } | Action::PlayLand(_))));
    g.apply(Player::One, Action::Pass).unwrap();
    assert_eq!(g.actor(), Player::Two);
    assert!(g.observe(Player::One).actions.is_empty());
    assert_eq!(g.observe(Player::Two).stack, g.stack);
    let before = g.clone();
    assert!(g.apply(Player::One, Action::Pass).is_err());
    assert_eq!(g, before);
    assert_eq!(g.seats[0].board.len(), board);
    g.apply(Player::Two, Action::Pass).unwrap();
    assert!(g.stack.is_empty());
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.phase, Phase::Main1);
    assert_eq!(g.seats[0].board.len(), board + 1);
    assert!(g.seats[0].board.last().unwrap().sick);
    // Resolving a spell does not also consume the following empty window.
    g.apply(Player::One, Action::Pass).unwrap();
    assert_eq!(g.phase, Phase::Main1);
    g.apply(Player::Two, Action::Pass).unwrap();
    assert_eq!(g.phase, Phase::Attack);
}

#[test]
fn mana_is_immediate_payment_is_atomic_and_pools_empty_at_phase_boundary() {
    let mut g = ready();
    g.seats[0].hand = vec![card("Runeclaw Bear")];
    let green = put(&mut g, Player::One, "Forest");
    let white = put(&mut g, Player::One, "Plains");
    let extra = put(&mut g, Player::One, "Forest");
    g.apply(Player::One, Action::ActivateMana(green)).unwrap();
    assert!(g.stack.is_empty());
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.mana[0].amounts, [0, 0, 0, 0, 1, 0]);
    let before = g.clone();
    assert!(g.apply(Player::One, Action::ActivateMana(green)).is_err());
    assert_eq!(g, before);
    g.apply(Player::One, Action::ActivateMana(white)).unwrap();
    g.apply(Player::One, Action::ActivateMana(extra)).unwrap();
    for amounts in [
        [0, 0, 0, 0, 1, 0],
        [1, 0, 0, 0, 2, 0],
        [2, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 3, 0],
    ] {
        let before = g.clone();
        assert!(g
            .apply(
                Player::One,
                Action::CastPaid {
                    hand: 0,
                    payment: interaction::ManaPool { amounts }
                }
            )
            .is_err());
        assert_eq!(g, before);
    }
    g.apply(
        Player::One,
        Action::CastPaid {
            hand: 0,
            payment: interaction::ManaPool {
                amounts: [1, 0, 0, 0, 1, 0],
            },
        },
    )
    .unwrap();
    assert_eq!(g.mana[0].amounts, [0, 0, 0, 0, 1, 0]);
    pass_window(&mut g, Player::One);
    assert_eq!(g.mana[0].amounts, [0, 0, 0, 0, 1, 0]);
    pass_window(&mut g, Player::One);
    assert_eq!(g.phase, Phase::Attack);
    assert_eq!(g.mana, [interaction::ManaPool::empty(); 2]);
}

#[test]
fn nonactive_mana_ability_interrupts_consecutive_passes() {
    let mut g = ready();
    let land = put(&mut g, Player::Two, "Plains");
    g.apply(Player::One, Action::Pass).unwrap();
    assert_eq!(g.actor(), Player::Two);
    g.apply(Player::Two, Action::ActivateMana(land)).unwrap();
    assert_eq!(g.actor(), Player::Two);
    assert!(g.stack.is_empty());
    assert_eq!(g.mana[1].amounts, [1, 0, 0, 0, 0, 0]);
    assert!(g.observe(Player::One).actions.is_empty());
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::PlayLand(_) | Action::CastPaid { .. })));
    g.apply(Player::Two, Action::Pass).unwrap();
    assert_eq!(g.phase, Phase::Main1);
    assert_eq!(g.actor(), Player::One);
    g.apply(Player::One, Action::Pass).unwrap();
    assert_eq!(g.phase, Phase::Attack);
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.mana, [interaction::ManaPool::empty(); 2]);
}

#[test]
fn combat_priority_separates_declarations_and_damage_steps() {
    fn close(g: &mut Game, point: PriorityPoint) {
        assert_eq!(g.priority_point, Some(point));
        assert_eq!(g.actor(), g.active);
        let before = g.clone();
        assert!(g.apply(g.active.other(), Action::Pass).is_err());
        assert_eq!(*g, before);
        g.apply(g.active, Action::Pass).unwrap();
        assert_eq!(g.priority_point, Some(point));
        assert_eq!(g.actor(), g.active.other());
        assert!(g.observe(g.active).actions.is_empty());
        g.apply(g.active.other(), Action::Pass).unwrap();
    }
    let mut g = ready();
    let attacker = put(&mut g, Player::One, "Ridgetop Raptor");
    let blocker = put(&mut g, Player::Two, "Giant Spider");
    g.apply(Player::One, Action::Pass).unwrap();
    g.apply(Player::Two, Action::Pass).unwrap();
    assert!(!g.legal_actions().contains(&Action::Attack(attacker)));
    close(&mut g, PriorityPoint::BeginningCombat);
    g.apply(Player::One, Action::Attack(attacker)).unwrap();
    g.apply(Player::One, Action::FinishAttacks).unwrap();
    assert!(!g
        .legal_actions()
        .contains(&Action::Block { blocker, attacker }));
    close(&mut g, PriorityPoint::AfterAttackers);
    assert_eq!(g.actor(), Player::Two);
    g.apply(Player::Two, Action::Block { blocker, attacker })
        .unwrap();
    g.apply(Player::Two, Action::FinishBlocks).unwrap();
    assert!(!g
        .legal_actions()
        .contains(&Action::Assign { attacker, blocker }));
    close(&mut g, PriorityPoint::AfterBlockers);
    assert!(g.first_damage_step);
    for _ in 0..2 {
        g.apply(Player::One, Action::Assign { attacker, blocker })
            .unwrap();
    }
    assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 2);
    assert_eq!(g.permanent(Player::One, attacker).unwrap().damage, 0);
    assert!(!g
        .legal_actions()
        .contains(&Action::Assign { attacker, blocker }));
    close(&mut g, PriorityPoint::AfterFirstDamage);
    for _ in 0..2 {
        g.apply(Player::One, Action::Assign { attacker, blocker })
            .unwrap();
    }
    // State-based actions occur before the next player receives priority.
    assert!(g.permanent(Player::One, attacker).is_none());
    assert!(g.permanent(Player::Two, blocker).is_none());
    assert!(g.combat.is_empty());
    assert!(g.observe(g.actor()).combat.is_empty());
    close(&mut g, PriorityPoint::AfterDamage);
    close(&mut g, PriorityPoint::EndCombat);
    assert_eq!(g.phase, Phase::Main2);
    assert!(g.combat.is_empty());
    g.apply(Player::One, Action::Pass).unwrap();
    g.apply(Player::Two, Action::Pass).unwrap();
    close(&mut g, PriorityPoint::EndStep);
    assert!(g.phase == Phase::Cleanup || g.turn == 2);
}

#[test]
fn upkeep_precedes_draw_and_starting_player_skips_first_draw_step() {
    fn pass_twice(g: &mut Game) {
        g.apply(g.actor(), Action::Pass).unwrap();
        g.apply(g.actor(), Action::Pass).unwrap();
    }
    let mut g = Game::new(42, [Deck::Green, Deck::White]);
    g.apply(Player::One, Action::Keep).unwrap();
    g.apply(Player::Two, Action::Keep).unwrap();
    assert_eq!(g.priority_point, Some(PriorityPoint::Upkeep));
    assert_eq!(g.seats[0].hand.len(), 7);
    pass_twice(&mut g);
    assert_eq!(g.priority_point, None);
    assert_eq!(g.seats[0].hand.len(), 7);
    pass_twice(&mut g);
    pass_twice(&mut g); // beginning of combat
    g.apply_quiet(Player::One, Action::FinishAttacks).unwrap();
    assert_eq!(g.phase, Phase::Main2);
    pass_twice(&mut g);
    assert_eq!(g.priority_point, Some(PriorityPoint::EndStep));
    pass_twice(&mut g);
    assert_eq!(g.turn, 2);
    assert_eq!(g.priority_point, Some(PriorityPoint::Upkeep));
    assert_eq!(g.actor(), Player::Two);
    assert_eq!(g.seats[1].hand.len(), 7);
    pass_twice(&mut g);
    assert_eq!(g.priority_point, Some(PriorityPoint::Draw));
    assert_eq!(g.seats[1].hand.len(), 8);
    assert!(!g
        .legal_actions()
        .iter()
        .any(|a| matches!(a, Action::PlayLand(_))));
    pass_twice(&mut g);
    assert_eq!(g.priority_point, None);
    assert_eq!(g.phase, Phase::Main1);
    g.check_invariants().unwrap();
}

#[test]
fn stack_pop_is_lifo_and_empty_stack_is_unchanged() {
    let first = StackSpell {
        ability: None,
        targets: Targets::None,
        card: card("Grizzly Bears"),
        controller: Player::One,
    };
    let second = StackSpell {
        ability: None,
        targets: Targets::None,
        card: card("Youthful Knight"),
        controller: Player::Two,
    };
    let mut stack = vec![first.clone(), second.clone()];
    assert_eq!(pop_spell(&mut stack), Some(second));
    assert_eq!(stack, vec![first.clone()]);
    assert_eq!(pop_spell(&mut stack), Some(first));
    assert!(stack.is_empty());
    assert_eq!(pop_spell(&mut stack), None);
    assert!(stack.is_empty());
}

#[test]
fn normal_damage_priority_keeps_living_attackers_and_blocked_history() {
    let mut g = ready();
    let attacker = put(&mut g, Player::One, "Giant Spider");
    let blocker = put(&mut g, Player::Two, "Grizzly Bears");
    g.phase = Phase::Damage;
    g.seats[0].board.last_mut().unwrap().tapped = true;
    g.combat.push(Combat {
        attacker,
        blockers: vec![blocker],
        blocked: true,
        assigned: vec![2],
        assigned_player: 0,
    });
    g.advance_damage();
    assert_eq!(g.priority_point, Some(PriorityPoint::AfterDamage));
    assert_eq!(g.actor(), Player::One);
    assert_eq!(g.permanent(Player::One, attacker).unwrap().damage, 2);
    assert!(g.permanent(Player::Two, blocker).is_none());
    let observed = g.observe(g.actor());
    assert_eq!(observed.combat.len(), 1);
    assert_eq!(observed.combat[0].attacker, attacker);
    assert!(observed.combat[0].blocked);
    assert!(observed.combat[0].blockers.is_empty());
    assert!(observed.combat[0].assigned.is_empty());
    assert_eq!(g.seats[1].life, 20);
}

#[test]
fn persistent_counters_feed_both_double_strike_steps_and_survival() {
    let mut g = ready();
    let attacker = put(&mut g, Player::One, "Fencing Ace");
    let blocker = put(&mut g, Player::Two, "Pillarfield Ox");
    g.stack.push(StackSpell {
        ability: Some((79, spells::Program::counters(2))),
        targets: Targets::One(Target::Creature(attacker)),
        card: card("Archivist"),
        controller: Player::One,
    });
    g.apply(g.actor(), Action::Pass).unwrap();
    g.apply(g.actor(), Action::Pass).unwrap();
    assert_eq!(g.permanent(Player::One, attacker).unwrap().power(), 3);
    start_combat(&mut g, &[attacker], &[(blocker, attacker)]);
    assign(&mut g, attacker, blocker, 3);
    assert_eq!(g.phase, Phase::Damage);
    assert!(!g.first_damage_step);
    assert_eq!(g.permanent(Player::Two, blocker).unwrap().damage, 3);
    assign(&mut g, attacker, blocker, 3);
    assert_eq!(g.phase, Phase::Main2);
    assert!(g.permanent(Player::Two, blocker).is_none());
    let survivor = g.permanent(Player::One, attacker).unwrap();
    assert_eq!(
        (
            survivor.plus_one_counters,
            survivor.toughness(),
            survivor.damage
        ),
        (2, 3, 2)
    );
    assert_eq!(g.seats[1].life, 20);
}
