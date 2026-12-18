use super::*;

#[test]
fn priority_two_passes_resolve_only_one_object_then_active_gets_priority() {
    for active in [Player::One, Player::Two] {
        let mut window = PriorityWindow::new(active);
        assert_eq!(window.pass(active, false), Some(PassResult::Waiting));
        assert_eq!(window.holder(), active.other());
        assert_eq!(
            window.pass(active.other(), false),
            Some(PassResult::Resolve)
        );
        assert_eq!(window.holder(), active);
        // A remaining object needs a fresh pair of passes.
        assert_eq!(window.pass(active, false), Some(PassResult::Waiting));
        assert_eq!(
            window.pass(active.other(), false),
            Some(PassResult::Resolve)
        );
        assert_eq!(window.pass(active, true), Some(PassResult::Waiting));
        assert_eq!(window.pass(active.other(), true), Some(PassResult::Advance));
    }
}

#[test]
fn action_by_nonactive_holder_restarts_passes_and_retains_priority() {
    let mut window = PriorityWindow::new(Player::One);
    assert_eq!(window.pass(Player::One, false), Some(PassResult::Waiting));
    assert!(window.acted(Player::Two));
    assert_eq!(window.holder(), Player::Two);
    assert_eq!(window.pass(Player::Two, false), Some(PassResult::Waiting));
    assert_eq!(window.pass(Player::One, false), Some(PassResult::Resolve));
    assert_eq!(window.holder(), Player::One);
}

#[test]
fn wrong_player_does_not_change_priority_or_pass_sequence() {
    let mut window = PriorityWindow::new(Player::Two);
    let before = window;
    assert!(!window.acted(Player::One));
    assert_eq!(window, before);
    assert_eq!(window.pass(Player::One, true), None);
    assert_eq!(window, before);
    assert_eq!(window.pass(Player::Two, true), Some(PassResult::Waiting));
    let before = window;
    assert_eq!(window.pass(Player::Two, true), None);
    assert_eq!(window, before);
    assert!(!window.acted(Player::Two));
    assert_eq!(window, before);
    assert_eq!(window.pass(Player::One, true), Some(PassResult::Advance));
}

#[test]
fn noninstant_timing_requires_all_four_conditions() {
    for active in [Player::One, Player::Two] {
        let mut window = PriorityWindow::new(active);
        for phase in [Phase::Main1, Phase::Main2] {
            assert!(window.sorcery_timing(active, phase, true));
            assert!(!window.sorcery_timing(active, phase, false));
            assert!(!window.sorcery_timing(active.other(), phase, true));
        }
        for phase in [
            Phase::Mulligan,
            Phase::Bottom,
            Phase::Attack,
            Phase::Block,
            Phase::Damage,
            Phase::Cleanup,
        ] {
            assert!(!window.sorcery_timing(active, phase, true));
        }
        window.pass(active, true);
        assert!(!window.sorcery_timing(active, Phase::Main1, true));
        assert!(!window.sorcery_timing(active.other(), Phase::Main1, true));
    }
}

#[test]
fn payment_choices_preserve_unspent_colors() {
    let pool = ManaPool {
        amounts: [2, 1, 0, 0, 2, 1],
    };
    let cost = ManaCost {
        generic: 2,
        symbols: [1, 0, 0, 0, 1],
    };
    let white_blue = ManaPool {
        amounts: [2, 1, 0, 0, 1, 0],
    };
    let green_colorless = ManaPool {
        amounts: [1, 0, 0, 0, 2, 1],
    };
    assert_eq!(
        pool.pay(cost, white_blue),
        Some(ManaPool {
            amounts: [0, 0, 0, 0, 1, 1]
        })
    );
    assert_eq!(
        pool.pay(cost, green_colorless),
        Some(ManaPool {
            amounts: [1, 1, 0, 0, 0, 0]
        })
    );
    assert_eq!(pool.amounts, [2, 1, 0, 0, 2, 1]);
}

#[test]
fn insufficient_wrong_color_partial_and_excess_payments_fail() {
    let pool = ManaPool {
        amounts: [2, 1, 0, 0, 2, 1],
    };
    let cost = ManaCost {
        generic: 2,
        symbols: [1, 0, 0, 0, 1],
    };
    for amounts in [
        [3, 0, 0, 0, 1, 0], // unavailable white
        [0, 1, 0, 0, 2, 1], // missing required white
        [1, 0, 0, 0, 1, 0], // generic underpayment
        [2, 1, 0, 0, 2, 0], // overpayment
        [1, 1, 0, 0, 0, 2], // late failure at green/colorless
    ] {
        assert_eq!(pool.pay(cost, ManaPool { amounts }), None);
        assert_eq!(pool.amounts, [2, 1, 0, 0, 2, 1]);
    }
    assert_eq!(
        ManaPool {
            amounts: [0, 0, 0, 0, 0, 4]
        }
        .pay(
            cost,
            ManaPool {
                amounts: [0, 0, 0, 0, 0, 4]
            }
        ),
        None
    );
}

#[test]
fn payment_arithmetic_cannot_wrap_and_zero_cost_is_exact() {
    let full = ManaPool {
        amounts: [u16::MAX; 6],
    };
    let free = ManaCost {
        generic: 0,
        symbols: [0; 5],
    };
    assert_eq!(full.pay(free, ManaPool::empty()), Some(full));
    assert_eq!(full.pay(free, full), None);
    assert_eq!(full.add(5, 1), None);
    assert_eq!(full.add(6, 0), None);
    assert_eq!(full.add(usize::MAX, 1), None);
    assert_eq!(full.add(0, 0), Some(full));
    assert_eq!(
        ManaPool::empty().add(5, u16::MAX),
        Some(ManaPool {
            amounts: [0, 0, 0, 0, 0, u16::MAX],
        })
    );
    let cost = ManaCost {
        generic: u16::MAX,
        symbols: [u16::MAX; 5],
    };
    assert_eq!(full.pay(cost, full), Some(ManaPool::empty()));
}

#[test]
fn payments_match_independent_small_budget_oracle() {
    // Exhaust both colored and colorless availability and every 0/1/2 payment.
    // The oracle uses total spending rather than the implementation's running
    // generic remainder; underpayment, overpayment, and wrong colors are distinct.
    for mask in 0..64 {
        let pool = ManaPool {
            amounts: std::array::from_fn(|i| if mask & (1 << i) == 0 { 0 } else { 2 }),
        };
        for encoded in 0..729 {
            let mut digits = encoded;
            let payment = ManaPool {
                amounts: std::array::from_fn(|_| {
                    let digit = digits % 3;
                    digits /= 3;
                    digit
                }),
            };
            for generic in 0..=6 {
                let cost = ManaCost {
                    generic,
                    symbols: [1, 0, 0, 0, 1],
                };
                let enough = (0..6).all(|i| payment.amounts[i] <= pool.amounts[i]);
                let colored = payment.amounts[0] >= 1 && payment.amounts[4] >= 1;
                let exact = payment.amounts.iter().map(|n| u32::from(*n)).sum::<u32>()
                    == u32::from(generic) + 2;
                let actual = pool.pay(cost, payment);
                assert_eq!(actual.is_some(), enough && colored && exact);
                if let Some(after) = actual {
                    for i in 0..6 {
                        assert_eq!(after.amounts[i] + payment.amounts[i], pool.amounts[i]);
                    }
                }
            }
        }
    }
}

#[test]
fn payment_menu_is_complete_unique_and_sound() {
    let cost = ManaCost {
        generic: 2,
        symbols: [1, 0, 0, 0, 1],
    };
    let pool = ManaPool {
        amounts: [2, 1, 0, 0, 2, 1],
    };
    let menu = payments(pool, cost);
    assert_eq!(menu.len(), 6);
    for (i, payment) in menu.iter().enumerate() {
        assert!(pool.pay(cost, *payment).is_some());
        assert!(!menu[..i].contains(payment));
    }
    for white in 0..=2 {
        for blue in 0..=1 {
            for green in 0..=2 {
                for colorless in 0..=1 {
                    let choice = ManaPool {
                        amounts: [white, blue, 0, 0, green, colorless],
                    };
                    assert_eq!(menu.contains(&choice), pool.pay(cost, choice).is_some());
                }
            }
        }
    }
    assert!(payments(ManaPool::empty(), cost).is_empty());
    assert_eq!(
        payments(
            pool,
            ManaCost {
                generic: 0,
                symbols: [0; 5]
            }
        ),
        vec![ManaPool::empty()]
    );
}
