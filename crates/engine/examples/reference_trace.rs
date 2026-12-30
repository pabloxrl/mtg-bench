//! Privileged full-state trace producer for differential tests, never a policy interface.
use mtg_engine::{bot, Action, Deck, Game, Phase, Target, Targets};

fn emit_state(game: &Game) {
    let observation = game.observe(game.actor());
    let effective: Vec<String> = observation
        .boards
        .iter()
        .flatten()
        .filter(|p| !p.is_land())
        .map(|p| {
            format!(
                "Effective {{ id: {}, power: {}, toughness: {}, flying: {} }}",
                p.id,
                p.power(),
                p.toughness(),
                p.keywords().flying
            )
        })
        .collect();
    println!("state\t{game:?}\t[{}]", effective.join(", "));
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if !(3..=4).contains(&args.len()) {
        return Err(
            "usage: reference_trace SEED green|white green|white [bot|passive|mulligan|mulligan-twice|spread|probes]".into(),
        );
    }
    let seed: u64 = args[0].parse().map_err(|_| "invalid seed")?;
    // This privileged audit entry point includes the internal stack composition;
    // normal CLI deck selection deliberately does not.
    let deck = |name: &str| {
        if name == "triggered_internal" {
            Ok(Deck::TriggeredFixture)
        } else if name == "effects_internal" {
            Ok(Deck::EffectsFixture)
        } else if name == "activated_internal" {
            Ok(Deck::ActivatedFixture)
        } else if name == "stack_internal" {
            Ok(Deck::StackFixture)
        } else if name == "spells_internal" {
            Ok(Deck::SpellFixture)
        } else {
            Deck::parse(name)
        }
    };
    let decks = [deck(&args[1])?, deck(&args[2])?];
    let strategy = args.get(3).map(String::as_str).unwrap_or("bot");
    if ![
        "bot",
        "passive",
        "mulligan",
        "mulligan-twice",
        "spread",
        "probes",
        "combat-probes",
        "stack-targets",
        "spell-effects",
        "activated-effects",
        "activation-probes",
        "shared-effects",
    ]
    .contains(&strategy)
    {
        return Err("unsupported trace strategy".into());
    }
    let mut game = Game::new(seed, decks);
    let mut probed = [false; 2];
    let mut combat_probed = [false; 2];
    let mut activation_probed = [false; 3];
    println!("mtg-bench-debug-trace-v2");
    emit_state(&game);
    for _ in 0..10000 {
        if game.outcome().is_some() {
            println!("complete");
            return Ok(());
        }
        let actor = game.actor();
        let observation = game.observe(actor);
        if strategy == "probes" && matches!(observation.phase, Phase::Main1 | Phase::Main2) {
            for (index, card) in observation.hand.iter().enumerate() {
                let slot = if card.is_land() { 0 } else { 1 };
                let rejected = if card.is_land() {
                    Action::PlayLand(index)
                } else {
                    Action::CastPaid {
                        hand: index,
                        payment: mtg_engine::interaction::ManaPool::empty(),
                    }
                };
                if !probed[slot] && !observation.actions.contains(&rejected) {
                    let before = game.clone();
                    if game.apply(actor, rejected.clone()).is_ok() || game != before {
                        return Err("rejection probe was accepted or changed state".into());
                    }
                    println!("action\t{actor:?}\tRejected({rejected:?})");
                    emit_state(&game);
                    probed[slot] = true;
                }
            }
        }
        if strategy == "combat-probes" {
            let rejected = if observation.actions.contains(&Action::FinishAttacks)
                && observation.combat.is_empty()
                && !combat_probed[0]
            {
                observation.boards[actor.index()]
                    .iter()
                    .find(|p| !p.is_land() && !p.tapped && p.sick && !p.keywords().haste)
                    .map(|p| (0, Action::Attack(p.id)))
            } else if observation.actions.contains(&Action::FinishBlocks) && !combat_probed[1] {
                observation.boards[actor.index()]
                    .iter()
                    .filter(|p| {
                        !p.is_land()
                            && !p.tapped
                            && !p.card.keywords().flying
                            && !p.card.keywords().reach
                    })
                    .find_map(|p| {
                        observation.combat.iter().find_map(|c| {
                            observation.boards[actor.other().index()]
                                .iter()
                                .find(|a| a.id == c.attacker && a.card.keywords().flying)
                                .map(|_| {
                                    (
                                        1,
                                        Action::Block {
                                            blocker: p.id,
                                            attacker: c.attacker,
                                        },
                                    )
                                })
                        })
                    })
            } else {
                None
            };
            if let Some((slot, rejected)) = rejected {
                let before = game.clone();
                if game.apply(actor, rejected.clone()).is_ok() || game != before {
                    return Err("combat rejection probe was accepted or changed state".into());
                }
                println!("action\t{actor:?}\tRejected({rejected:?})");
                emit_state(&game);
                combat_probed[slot] = true;
            }
        }
        if strategy == "activation-probes" && observation.actions.contains(&Action::Pass) {
            for permanent in &observation.boards[actor.index()] {
                if permanent.is_land() {
                    continue;
                }
                let Some(ability) = permanent.card.activation() else {
                    continue;
                };
                let slot = if ability.cost.tap && permanent.sick && !permanent.keywords().haste {
                    0
                } else if ability.cost.tap && permanent.tapped {
                    1
                } else if !ability.cost.tap {
                    2
                } else {
                    continue;
                };
                let targets = match ability.effect {
                    mtg_engine::activated::Effect::Program(program)
                        if matches!(program.targets, mtg_engine::spells::TargetChoices::One(_)) =>
                    {
                        Targets::One(Target::Player(actor.other()))
                    }
                    _ => Targets::None,
                };
                let rejected = Action::Activate {
                    source: permanent.id,
                    payment: mtg_engine::interaction::ManaPool::empty(),
                    targets,
                };
                if !activation_probed[slot] && !observation.actions.contains(&rejected) {
                    let before = game.clone();
                    if game.apply(actor, rejected.clone()).is_ok() || game != before {
                        return Err("activation rejection probe accepted or changed state".into());
                    }
                    println!("action\t{actor:?}\tRejected({rejected:?})");
                    emit_state(&game);
                    activation_probed[slot] = true;
                }
            }
        }
        let action = if strategy == "spread"
            && observation.phase == Phase::Damage
            && observation.priority_point.is_none()
        {
            observation
                .actions
                .iter()
                .filter_map(|a| {
                    if let Action::Assign { attacker, blocker } = a {
                        let group = observation
                            .combat
                            .iter()
                            .find(|c| c.attacker == *attacker)?;
                        let index = group.blockers.iter().position(|b| b == blocker)?;
                        Some((group.assigned[index], a.clone()))
                    } else {
                        None
                    }
                })
                .min_by_key(|(assigned, _)| *assigned)
                .map(|(_, action)| action)
                .ok_or("missing damage allocation")?
        } else if matches!(strategy, "mulligan" | "mulligan-twice")
            && observation.phase == Phase::Mulligan
            && observation.mulligans[actor.index()]
                < if strategy == "mulligan-twice" { 2 } else { 1 }
        {
            Action::Mulligan
        } else if strategy == "passive" {
            observation
                .actions
                .iter()
                .find(|a| {
                    matches!(
                        a,
                        Action::Keep
                            | Action::Pass
                            | Action::FinishAttacks
                            | Action::FinishBlocks
                            | Action::Discard(_)
                    )
                })
                .cloned()
                .ok_or("passive trace has no prescribed action")?
        } else {
            bot(&observation).ok_or("nonterminal state without action")?
        };
        // This deterministic audit policy uses only the deciding observation.
        // Responses prefer an already targeted creature, exercising revalidation.
        let action = if strategy == "stack-targets" && matches!(action, Action::CastTargeted { .. })
        {
            observation
                .actions
                .iter()
                .filter_map(|candidate| match candidate {
                    Action::CastTargeted {
                        targets: Targets::One(Target::Creature(id)),
                        ..
                    } => {
                        let creature = observation.boards.iter().flatten().find(|p| p.id == *id)?;
                        let pending = observation.stack.iter().any(|spell| match spell.targets {
                            Targets::One(Target::Creature(target)) => target == *id,
                            Targets::Two(Target::Creature(a), Target::Creature(b)) => {
                                a == *id || b == *id
                            }
                            Targets::Two(Target::Creature(a), _)
                            | Targets::Two(_, Target::Creature(a)) => a == *id,
                            _ => false,
                        });
                        Some((
                            (
                                !pending,
                                creature
                                    .card
                                    .facts()
                                    .toughness
                                    .saturating_sub(creature.damage),
                                *id,
                            ),
                            candidate,
                        ))
                    }
                    _ => None,
                })
                .min_by_key(|(key, _)| *key)
                .map(|(_, chosen)| chosen.clone())
                .unwrap_or(action)
        } else {
            action
        };
        // Audit all available creature-targeted instructions rather than relying
        // on the teaching bot's player-damage preference.
        let action = if strategy == "spell-effects" {
            observation
                .actions
                .iter()
                .find(|candidate| {
                    matches!(
                        candidate,
                        Action::CastTargeted {
                            targets: Targets::One(Target::Creature(_)),
                            ..
                        }
                    )
                })
                .cloned()
                .unwrap_or(action)
        } else {
            action
        };
        // Exercise real activation choices after available casts. Respond to a
        // pending ability by targeting its source when possible.
        let action = if matches!(strategy, "activated-effects" | "activation-probes")
            && !matches!(
                action,
                Action::PlayLand(_) | Action::CastPaid { .. } | Action::CastTargeted { .. }
            ) {
            observation
                .actions
                .iter()
                .filter_map(|candidate| {
                    let Action::Activate { targets, .. } = candidate else {
                        return None;
                    };
                    let rank =
                        match targets {
                            Targets::One(Target::Creature(id)) => {
                                if observation.stack.iter().any(|entry| {
                                    entry.ability.is_some_and(|(source, _)| source == *id)
                                }) {
                                    0
                                } else {
                                    return None;
                                }
                            }
                            Targets::One(Target::Player(target)) if *target == actor.other() => 1,
                            Targets::None => 2,
                            _ => return None,
                        };
                    Some((rank, candidate))
                })
                .min_by_key(|(rank, _)| *rank)
                .map(|(_, choice)| choice.clone())
                .unwrap_or(action)
        } else {
            action
        };
        // A deterministic audit schedule chooses the last pending source and
        // counters on tokens when available. It only selects actual legal actions.
        let action =
            if strategy == "shared-effects" {
                let token_target = |targets: &Targets| match targets {
                    Targets::One(Target::Creature(id)) => observation
                        .boards
                        .iter()
                        .flatten()
                        .any(|p| p.id == *id && p.token.is_some()),
                    _ => false,
                };
                observation.actions.iter().filter_map(|candidate| match candidate {
                Action::PlaceTrigger { index, targets } =>
                    Some(((2, *index, token_target(targets)), candidate)),
                Action::CastTargeted { hand, targets, .. }
                    if token_target(targets) && matches!(observation.hand[*hand].facts().ability,
                        mtg_engine::registry::Ability::Spell(mtg_engine::spells::Program {
                            first: mtg_engine::spells::Instruction::AddCounters { .. }, .. })) =>
                    Some(((1, 0, true), candidate)),
                _ => None,
            }).max_by_key(|(rank, _)| *rank).map(|(_, choice)| choice.clone()).unwrap_or(action)
            } else {
                action
            };
        println!("action\t{actor:?}\t{action:?}");
        game.apply(actor, action).map_err(|e| format!("{e:?}"))?;
        game.check_invariants().map_err(|e| format!("{e:?}"))?;
        emit_state(&game);
    }
    Err("trace truncated at 10000 actions; not a complete game".into())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("reference trace failed: {error}");
        std::process::exit(1);
    }
}
