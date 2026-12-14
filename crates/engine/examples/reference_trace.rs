//! Privileged full-state trace producer for differential tests, never a policy interface.
use mtg_engine::{bot, Action, Deck, Game, Phase};

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if !(3..=4).contains(&args.len()) {
        return Err(
            "usage: reference_trace SEED green|white green|white [bot|passive|mulligan|mulligan-twice|spread|probes]".into(),
        );
    }
    let seed: u64 = args[0].parse().map_err(|_| "invalid seed")?;
    let decks = [Deck::parse(&args[1])?, Deck::parse(&args[2])?];
    let strategy = args.get(3).map(String::as_str).unwrap_or("bot");
    if ![
        "bot",
        "passive",
        "mulligan",
        "mulligan-twice",
        "spread",
        "probes",
    ]
    .contains(&strategy)
    {
        return Err("unsupported trace strategy".into());
    }
    let mut game = Game::new(seed, decks);
    let mut probed = [false; 2];
    println!("mtg-bench-debug-trace-v1");
    println!("state\t{game:?}");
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
                    Action::Cast(index)
                };
                if !probed[slot] && !observation.actions.contains(&rejected) {
                    let before = game.clone();
                    if game.apply(actor, rejected.clone()).is_ok() || game != before {
                        return Err("rejection probe was accepted or changed state".into());
                    }
                    println!("action\t{actor:?}\tRejected({rejected:?})");
                    println!("state\t{game:?}");
                    probed[slot] = true;
                }
            }
        }
        let action = if strategy == "spread" && observation.phase == Phase::Damage {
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
        println!("action\t{actor:?}\t{action:?}");
        game.apply(actor, action).map_err(|e| format!("{e:?}"))?;
        game.check_invariants().map_err(|e| format!("{e:?}"))?;
        println!("state\t{game:?}");
    }
    Err("trace truncated at 10000 actions; not a complete game".into())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("reference trace failed: {error}");
        std::process::exit(1);
    }
}
