#![forbid(unsafe_code)]
use mtg_engine::{bot, Action, Deck, Game, MulliganDeclaration, Observation, Phase, Player};
use std::io::{self, Write};
use std::time::Instant;

fn describe(a: &Action, o: &Observation) -> String {
    let hand = |i: usize| o.hand[i].facts().name;
    let permanent = |id: u8| {
        o.boards
            .iter()
            .flatten()
            .find(|p| p.id == id)
            .map(|p| p.name())
            .unwrap_or("unknown")
    };
    let trigger = |index: usize| o.triggers.pending()[index].source.card.facts().name;
    match a {
        Action::Keep => "Keep this hand".into(),
        Action::Mulligan => "Mulligan: shuffle, draw seven, then choose bottom cards".into(),
        Action::Bottom(i) => format!("Put {} on bottom (first choice goes deepest)", hand(*i)),
        Action::PlayLand(i) => format!("Play {}", hand(*i)),
        Action::Activate {
            source,
            payment,
            targets,
        } => format!(
            "Activate {} #{source}, pay {:?}, targets {:?}",
            permanent(*source),
            payment.amounts,
            targets
        ),
        Action::ActivateMana(id) => format!("Add mana from {} #{id}", permanent(*id)),
        Action::CastPaid { hand: i, payment } => format!(
            "Cast {} paying {:?} (W U B R G C)",
            hand(*i),
            payment.amounts
        ),
        Action::CastTargeted {
            hand: i,
            payment,
            targets,
        } => format!(
            "Cast {} targeting {:?}, paying {:?} (W U B R G C)",
            hand(*i),
            targets,
            payment.amounts
        ),
        Action::Pass => "Pass priority".into(),
        Action::Attack(id) => format!("Attack with {} #{id}", permanent(*id)),
        Action::FinishAttacks => "Finish attackers (attacking with none is legal)".into(),
        Action::Block { blocker, attacker } => format!(
            "Block {} #{attacker} with {} #{blocker}",
            permanent(*attacker),
            permanent(*blocker)
        ),
        Action::FinishBlocks => "Finish blockers (blocking with none is legal)".into(),
        Action::Assign { attacker, blocker } => format!(
            "Assign 1 damage from {} #{attacker} to {} #{blocker}",
            permanent(*attacker),
            permanent(*blocker)
        ),
        Action::AssignPlayer { attacker } => format!(
            "Assign 1 trample damage from {} #{attacker} to the defending player",
            permanent(*attacker)
        ),
        Action::Discard(i) => format!("Discard {}", hand(*i)),
        Action::PlaceTrigger { index, targets } => {
            format!(
                "Put {}'s triggered ability {} on the stack, targets {targets:?}",
                trigger(*index),
                index + 1
            )
        }
        Action::RemoveUnplaceableTrigger(index) => {
            format!(
                "Remove {}'s triggered ability {}: no legal targets",
                trigger(*index),
                index + 1
            )
        }
        Action::Concede => "Concede".into(),
    }
}
fn show(o: &Observation) {
    println!(
        "\nTurn {} · {:?} · active {:?} · decision {:?}",
        o.turn, o.phase, o.active, o.actor
    );
    if let Some(point) = o.priority_point {
        println!("Priority window: {point:?}");
    }
    println!("Mana pools (W U B R G C): {:?}", o.mana);
    for spell in o.stack.iter().rev() {
        if let Some((source, _)) = spell.ability {
            println!(
                "Stack: ability of {} #{source} (controller {:?})",
                spell.card.facts().name,
                spell.controller
            );
        } else {
            println!(
                "Stack: {} (controller {:?})",
                spell.card.facts().name,
                spell.controller
            );
        }
    }
    for i in 0..2 {
        if matches!(o.phase, Phase::Mulligan | Phase::Bottom) {
            let declaration = if o.kept_hands[i] {
                "has kept an earlier hand"
            } else {
                match o.mulligan_declarations[i] {
                    Some(MulliganDeclaration::Keep) => "declared keep",
                    Some(MulliganDeclaration::Mulligan) => "declared mulligan",
                    None => "has not declared this round",
                }
            };
            println!(
                "Player {}: {} mulligans taken; {declaration}",
                i + 1,
                o.mulligans[i]
            );
        }
        println!(
            "Player {}: {} life, {} cards in hand, {} in library",
            i + 1,
            o.life[i],
            o.hand_sizes[i],
            o.library_sizes[i]
        );
        for p in &o.boards[i] {
            if p.is_land() {
                println!(
                    "  #{} {} · {}",
                    p.id,
                    p.name(),
                    if p.tapped { "tapped" } else { "untapped" }
                );
                continue;
            }
            println!(
                "  #{} {} {}/{} · {}{} · {} damage",
                p.id,
                p.name(),
                p.power(),
                p.toughness(),
                if p.tapped { "tapped" } else { "untapped" },
                if p.sick { ", summoning sick" } else { "" },
                p.damage
            );
        }
        if !o.graveyards[i].is_empty() {
            println!(
                "  Graveyard: {}",
                o.graveyards[i]
                    .iter()
                    .map(|c| c.facts().name)
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
    println!(
        "Your hand: {}",
        o.hand
            .iter()
            .map(|c| {
                let f = c.facts();
                if c.is_land() {
                    return format!("{} (basic land)", f.name);
                }
                let symbol = match f.color {
                    mtg_engine::Color::Green => "G",
                    mtg_engine::Color::White => "W",
                    mtg_engine::Color::Red => "R",
                    mtg_engine::Color::Blue => "U",
                };
                format!(
                    "{} [cost {}{}, {}/{}]",
                    f.name,
                    if f.generic == 0 {
                        String::new()
                    } else {
                        f.generic.to_string()
                    },
                    symbol.repeat(f.colored as usize),
                    f.power,
                    f.toughness
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    );
    if o.phase == Phase::Damage {
        println!(
            "Combat damage step: {}",
            if o.first_damage_step {
                "early (first strike / double strike)"
            } else {
                "normal"
            }
        );
    }
    for c in &o.combat {
        println!(
            "Attacker #{}: blockers {:?}, damage assigned {:?}, player damage {}",
            c.attacker, c.blockers, c.assigned, c.assigned_player
        );
    }
    let explanation=match o.phase {
        Phase::Mulligan => "Choose whether to keep. Each mulligan reduces your next hand by one.",
        Phase::Bottom => "Choose bottom cards one at a time; the first selected will be deepest.",
        Phase::Main1|Phase::Main2 => "Play at most one land this turn, cast creatures you can pay for, or pass priority. Two consecutive passes resolve a spell or finish an empty phase.",
        Phase::Attack => "Choose attackers one at a time, then finish. Tapped or summoning-sick creatures cannot attack.",
        Phase::Block => "Assign untapped creatures to attackers, then finish. Several creatures may block one attacker.",
        Phase::Damage => "Allocate this step's damage among blockers in any order. Trample can hit the player once every blocker has lethal damage assigned.",
        Phase::Cleanup => "Discard to seven before damage is removed and the next turn begins.",
    };
    println!("Next decision: {explanation}");
    for (i, a) in o.actions.iter().enumerate() {
        println!("  {}. {}", i + 1, describe(a, o));
    }
}
fn number(line: &str, count: usize) -> Result<usize, &'static str> {
    let n: usize = line
        .trim()
        .parse()
        .map_err(|_| "Enter a numbered legal action.")?;
    if n == 0 || n > count {
        Err("That number is not on the legal-action list.")
    } else {
        Ok(n - 1)
    }
}
fn deck_name(deck: Deck) -> &'static str {
    match deck {
        Deck::Green => "green",
        Deck::White => "white",
        Deck::RegistryFixture => "fixture",
        Deck::ReachFixture => "reach",
        Deck::FlyingFixture => "flying",
        Deck::HasteFixture => "haste",
        Deck::StrikeFixture => "strike",
        Deck::VenomFixture => "venom",
        Deck::RaptorFixture => "raptor",
        Deck::StackFixture => "stack_internal",
        Deck::SpellFixture => "spells_internal",
        Deck::ActivatedFixture => "activated_internal",
        Deck::TriggeredFixture => "triggered_internal",
        Deck::EffectsFixture => "effects_internal",
    }
}
fn list_decks() {
    println!("1. green — Bigger on the Inside: build toward larger creatures.");
    println!("2. white — First to the Field: deploy small creatures early.");
    println!("Fixtures: fixture, flying, reach, haste, strike, venom, raptor.");
    println!("Each has 40 cards: 16 basic lands and 24 creatures. Mirrors are welcome.");
}
fn inspect_deck(deck: Deck) {
    println!("{} — card list:", deck_name(deck));
    let cards = deck.cards();
    let mut seen = Vec::new();
    for card in &cards {
        if !seen.contains(card) {
            println!(
                "  {} x {}",
                cards.iter().filter(|c| *c == card).count(),
                card.facts().name
            );
            seen.push(*card);
        }
    }
}
fn pick_deck(seat: &str) -> Result<Option<Deck>, String> {
    loop {
        print!("{seat} deck [1/2, green/white, help, quit]: ");
        io::stdout().flush().map_err(|e| e.to_string())?;
        let mut line = String::new();
        if io::stdin()
            .read_line(&mut line)
            .map_err(|e| e.to_string())?
            == 0
        {
            println!("\nEOF: setup cancelled; no game started.");
            return Ok(None);
        }
        match line.trim() {
            "1" | "green" => return Ok(Some(Deck::Green)),
            "2" | "white" => return Ok(Some(Deck::White)),
            "quit" => {
                println!("Setup cancelled; no game started.");
                return Ok(None);
            }
            "help" | "?" => {
                list_decks();
                inspect_deck(Deck::Green);
                inspect_deck(Deck::White);
            }
            name => match Deck::parse(name) {
                Ok(deck) => return Ok(Some(deck)),
                Err(_) => println!("Choose 1 (green), 2 (white), or a fixture name; help lists decks, quit cancels."),
            },
        }
    }
}
fn help() {
    println!(
        "Tiny table — 40-card teaching decks

cargo run -p mtg-cli -- decks [DECK]
cargo run -p mtg-cli -- play [SEED]
cargo run -p mtg-cli -- play SEED DECK DECK
cargo run -p mtg-cli -- demo SEED DECK DECK
cargo run --release -p mtg-cli -- bench GAMES FIRST_SEED DECK DECK
cargo run -p mtg-cli -- replay MATCH.txt

play [SEED] asks for your deck and the bot's deck; default seed is 42.
Explicit deck arguments skip the picker. Decks: green, white, fixture, flying,
reach, haste, strike, venom, raptor; mirrors work.
Player 1 is human and starts. Enter numbered legal actions; Concede ends a game.
Piped setup reads the same two choices; EOF cancels setup or truncates a game.
play/demo print replay headers and choices; recordings reconstruct hidden state.
Limits are not game-rule draws. Use COMMAND --help for this help."
    );
}
fn run() -> Result<(), String> {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty()
        || args == ["--help"]
        || args == ["-h"]
        || (args.len() == 2
            && ["play", "demo", "bench", "replay", "decks"].contains(&args[0].as_str())
            && ["--help", "-h"].contains(&args[1].as_str()))
    {
        help();
        return Ok(());
    }
    if args[0] == "decks" {
        match args.len() {
            1 => list_decks(),
            2 => inspect_deck(Deck::parse(&args[1])?),
            _ => return Err("usage: decks [DECK]".into()),
        }
        return Ok(());
    }
    if args[0] == "play" && args.len() <= 2 {
        let seed: u64 = args
            .get(1)
            .map(|s| s.parse().map_err(|_| "invalid seed"))
            .transpose()?
            .unwrap_or(42);
        println!("Choose both decks. You are Player 1; seed {seed}.");
        list_decks();
        let Some(human) = pick_deck("Your")? else {
            return Ok(());
        };
        let Some(opponent) = pick_deck("Bot's")? else {
            return Ok(());
        };
        println!(); // Keep the replay header on its own line for piped setup.
        args = vec![
            "play".into(),
            seed.to_string(),
            deck_name(human).into(),
            deck_name(opponent).into(),
        ];
    }
    if args[0] == "replay" {
        if args.len() != 2 {
            return Err("usage: replay MATCH.txt".into());
        }
        let text = std::fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
        let mut game = None;
        let mut count = 0;
        let mut collapsed_priority = false;
        for line in text.lines() {
            if let Some(header) = line.strip_prefix("REPLAY ") {
                if game.is_some() {
                    return Err("duplicate replay header".into());
                }
                let parts: Vec<_> = header.split_whitespace().collect();
                collapsed_priority = matches!(parts.first().copied(), Some("v1" | "v2"));
                let offset = match parts.first().copied() {
                    Some("v3") if parts.len() == 5 => {
                        // The activation and shared-effect expansions append
                        // definitions. These public decks retain their cards
                        // and ordered menus across both predecessor revisions.
                        let prior_decks = [
                            "green", "white", "fixture", "flying", "reach", "haste", "strike",
                            "venom", "raptor",
                        ];
                        let prior_registry = [
                            "298051507ba0ebf613693cfc4bdfb74b382f4560ac3292b5003dd94e4deed5a9",
                            "9fc3850d5a541f270cad712578419841a46fe8594861fedc267dd176f08cb9b9",
                        ]
                        .contains(&parts[1])
                            && prior_decks.contains(&parts[3])
                            && prior_decks.contains(&parts[4]);
                        if parts[1] != mtg_engine::cards::REGISTRY_FINGERPRINT && !prior_registry {
                            return Err(
                                "replay registry revision differs from this executable".into()
                            );
                        }
                        2
                    }
                    Some("v1") if parts.len() == 4 => {
                        if !["green", "white"].contains(&parts[2])
                            || !["green", "white"].contains(&parts[3])
                        {
                            return Err(
                                "legacy v1 replays support only the original teaching decks".into(),
                            );
                        }
                        1
                    }
                    Some("v2") if parts.len() == 5 => {
                        // GH-31 recordings retain the exact original/registry-fixture
                        // semantics and ordered menus. Never accept its fingerprint
                        // for the newly introduced keyword decks.
                        let legacy = parts[1]
                            == "22c74a89682506c8af0e6cd1b37fe70a884c08ca95c070fb6952e240b78fbda6"
                            && ["green", "white", "fixture"].contains(&parts[3])
                            && ["green", "white", "fixture"].contains(&parts[4]);
                        let legacy_combat = parts[1]
                            == "3c6cbd9e770ed37d6a37f4a76593a53300c71dab3b4da442e79d51dda81b7b2c"
                            && ["green", "white", "fixture", "flying", "reach", "haste"]
                                .contains(&parts[3])
                            && ["green", "white", "fixture", "flying", "reach", "haste"]
                                .contains(&parts[4]);
                        if parts[1] != mtg_engine::cards::REGISTRY_FINGERPRINT
                            && !legacy
                            && !legacy_combat
                        {
                            return Err(
                                "replay registry revision differs from this executable".into()
                            );
                        }
                        2
                    }
                    _ => return Err("unsupported or malformed replay header".into()),
                };
                game = Some(Game::new(
                    parts[offset].parse().map_err(|_| "invalid seed")?,
                    [
                        Deck::parse(parts[offset + 1])?,
                        Deck::parse(parts[offset + 2])?,
                    ],
                ));
            } else if let Some(choice) = line.strip_prefix("CHOICE ") {
                let g = game.as_mut().ok_or("choice before replay header")?;
                let sequences = if collapsed_priority {
                    g.legacy_action_sequences()
                } else {
                    g.legal_actions().into_iter().map(|a| vec![a]).collect()
                };
                let n = number(choice, sequences.len())?;
                for action in &sequences[n] {
                    g.apply(g.actor(), action.clone())?;
                    if collapsed_priority {
                        while g.observe(g.actor()).priority_point.is_some() && g.outcome().is_none()
                        {
                            g.apply(g.actor(), Action::Pass)?;
                        }
                    }
                }
                g.check_invariants()?;
                count += 1;
            }
        }
        let g = game.ok_or("missing REPLAY header")?;
        println!(
            "Replayed {count} actions; outcome {:?}; {}",
            g.outcome(),
            if g.outcome().is_some() {
                "finished"
            } else {
                "truncated recording"
            }
        );
        return Ok(());
    }
    let mode = args[0].as_str();
    if !["play", "demo", "bench"].contains(&mode) {
        return Err("unknown mode; use --help".into());
    }
    let expected = if mode == "bench" { 5 } else { 4 };
    if args.len() != expected {
        return Err("usage: play|demo SEED DECK DECK, or bench GAMES FIRST_SEED DECK DECK".into());
    }
    let offset = if mode == "bench" { 1 } else { 0 };
    let games: u64 = if mode == "bench" {
        args[1].parse().map_err(|_| "invalid game count")?
    } else {
        1
    };
    if games == 0 {
        return Err("game count must be positive".into());
    }
    let seed: u64 = args[1 + offset].parse().map_err(|_| "invalid seed")?;
    let last_seed = seed.checked_add(games - 1).ok_or("seed range overflow")?;
    let decks = [
        Deck::parse(&args[2 + offset])?,
        Deck::parse(&args[3 + offset])?,
    ];
    let start = Instant::now();
    let mut total = 0u128;
    let mut truncated = 0u64;
    let mut draws = 0u64;
    let mut wins = [0u64; 2];
    for s in seed..=last_seed {
        let mut g = Game::new(s, decks);
        if mode != "bench" {
            println!(
                "REPLAY v3 {} {s} {} {}",
                mtg_engine::cards::REGISTRY_FINGERPRINT,
                args[2 + offset],
                args[3 + offset]
            );
        }
        let mut steps = 0u64;
        while g.outcome().is_none() && steps < 10000 {
            let o = g.observe(g.actor());
            let action = if mode == "play" && g.actor() == Player::One {
                show(&o);
                loop {
                    print!("> ");
                    io::stdout().flush().map_err(|e| e.to_string())?;
                    let mut line = String::new();
                    if io::stdin()
                        .read_line(&mut line)
                        .map_err(|e| e.to_string())?
                        == 0
                    {
                        println!("\nEOF: match truncated, not a draw.");
                        return Ok(());
                    }
                    match number(&line, o.actions.len()) {
                        Ok(n) => break o.actions[n].clone(),
                        Err(e) => println!("Rejected: {e} State unchanged."),
                    }
                }
            } else {
                bot(&o).ok_or("no action in ongoing game")?
            };
            if mode != "bench" {
                // Piped input is not echoed: end the prompt before the replay record.
                if mode == "play" && g.actor() == Player::One {
                    println!();
                }
                println!(
                    "CHOICE {}",
                    o.actions.iter().position(|a| *a == action).unwrap() + 1
                );
                // Opponent hand choices are not described in human play.
                if mode == "demo" || g.actor() == Player::One {
                    println!("{:?}: {}", g.actor(), describe(&action, &o));
                } else {
                    println!("Opponent completed a {:?} decision.", o.phase);
                }
            }
            g.apply(g.actor(), action)?;
            g.check_invariants()?;
            steps += 1;
        }
        total += u128::from(steps);
        if let Some(outcome) = g.outcome() {
            if let Some(winner) = outcome.winner {
                wins[winner.index()] += 1;
            } else {
                draws += 1;
            }
            if mode != "bench" {
                if let Some(winner) = outcome.winner {
                    println!("Game over: {:?} wins ({:?})", winner, outcome.reason);
                } else {
                    println!("Game over: draw ({:?})", outcome.reason);
                }
            }
        } else {
            truncated += 1;
            if mode != "bench" {
                println!("Decision limit: truncated, not a draw.");
            }
        }
    }
    if mode == "bench" {
        let elapsed = start.elapsed().as_secs_f64();
        println!("games={games} seeds={seed}..={} actions={total} wins={wins:?} draws={draws} truncations={truncated} seconds={elapsed:.6} games_per_second={:.2} actions_per_second={:.2}",last_seed,games as f64/elapsed,total as f64/elapsed);
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("Error: {e}");
        std::process::exit(2);
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn input_validation() {
        for s in ["", "-1", "0", "cat", "999999999999999999999999"] {
            assert!(number(s, 3).is_err());
        }
        assert_eq!(number(" 2\n", 3), Ok(1));
        assert!(number("4", 3).is_err());
    }
}
