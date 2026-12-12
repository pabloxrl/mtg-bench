//! Deterministic two-deck rules. Game internals are private; policies consume Observation.
#![forbid(unsafe_code)]
pub mod cards;
pub use cards::{Card, Color, Deck};
use mtg_kernel::{lethal, lose_life};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Player {
    One,
    Two,
}
impl Player {
    pub fn index(self) -> usize {
        if self == Self::One {
            0
        } else {
            1
        }
    }
    pub fn other(self) -> Self {
        if self == Self::One {
            Self::Two
        } else {
            Self::One
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Mulligan,
    Bottom,
    Main1,
    Attack,
    Block,
    Damage,
    Main2,
    Cleanup,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loss {
    Life,
    EmptyLibrary,
    Concession,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub winner: Player,
    pub reason: Loss,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Permanent {
    pub id: u8,
    pub card: Card,
    pub tapped: bool,
    pub sick: bool,
    pub damage: u16,
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Seat {
    life: u16,
    hand: Vec<Card>,
    library: Vec<Card>,
    graveyard: Vec<Card>,
    board: Vec<Permanent>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Combat {
    pub attacker: u8,
    pub blockers: Vec<u8>,
    pub blocked: bool,
    pub assigned: Vec<u16>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Keep,
    Mulligan,
    Bottom(usize),
    PlayLand(usize),
    Cast(usize),
    Pass,
    Attack(u8),
    FinishAttacks,
    Block { blocker: u8, attacker: u8 },
    FinishBlocks,
    Assign { attacker: u8, blocker: u8 },
    Discard(usize),
    Concede,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MulliganDeclaration {
    Keep,
    Mulligan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observation {
    pub viewer: Player,
    pub actor: Player,
    pub active: Player,
    pub turn: u16,
    pub phase: Phase,
    pub life: [u16; 2],
    pub hand: Vec<Card>,
    pub hand_sizes: [usize; 2],
    pub library_sizes: [usize; 2],
    pub boards: [Vec<Permanent>; 2],
    pub graveyards: [Vec<Card>; 2],
    pub combat: Vec<Combat>,
    pub mulligans: [u8; 2],
    pub mulligan_declarations: [Option<MulliganDeclaration>; 2],
    pub kept_hands: [bool; 2],
    pub outcome: Option<Outcome>,
    pub actions: Vec<Action>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    seats: [Seat; 2],
    active: Player,
    actor: Player,
    turn: u16,
    phase: Phase,
    rng: u64,
    next_id: u8,
    land_played: bool,
    combat: Vec<Combat>,
    kept: [bool; 2],
    declarations: [Option<MulliganDeclaration>; 2],
    mulligans: [u8; 2],
    bottom: [u8; 2],
    outcome: Option<Outcome>,
}
/// SplitMix64 and rejection-sampled Fisher-Yates: fully specified across platforms.
fn random(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
fn shuffle(cards: &mut [Card], rng: &mut u64) {
    for i in (1..cards.len()).rev() {
        let n = (i + 1) as u64;
        let threshold = n.wrapping_neg() % n;
        let r = loop {
            let r = random(rng);
            if r >= threshold {
                break r;
            }
        };
        cards.swap(i, (r % n) as usize);
    }
}
impl Game {
    pub fn new(seed: u64, decks: [Deck; 2]) -> Self {
        let mut rng = seed;
        let seats = decks.map(|deck| {
            let mut library = deck.cards();
            shuffle(&mut library, &mut rng);
            let hand = (0..7).map(|_| library.pop().unwrap()).collect();
            Seat {
                life: 20,
                hand,
                library,
                graveyard: vec![],
                board: vec![],
            }
        });
        Self {
            seats,
            active: Player::One,
            actor: Player::One,
            turn: 1,
            phase: Phase::Mulligan,
            rng,
            next_id: 0,
            land_played: false,
            combat: vec![],
            kept: [false; 2],
            declarations: [None; 2],
            mulligans: [0; 2],
            bottom: [0; 2],
            outcome: None,
        }
    }
    pub fn actor(&self) -> Player {
        self.actor
    }
    pub fn outcome(&self) -> Option<Outcome> {
        self.outcome
    }
    pub fn observe(&self, viewer: Player) -> Observation {
        Observation {
            viewer,
            actor: self.actor,
            active: self.active,
            turn: self.turn,
            phase: self.phase,
            life: self.seats.each_ref().map(|s| s.life),
            hand: self.seats[viewer.index()].hand.clone(),
            hand_sizes: self.seats.each_ref().map(|s| s.hand.len()),
            library_sizes: self.seats.each_ref().map(|s| s.library.len()),
            boards: self.seats.each_ref().map(|s| s.board.clone()),
            graveyards: self.seats.each_ref().map(|s| s.graveyard.clone()),
            combat: self.combat.clone(),
            mulligans: self.mulligans,
            mulligan_declarations: self.declarations,
            kept_hands: self.kept,
            outcome: self.outcome,
            actions: if viewer == self.actor {
                self.legal_actions()
            } else {
                vec![]
            },
        }
    }
    fn permanent(&self, player: Player, id: u8) -> Option<&Permanent> {
        self.seats[player.index()].board.iter().find(|p| p.id == id)
    }
    fn payment(&self, card: Card) -> Option<Vec<usize>> {
        let f = card.facts();
        let board = &self.seats[self.active.index()].board;
        let mut result: Vec<usize> = board
            .iter()
            .enumerate()
            .filter(|(_, p)| p.card.is_land() && !p.tapped && p.card.facts().color == f.color)
            .take(f.colored as usize)
            .map(|(i, _)| i)
            .collect();
        if result.len() != f.colored as usize {
            return None;
        }
        for (i, p) in board.iter().enumerate() {
            if result.len() == (f.colored + f.generic) as usize {
                break;
            }
            if p.card.is_land() && !p.tapped && !result.contains(&i) {
                result.push(i);
            }
        }
        (result.len() == (f.colored + f.generic) as usize).then_some(result)
    }
    fn pending_damage(&self) -> Option<&Combat> {
        self.combat.iter().find(|c| {
            !c.blockers.is_empty()
                && c.assigned.iter().sum::<u16>()
                    < self
                        .permanent(self.active, c.attacker)
                        .unwrap()
                        .card
                        .facts()
                        .power
        })
    }
    /// Menus contain individual choices, never Cartesian products of complete declarations.
    pub fn legal_actions(&self) -> Vec<Action> {
        if self.outcome.is_some() {
            return vec![];
        }
        let seat = &self.seats[self.actor.index()];
        let mut actions = vec![];
        match self.phase {
            Phase::Mulligan => {
                actions.push(Action::Keep);
                if self.mulligans[self.actor.index()] < 7 {
                    actions.push(Action::Mulligan);
                }
            }
            Phase::Bottom => actions.extend((0..seat.hand.len()).map(Action::Bottom)),
            Phase::Main1 | Phase::Main2 => {
                for (i, c) in seat.hand.iter().enumerate() {
                    if c.is_land() {
                        if !self.land_played {
                            actions.push(Action::PlayLand(i));
                        }
                    } else if self.payment(*c).is_some() {
                        actions.push(Action::Cast(i));
                    }
                }
                actions.push(Action::Pass);
            }
            Phase::Attack => {
                actions.extend(
                    seat.board
                        .iter()
                        .filter(|p| !p.card.is_land() && !p.tapped && !p.sick)
                        .map(|p| Action::Attack(p.id)),
                );
                actions.push(Action::FinishAttacks);
            }
            Phase::Block => {
                for p in &seat.board {
                    if !p.card.is_land()
                        && !p.tapped
                        && !self.combat.iter().any(|c| c.blockers.contains(&p.id))
                    {
                        for c in &self.combat {
                            actions.push(Action::Block {
                                blocker: p.id,
                                attacker: c.attacker,
                            });
                        }
                    }
                }
                actions.push(Action::FinishBlocks);
            }
            Phase::Damage => {
                if let Some(c) = self.pending_damage() {
                    actions.extend(c.blockers.iter().map(|b| Action::Assign {
                        attacker: c.attacker,
                        blocker: *b,
                    }));
                }
            }
            Phase::Cleanup => actions.extend((0..seat.hand.len()).map(Action::Discard)),
        }
        actions.push(Action::Concede);
        actions
    }
    /// Validation precedes all mutation, including RNG updates. Err is atomic.
    pub fn apply(&mut self, player: Player, action: Action) -> Result<(), String> {
        if self.outcome.is_some() {
            return Err("game is over; no further actions are legal".into());
        }
        if player != self.actor {
            return Err(format!("waiting for {:?}, not {player:?}", self.actor));
        }
        if !self.legal_actions().contains(&action) {
            return Err(format!(
                "{action:?} is not legal during {:?}; choose a listed action",
                self.phase
            ));
        }
        let i = self.actor.index();
        match action {
            Action::Keep | Action::Mulligan => {
                self.declarations[i] = Some(if action == Action::Mulligan {
                    MulliganDeclaration::Mulligan
                } else {
                    MulliganDeclaration::Keep
                });
                if let Some(j) = (0..2).find(|j| !self.kept[*j] && self.declarations[*j].is_none())
                {
                    self.actor = if j == 0 { Player::One } else { Player::Two };
                } else {
                    for j in 0..2 {
                        if self.declarations[j] == Some(MulliganDeclaration::Mulligan) {
                            self.mulligans[j] += 1;
                            let s = &mut self.seats[j];
                            s.library.append(&mut s.hand);
                            shuffle(&mut s.library, &mut self.rng);
                            s.hand = (0..7).map(|_| s.library.pop().unwrap()).collect();
                            self.bottom[j] = self.mulligans[j];
                        } else {
                            self.kept[j] = true;
                        }
                    }
                    self.declarations = [None; 2];
                    self.advance_mulligan();
                }
            }
            Action::Bottom(index) => {
                let c = self.seats[i].hand.remove(index);
                // Library top is the end. First selected card is deepest on bottom.
                let offset = (self.mulligans[i] - self.bottom[i]) as usize;
                self.seats[i].library.insert(offset, c);
                self.bottom[i] -= 1;
                self.advance_mulligan();
            }
            Action::PlayLand(index) | Action::Cast(index) => {
                let c = self.seats[i].hand[index];
                if c.is_land() {
                    self.land_played = true;
                } else {
                    for n in self.payment(c).unwrap() {
                        self.seats[i].board[n].tapped = true;
                    }
                }
                self.seats[i].hand.remove(index);
                self.seats[i].board.push(Permanent {
                    id: self.next_id,
                    card: c,
                    tapped: false,
                    sick: true,
                    damage: 0,
                });
                self.next_id += 1;
            }
            Action::Pass => {
                if self.phase == Phase::Main1 {
                    self.phase = Phase::Attack;
                } else {
                    self.phase = Phase::Cleanup;
                    self.cleanup();
                }
            }
            Action::Attack(id) => {
                self.seats[i]
                    .board
                    .iter_mut()
                    .find(|p| p.id == id)
                    .unwrap()
                    .tapped = true;
                self.combat.push(Combat {
                    attacker: id,
                    blockers: vec![],
                    blocked: false,
                    assigned: vec![],
                });
            }
            Action::FinishAttacks => {
                if self.combat.is_empty() {
                    self.phase = Phase::Main2;
                } else {
                    self.phase = Phase::Block;
                    self.actor = self.active.other();
                }
            }
            Action::Block { blocker, attacker } => {
                let c = self
                    .combat
                    .iter_mut()
                    .find(|c| c.attacker == attacker)
                    .unwrap();
                c.blockers.push(blocker);
                c.assigned.push(0);
                c.blocked = true;
            }
            Action::FinishBlocks => {
                self.phase = Phase::Damage;
                self.actor = self.active;
                self.advance_damage();
            }
            Action::Assign { attacker, blocker } => {
                let c = self
                    .combat
                    .iter_mut()
                    .find(|c| c.attacker == attacker)
                    .unwrap();
                let n = c.blockers.iter().position(|b| *b == blocker).unwrap();
                c.assigned[n] += 1;
                self.advance_damage();
            }
            Action::Discard(index) => {
                let c = self.seats[i].hand.remove(index);
                self.seats[i].graveyard.push(c);
                self.cleanup();
            }
            Action::Concede => {
                self.outcome = Some(Outcome {
                    winner: self.actor.other(),
                    reason: Loss::Concession,
                })
            }
        }
        Ok(())
    }
    fn advance_mulligan(&mut self) {
        if let Some(i) = (0..2).find(|i| self.bottom[*i] > 0) {
            self.phase = Phase::Bottom;
            self.actor = if i == 0 { Player::One } else { Player::Two };
        } else if let Some(i) = (0..2).find(|i| !self.kept[*i]) {
            self.phase = Phase::Mulligan;
            self.actor = if i == 0 { Player::One } else { Player::Two };
        } else {
            self.phase = Phase::Main1;
            self.actor = self.active;
        }
    }
    fn advance_damage(&mut self) {
        if self.pending_damage().is_some() {
            return;
        }
        let mut damage = [0u16; 80];
        let mut face = 0;
        for c in &self.combat {
            let power = self
                .permanent(self.active, c.attacker)
                .unwrap()
                .card
                .facts()
                .power;
            if !c.blocked {
                face += power;
            }
            for (j, b) in c.blockers.iter().enumerate() {
                damage[*b as usize] += c.assigned[j];
                damage[c.attacker as usize] += self
                    .permanent(self.active.other(), *b)
                    .unwrap()
                    .card
                    .facts()
                    .power;
            }
        }
        let defender = self.active.other().index();
        self.seats[defender].life = lose_life(self.seats[defender].life, face);
        // Mark every creature before removing any: all combat damage is simultaneous.
        for seat in &mut self.seats {
            for p in &mut seat.board {
                p.damage += damage[p.id as usize];
            }
        }
        for seat in &mut self.seats {
            let mut survivors = Vec::new();
            for p in seat.board.drain(..) {
                if !p.card.is_land() && lethal(p.card.facts().toughness, p.damage) {
                    seat.graveyard.push(p.card);
                } else {
                    survivors.push(p);
                }
            }
            seat.board = survivors;
        }
        if self.seats[defender].life == 0 {
            self.outcome = Some(Outcome {
                winner: self.active,
                reason: Loss::Life,
            });
        }
        self.combat.clear();
        self.phase = Phase::Main2;
    }
    fn cleanup(&mut self) {
        if self.seats[self.active.index()].hand.len() > 7 {
            return;
        }
        for s in &mut self.seats {
            for p in &mut s.board {
                p.damage = 0;
            }
        }
        self.active = self.active.other();
        self.actor = self.active;
        self.turn += 1;
        self.land_played = false;
        let seat = &mut self.seats[self.active.index()];
        for p in &mut seat.board {
            p.tapped = false;
            p.sick = false;
        }
        if let Some(c) = seat.library.pop() {
            seat.hand.push(c);
        } else {
            self.outcome = Some(Outcome {
                winner: self.active.other(),
                reason: Loss::EmptyLibrary,
            });
        }
        self.phase = Phase::Main1;
    }
    /// Useful for simulation checks; does not expose hidden card identities.
    pub fn check_invariants(&self) -> Result<(), String> {
        let mut ids = vec![];
        for s in &self.seats {
            if s.hand.len() + s.library.len() + s.board.len() + s.graveyard.len() != 40 {
                return Err("card conservation".into());
            }
            if s.life > 20 {
                return Err("life bound".into());
            }
            for p in &s.board {
                if p.id >= 80 || ids.contains(&p.id) {
                    return Err("permanent ID uniqueness".into());
                }
                ids.push(p.id);
                if !p.card.is_land() && lethal(p.card.facts().toughness, p.damage) {
                    return Err("lethal survivor".into());
                }
            }
        }
        if self.next_id > 80 || self.turn > 83 {
            return Err("deck capacity bound".into());
        }
        Ok(())
    }
}

/// A deliberately simple public-information policy, outside the rules transitions.
pub fn bot(observation: &Observation) -> Option<Action> {
    let o = observation;
    let actions = &o.actions;
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::PlayLand(_))) {
        return Some(a.clone());
    }
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::Cast(_))) {
        return Some(a.clone());
    }
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::Attack(_))) {
        return Some(a.clone());
    }
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::Block { .. })) {
        return Some(a.clone());
    }
    if o.phase == Phase::Damage {
        for a in actions {
            if let Action::Assign { attacker, blocker } = a {
                let c = o.combat.iter().find(|c| c.attacker == *attacker).unwrap();
                let n = c.blockers.iter().position(|b| b == blocker).unwrap();
                let p = o.boards[o.active.other().index()]
                    .iter()
                    .find(|p| p.id == *blocker)
                    .unwrap();
                if c.assigned[n] + p.damage < p.card.facts().toughness {
                    return Some(a.clone());
                }
            }
        }
    }
    actions.first().cloned()
}

#[cfg(test)]
mod tests;
