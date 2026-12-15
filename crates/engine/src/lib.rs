//! Deterministic two-deck rules. Game internals are private; policies consume Observation.
#![forbid(unsafe_code)]
pub mod cards;
pub mod interaction;
pub mod keywords;
pub mod registry;
pub use cards::{Card, Color, Deck};
mod errors;
pub use errors::{ActionError, InvariantError};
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
    pub assigned_player: u16,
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
    AssignPlayer { attacker: u8 },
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
    pub first_damage_step: bool,
    pub early_participants: Vec<u8>,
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
    first_damage_step: bool,
    early_participants: Vec<u8>,
    kept: [bool; 2],
    declarations: [Option<MulliganDeclaration>; 2],
    mulligans: [u8; 2],
    bottom: [u8; 2],
    outcome: Option<Outcome>,
}
impl Combat {
    // Being blocked persists after the last blocker leaves combat. Trample is
    // what permits the remaining damage to reach the defending player.
    fn player_damage(&self, power: u16, trample: bool) -> u16 {
        if self.blockers.is_empty() {
            if !self.blocked || trample {
                power
            } else {
                0
            }
        } else {
            self.assigned_player
        }
    }
}
fn is_mulligan(declaration: Option<MulliganDeclaration>) -> bool {
    match declaration {
        Some(value) => value == MulliganDeclaration::Mulligan,
        None => false,
    }
}
// These bounded vector operations use upstream extraction models for index/resize.
// Keep order: library top is last; removing a hand card shifts the remaining pile.
fn remove_card(pile: &mut Vec<Card>, index: usize) -> Card {
    let card = pile[index];
    let mut i = index;
    while i + 1 < pile.len() {
        pile[i] = pile[i + 1];
        i += 1;
    }
    pile.resize(pile.len() - 1, card);
    card
}
fn pop_card(pile: &mut Vec<Card>) -> Option<Card> {
    if pile.is_empty() {
        None
    } else {
        let last = pile.len() - 1;
        Some(remove_card(pile, last))
    }
}
fn draw_seven(library: &mut Vec<Card>) -> Vec<Card> {
    let mut hand = Vec::new();
    let mut i = 0;
    while i < 7 {
        hand.push(pop_card(library).unwrap());
        i += 1;
    }
    hand
}
fn add_block_action(actions: &mut Vec<Action>, blocker: u8, attacker: u8, allowed: bool) {
    if allowed {
        actions.push(Action::Block { blocker, attacker });
    }
}

/// Damage is collected before any state-based action. The same source semantics
/// apply on both sides of combat; a source dying in this step still contributes.
struct DamageLedger {
    damage: [u16; 80],
    deathtouch: [bool; 80],
    gain: [u16; 2],
    face: u16,
}
impl DamageLedger {
    fn new() -> Self {
        Self {
            damage: [0; 80],
            deathtouch: [false; 80],
            gain: [0; 2],
            face: 0,
        }
    }
    fn creature(&mut self, controller: usize, target: u8, source: keywords::Keywords, amount: u16) {
        self.damage[target as usize] += amount;
        if source.deathtouch_hit(amount) {
            self.deathtouch[target as usize] = true;
        }
        self.gain[controller] += source.lifelink_gain(amount);
    }
    fn player(&mut self, controller: usize, source: keywords::Keywords, amount: u16) {
        self.face += amount;
        self.gain[controller] += source.lifelink_gain(amount);
    }
}

impl Seat {
    fn tap_payment(&mut self, payment: &[usize]) {
        let mut i = 0;
        while i < payment.len() {
            self.board[payment[i]].tapped = true;
            i += 1;
        }
    }

    fn mark_damage(&mut self, damage: &[u16; 80]) {
        let mut i = 0;
        while i < self.board.len() {
            let id = self.board[i].id;
            self.board[i].damage += damage[id as usize];
            i += 1;
        }
    }
    fn remove_lethal(&mut self, deathtouch: &[bool; 80]) {
        let mut survivors = Vec::new();
        let mut i = 0;
        while i < self.board.len() {
            let p = self.board[i].clone();
            if !p.card.is_land()
                && (lethal(p.card.facts().toughness, p.damage) || deathtouch[p.id as usize])
            {
                self.graveyard.push(p.card);
            } else {
                survivors.push(p);
            }
            i += 1;
        }
        self.board = survivors;
    }
    fn clear_damage(&mut self) {
        let mut i = 0;
        while i < self.board.len() {
            self.board[i].damage = 0;
            i += 1;
        }
    }
    fn untap(&mut self) {
        let mut i = 0;
        while i < self.board.len() {
            self.board[i].tapped = false;
            self.board[i].sick = false;
            i += 1;
        }
    }
    fn check_invariants(&self, ids: &mut Vec<u8>) -> Result<(), InvariantError> {
        if self.hand.len() + self.library.len() + self.board.len() + self.graveyard.len() != 40 {
            return Err(InvariantError::CardConservation);
        }
        let mut i = 0;
        while i < self.board.len() {
            let p = self.board[i].clone();
            if p.id >= 80 || ids.contains(&p.id) {
                return Err(InvariantError::PermanentIds);
            }
            ids.push(p.id);
            if !p.card.is_land() && lethal(p.card.facts().toughness, p.damage) {
                return Err(InvariantError::LethalSurvivor);
            }
            i += 1;
        }
        Ok(())
    }

    fn new(deck: Deck, rng: &mut u64) -> Self {
        let mut library = deck.cards();
        shuffle(&mut library, rng);
        let hand = draw_seven(&mut library);
        Self {
            life: 20,
            hand,
            library,
            graveyard: Vec::new(),
            board: Vec::new(),
        }
    }
}
/// SplitMix64 and rejection-sampled Fisher-Yates: fully specified across platforms.
fn random(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
fn shuffle(pile: &mut [Card], rng: &mut u64) {
    let mut i = pile.len();
    while i > 1 {
        i -= 1;
        let n = (i + 1) as u64;
        let threshold = 0u64.wrapping_sub(n) % n;
        let r = loop {
            let r = random(rng);
            if r >= threshold {
                break r;
            }
        };
        pile.swap(i, (r % n) as usize);
    }
}
impl Game {
    pub fn new(seed: u64, decks: [Deck; 2]) -> Self {
        let mut rng = seed;
        let seats = [Seat::new(decks[0], &mut rng), Seat::new(decks[1], &mut rng)];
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
            first_damage_step: false,
            early_participants: vec![],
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
            life: [self.seats[0].life, self.seats[1].life],
            hand: self.seats[viewer.index()].hand.clone(),
            hand_sizes: [self.seats[0].hand.len(), self.seats[1].hand.len()],
            library_sizes: [self.seats[0].library.len(), self.seats[1].library.len()],
            boards: [self.seats[0].board.clone(), self.seats[1].board.clone()],
            graveyards: [
                self.seats[0].graveyard.clone(),
                self.seats[1].graveyard.clone(),
            ],
            combat: self.combat.clone(),
            first_damage_step: self.first_damage_step,
            early_participants: self.early_participants.clone(),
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
    fn permanent(&self, player: Player, id: u8) -> Option<Permanent> {
        let board = &self.seats[player.index()].board;
        let mut i = 0;
        while i < board.len() {
            if board[i].id == id {
                return Some(board[i].clone());
            }
            i += 1;
        }
        None
    }
    fn payment(&self, card: Card) -> Option<Vec<usize>> {
        let colored = card.facts().colored;
        let generic = card.facts().generic;
        let color = card.facts().color;
        let board = &self.seats[self.active.index()].board;
        let mut result = Vec::new();
        let mut i = 0;
        while i < board.len() && result.len() < colored as usize {
            let p = board[i].clone();
            if p.card.is_land() && !p.tapped && p.card.facts().color == color {
                result.push(i);
            }
            i += 1;
        }
        if result.len() != colored as usize {
            return None;
        }
        i = 0;
        while i < board.len() && result.len() < (colored + generic) as usize {
            let p = board[i].clone();
            if p.card.is_land() && !p.tapped && !result.contains(&i) {
                result.push(i);
            }
            i += 1;
        }
        if result.len() == (colored + generic) as usize {
            Some(result)
        } else {
            None
        }
    }
    fn deals_damage(&self, p: &Permanent) -> bool {
        p.card.keywords().deals_in_step(
            self.first_damage_step,
            self.early_participants.contains(&p.id),
        )
    }
    fn pending_damage(&self) -> Option<usize> {
        let mut i = 0;
        while i < self.combat.len() {
            let c = self.combat[i].clone();
            let mut assigned = c.assigned_player;
            let mut j = 0;
            while j < c.assigned.len() {
                assigned += c.assigned[j];
                j += 1;
            }
            if let Some(p) = self.permanent(self.active, c.attacker) {
                if self.deals_damage(&p)
                    && !c.blockers.is_empty()
                    && assigned < p.card.facts().power
                {
                    return Some(i);
                }
            }
            i += 1;
        }
        None
    }
    // This bounded static program is active only in its owner's graveyard.
    // Basic green lands are exactly Forests in the supported registry.
    fn attacker_trample(&self, source: Card) -> bool {
        if source.keywords().trample {
            return true;
        }
        let seat = &self.seats[self.active.index()];
        let mut grant = false;
        let mut i = 0;
        while i < seat.graveyard.len() {
            grant = grant || seat.graveyard[i].grants_graveyard_trample();
            i += 1;
        }
        let mut forest = false;
        let mut j = 0;
        while j < seat.board.len() {
            let card = seat.board[j].card;
            forest = forest || (card.is_land() && card.facts().color == Color::Green);
            j += 1;
        }
        grant && forest
    }
    fn can_assign_player(&self, c: &Combat) -> bool {
        let Some(a) = self.permanent(self.active, c.attacker) else {
            return false;
        };
        if !self.attacker_trample(a.card) {
            return false;
        }
        let mut j = 0;
        let mut legal = true;
        while j < c.blockers.len() {
            match self.permanent(self.active.other(), c.blockers[j]) {
                Some(b) => {
                    legal = legal
                        && a.card.keywords().lethal_assignment(
                            b.card.facts().toughness,
                            b.damage,
                            c.assigned[j],
                        );
                }
                None => legal = false,
            }
            j += 1;
        }
        legal
    }
    fn flying_block_legal(&self, blocker: Card, attacker: u8) -> bool {
        match self.permanent(self.active, attacker) {
            Some(p) => blocker.keywords().can_block_flying(p.card.keywords()),
            None => false,
        }
    }
    fn attacker_used(&self, id: u8) -> bool {
        let mut i = 0;
        while i < self.combat.len() {
            if self.combat[i].attacker == id {
                return true;
            }
            i += 1;
        }
        false
    }
    fn blocker_used(&self, id: u8) -> bool {
        let mut i = 0;
        while i < self.combat.len() {
            if self.combat[i].blockers.contains(&id) {
                return true;
            }
            i += 1;
        }
        false
    }
    fn combat_index(&self, attacker: u8) -> usize {
        let mut i = 0;
        while i < self.combat.len() {
            if self.combat[i].attacker == attacker {
                return i;
            }
            i += 1;
        }
        panic!("validated attacker must exist")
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
            Phase::Bottom => {
                let mut i = 0;
                while i < seat.hand.len() {
                    actions.push(Action::Bottom(i));
                    i += 1;
                }
            }
            Phase::Main1 | Phase::Main2 => {
                let mut i = 0;
                while i < seat.hand.len() {
                    let c = &seat.hand[i];
                    if c.is_land() {
                        if !self.land_played {
                            actions.push(Action::PlayLand(i));
                        }
                    } else if self.payment(*c).is_some() {
                        actions.push(Action::Cast(i));
                    }
                    i += 1;
                }
                actions.push(Action::Pass);
            }
            Phase::Attack => {
                let mut i = 0;
                while i < seat.board.len() {
                    let p = &seat.board[i];
                    if !p.card.is_land()
                        && !p.tapped
                        && p.card.keywords().control_eligible(p.sick)
                        && !self.attacker_used(p.id)
                    {
                        actions.push(Action::Attack(p.id));
                    }
                    i += 1;
                }
                actions.push(Action::FinishAttacks);
            }
            Phase::Block => {
                let mut p_index = 0;
                while p_index < seat.board.len() {
                    let p = seat.board[p_index].clone();
                    if !p.card.is_land() && !p.tapped && !self.blocker_used(p.id) {
                        let mut c_index = 0;
                        while c_index < self.combat.len() {
                            let attacker = self.combat[c_index].attacker;
                            let allowed = self.flying_block_legal(p.card, attacker);
                            add_block_action(&mut actions, p.id, attacker, allowed);
                            c_index += 1;
                        }
                    }
                    p_index += 1;
                }
                actions.push(Action::FinishBlocks);
            }
            Phase::Damage => {
                if let Some(index) = self.pending_damage() {
                    let c = &self.combat[index];
                    if self.can_assign_player(c) {
                        actions.push(Action::AssignPlayer {
                            attacker: c.attacker,
                        });
                    }
                    let mut j = 0;
                    while j < c.blockers.len() {
                        actions.push(Action::Assign {
                            attacker: c.attacker,
                            blocker: c.blockers[j],
                        });
                        j += 1;
                    }
                }
            }
            Phase::Cleanup => {
                let mut i = 0;
                while i < seat.hand.len() {
                    actions.push(Action::Discard(i));
                    i += 1;
                }
            }
        }
        actions.push(Action::Concede);
        actions
    }
    /// Validation precedes all mutation, including RNG updates. Err is atomic.
    pub fn apply(&mut self, player: Player, action: Action) -> Result<(), ActionError> {
        if self.outcome.is_some() {
            return Err(ActionError::GameOver);
        }
        if player != self.actor {
            return Err(ActionError::WrongPlayer {
                expected: self.actor,
                actual: player,
            });
        }
        if !self.legal_actions().contains(&action) {
            return Err(ActionError::IllegalAction {
                action,
                phase: self.phase,
            });
        }
        let i = self.actor.index();
        match action {
            Action::Keep | Action::Mulligan => {
                self.declarations[i] = Some(if action == Action::Mulligan {
                    MulliganDeclaration::Mulligan
                } else {
                    MulliganDeclaration::Keep
                });
                if let Some(j) = self.next_declaration() {
                    self.actor = if j == 0 { Player::One } else { Player::Two };
                } else {
                    let mut j = 0;
                    while j < 2 {
                        if is_mulligan(self.declarations[j]) {
                            self.mulligans[j] += 1;
                            let s = &mut self.seats[j];
                            let mut k = 0;
                            while k < s.hand.len() {
                                s.library.push(s.hand[k]);
                                k += 1;
                            }
                            s.hand = Vec::new();
                            shuffle(&mut s.library, &mut self.rng);
                            s.hand = draw_seven(&mut s.library);
                            self.bottom[j] = self.mulligans[j];
                        } else {
                            self.kept[j] = true;
                        }
                        j += 1;
                    }
                    self.declarations = [None; 2];
                    self.advance_mulligan();
                }
            }
            Action::Bottom(index) => {
                let c = remove_card(&mut self.seats[i].hand, index);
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
                    let payment = self.payment(c).unwrap();
                    self.seats[i].tap_payment(&payment);
                }
                remove_card(&mut self.seats[i].hand, index);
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
                let mut n = 0;
                while self.seats[i].board[n].id != id {
                    n += 1;
                }
                self.seats[i].board[n].tapped =
                    self.seats[i].board[n].card.keywords().taps_to_attack();
                self.combat.push(Combat {
                    attacker: id,
                    blockers: vec![],
                    blocked: false,
                    assigned: vec![],
                    assigned_player: 0,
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
                let index = self.combat_index(attacker);
                let c = &mut self.combat[index];
                c.blockers.push(blocker);
                c.assigned.push(0);
                c.blocked = true;
            }
            Action::FinishBlocks => {
                self.phase = Phase::Damage;
                self.actor = self.active;
                self.begin_damage();
                self.advance_damage();
            }
            Action::Assign { attacker, blocker } => {
                let index = self.combat_index(attacker);
                let c = &mut self.combat[index];
                let mut n = 0;
                while c.blockers[n] != blocker {
                    n += 1;
                }
                c.assigned[n] += 1;
                self.advance_damage();
            }
            Action::AssignPlayer { attacker } => {
                let index = self.combat_index(attacker);
                self.combat[index].assigned_player += 1;
                self.advance_damage();
            }
            Action::Discard(index) => {
                let c = remove_card(&mut self.seats[i].hand, index);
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
    fn next_declaration(&self) -> Option<usize> {
        let mut i = 0;
        while i < 2 {
            if !self.kept[i] && self.declarations[i].is_none() {
                return Some(i);
            }
            i += 1;
        }
        None
    }
    fn next_bottom(&self) -> Option<usize> {
        let mut i = 0;
        while i < 2 {
            if self.bottom[i] > 0 {
                return Some(i);
            }
            i += 1;
        }
        None
    }
    fn next_unkept(&self) -> Option<usize> {
        let mut i = 0;
        while i < 2 {
            if !self.kept[i] {
                return Some(i);
            }
            i += 1;
        }
        None
    }
    fn advance_mulligan(&mut self) {
        if let Some(i) = self.next_bottom() {
            self.phase = Phase::Bottom;
            self.actor = if i == 0 { Player::One } else { Player::Two };
        } else if let Some(i) = self.next_unkept() {
            self.phase = Phase::Mulligan;
            self.actor = if i == 0 { Player::One } else { Player::Two };
        } else {
            self.phase = Phase::Main1;
            self.actor = self.active;
        }
    }
    fn begin_damage(&mut self) {
        self.early_participants = Vec::new();
        let mut i = 0;
        while i < self.combat.len() {
            let c = self.combat[i].clone();
            if let Some(p) = self.permanent(self.active, c.attacker) {
                if p.card.keywords().early_damage() {
                    self.early_participants.push(p.id);
                }
            }
            let mut j = 0;
            while j < c.blockers.len() {
                if let Some(p) = self.permanent(self.active.other(), c.blockers[j]) {
                    if p.card.keywords().early_damage() {
                        self.early_participants.push(p.id);
                    }
                }
                j += 1;
            }
            i += 1;
        }
        self.first_damage_step = !self.early_participants.is_empty();
    }
    // Remove dead participants between steps, but retain the historical blocked
    // flag. A double-striker whose last blocker dies remains blocked (CR 509.1h).
    fn surviving_combat(&mut self) {
        let mut combat = Vec::new();
        let mut i = 0;
        while i < self.combat.len() {
            let mut c = self.combat[i].clone();
            if self.permanent(self.active, c.attacker).is_some() {
                let mut blockers = Vec::new();
                let mut assigned = Vec::new();
                let mut j = 0;
                while j < c.blockers.len() {
                    if self.permanent(self.active.other(), c.blockers[j]).is_some() {
                        blockers.push(c.blockers[j]);
                        assigned.push(0);
                    }
                    j += 1;
                }
                c.blockers = blockers;
                c.assigned = assigned;
                c.assigned_player = 0;
                combat.push(c);
            }
            i += 1;
        }
        self.combat = combat;
    }
    fn resolve_damage_step(&mut self) {
        let mut ledger = DamageLedger::new();
        let active = self.active.index();
        let defender = self.active.other().index();
        let mut c_index = 0;
        while c_index < self.combat.len() {
            let c = self.combat[c_index].clone();
            if let Some(a) = self.permanent(self.active, c.attacker) {
                let ak = a.card.keywords();
                let a_deals = self.deals_damage(&a);
                if a_deals {
                    let player_damage =
                        c.player_damage(a.card.facts().power, self.attacker_trample(a.card));
                    ledger.player(active, ak, player_damage);
                }
                let mut j = 0;
                while j < c.blockers.len() {
                    if let Some(b) = self.permanent(self.active.other(), c.blockers[j]) {
                        if a_deals {
                            let amount = c.assigned[j];
                            ledger.creature(active, b.id, ak, amount);
                        }
                        if self.deals_damage(&b) {
                            let amount = b.card.facts().power;
                            ledger.creature(defender, a.id, b.card.keywords(), amount);
                        }
                    }
                    j += 1;
                }
            }
            c_index += 1;
        }
        // Lifelink is a damage result, not a trigger or generic life-loss result.
        // Apply simultaneous gains before truncating terminal negative life:
        // max(0, life + gain - damage), never max(0, life - damage) + gain.
        self.seats[active].life += ledger.gain[active];
        self.seats[defender].life = lose_life(
            self.seats[defender].life + ledger.gain[defender],
            ledger.face,
        );
        self.seats[0].mark_damage(&ledger.damage);
        self.seats[1].mark_damage(&ledger.damage);
        self.seats[0].remove_lethal(&ledger.deathtouch);
        self.seats[1].remove_lethal(&ledger.deathtouch);
        if self.seats[defender].life == 0 {
            self.outcome = Some(Outcome {
                winner: self.active,
                reason: Loss::Life,
            });
        }
    }
    fn advance_damage(&mut self) {
        if self.pending_damage().is_some() {
            return;
        }
        self.resolve_damage_step();
        if self.first_damage_step && self.outcome.is_none() {
            self.first_damage_step = false;
            self.surviving_combat();
            if self.pending_damage().is_some() {
                return;
            }
            self.resolve_damage_step();
        }
        self.combat = Vec::new();
        self.early_participants = Vec::new();
        self.first_damage_step = false;
        self.phase = Phase::Main2;
    }
    fn cleanup(&mut self) {
        if self.seats[self.active.index()].hand.len() > 7 {
            return;
        }
        self.seats[0].clear_damage();
        self.seats[1].clear_damage();
        self.active = self.active.other();
        self.actor = self.active;
        self.turn += 1;
        self.land_played = false;
        let seat = &mut self.seats[self.active.index()];
        seat.untap();
        if let Some(c) = pop_card(&mut seat.library) {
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
    pub fn check_invariants(&self) -> Result<(), InvariantError> {
        let mut ids = vec![];
        self.seats[0].check_invariants(&mut ids)?;
        self.seats[1].check_invariants(&mut ids)?;
        if self.next_id > 80 || self.turn > 83 {
            return Err(InvariantError::Capacity);
        }
        // Each side has at most 40 creatures of power <=5, with at most two
        // damage steps per turn. The finite library bounds the game to 83 turns.
        if self.seats[0].life > 20 + self.turn * 400 || self.seats[1].life > 20 + self.turn * 400 {
            return Err(InvariantError::LifeBound);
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
        if let Some(a) = actions
            .iter()
            .find(|a| matches!(a, Action::AssignPlayer { .. }))
        {
            return Some(a.clone());
        }
        for a in actions {
            if let Action::Assign { attacker, blocker } = a {
                let c = o.combat.iter().find(|c| c.attacker == *attacker).unwrap();
                let n = c.blockers.iter().position(|b| b == blocker).unwrap();
                let p = o.boards[o.active.other().index()]
                    .iter()
                    .find(|p| p.id == *blocker)
                    .unwrap();
                let source = o.boards[o.active.index()]
                    .iter()
                    .find(|p| p.id == *attacker)
                    .unwrap();
                if !source.card.keywords().lethal_assignment(
                    p.card.facts().toughness,
                    p.damage,
                    c.assigned[n],
                ) {
                    return Some(a.clone());
                }
            }
        }
    }
    actions.first().cloned()
}

#[cfg(test)]
mod tests;
