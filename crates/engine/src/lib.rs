//! Deterministic two-deck rules. Game internals are private; policies consume Observation.
#![forbid(unsafe_code)]
pub mod activated;
pub mod cards;
pub mod effects;
pub mod interaction;
pub mod keywords;
pub mod registry;
pub mod spells;
pub mod tokens;
pub mod triggers;

// The selected creation programs produce at most two non-triggering tokens per
// physical card. The expanded composition proof must account for this budget.
pub const OBJECT_CAPACITY: usize = 240;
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
    /// None means both players lost in the same state-based action check.
    pub winner: Option<Player>,
    pub reason: Loss,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Permanent {
    pub id: u8,
    /// Physical card definition, or the originating card definition for a token.
    /// A token's characteristics come exclusively from `token`, not this handle.
    pub card: Card,
    pub token: Option<tokens::Definition>,
    pub tapped: bool,
    pub sick: bool,
    pub damage: u16,
    /// Persistent +1/+1 counters belong to this battlefield object.
    pub plus_one_counters: u16,
    pub temporary: spells::Temporary,
}
impl Permanent {
    pub fn name(&self) -> &'static str {
        match self.token {
            Some(token) => token.name(),
            None => self.card.facts().name,
        }
    }
    pub fn is_land(&self) -> bool {
        self.token.is_none() && self.card.is_land()
    }
    pub fn color(&self) -> Color {
        match self.token {
            Some(token) => token.color(),
            None => self.card.facts().color,
        }
    }
    fn intrinsic_ability(&self) -> registry::Ability {
        if self.token.is_some() {
            registry::Ability::Vanilla
        } else {
            self.card.facts().ability
        }
    }
    fn printed_power(&self) -> u16 {
        match self.token {
            Some(token) => token.power(),
            None => self.card.facts().power,
        }
    }
    fn printed_toughness(&self) -> u16 {
        match self.token {
            Some(token) => token.toughness(),
            None => self.card.facts().toughness,
        }
    }
    fn activation_source(&self) -> activated::Source {
        activated::Source {
            creature: !self.is_land(),
            tapped: self.tapped,
            sick: self.sick,
            haste: self.keywords().haste,
        }
    }
    fn damage_after_prevention(&self, amount: u16) -> u16 {
        match self.intrinsic_ability() {
            registry::Ability::PreventDamage(effect, _) => effect.damage(amount),
            _ => amount,
        }
    }
    pub fn power(&self) -> i16 {
        self.printed_power() as i16 + self.temporary.power + self.plus_one_counters as i16
    }
    pub fn toughness(&self) -> i16 {
        self.printed_toughness() as i16 + self.temporary.toughness + self.plus_one_counters as i16
    }
    pub fn combat_power(&self) -> u16 {
        let power = self.power();
        if power > 0 {
            power as u16
        } else {
            0
        }
    }
    pub fn lethal_toughness(&self) -> u16 {
        let toughness = self.toughness();
        if toughness > 0 {
            toughness as u16
        } else {
            0
        }
    }
    pub fn keywords(&self) -> keywords::Keywords {
        let intrinsic = match self.token {
            Some(token) => token.keywords(),
            None => self.card.keywords(),
        };
        spells::union(intrinsic, self.temporary.grants)
    }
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
    PlaceTrigger {
        index: usize,
        targets: Targets,
    },
    RemoveUnplaceableTrigger(usize),
    Keep,
    Mulligan,
    Bottom(usize),
    PlayLand(usize),
    ActivateMana(u8),
    Activate {
        source: u8,
        payment: interaction::ManaPool,
        targets: Targets,
    },
    CastPaid {
        hand: usize,
        payment: interaction::ManaPool,
    },
    CastTargeted {
        hand: usize,
        payment: interaction::ManaPool,
        targets: Targets,
    },
    Pass,
    Attack(u8),
    FinishAttacks,
    Block {
        blocker: u8,
        attacker: u8,
    },
    FinishBlocks,
    Assign {
        attacker: u8,
        blocker: u8,
    },
    AssignPlayer {
        attacker: u8,
    },
    Discard(usize),
    Concede,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MulliganDeclaration {
    Keep,
    Mulligan,
}

/// The next turn-based action occurs only after this priority window closes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PriorityPoint {
    Upkeep,
    Draw,
    BeginningCombat,
    AfterAttackers,
    AfterBlockers,
    AfterFirstDamage,
    AfterDamage,
    EndCombat,
    EndStep,
}

/// Supported "any target" objects: players and battlefield creatures. The
/// registry excludes planeswalkers and battles. IDs identify objects, not slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Player(Player),
    Creature(u8),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Targets {
    None,
    One(Target),
    Two(Target, Target),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackSpell {
    /// Activation payload copied at announcement; resolution does not require
    /// the source object to remain on the battlefield.
    pub ability: Option<(u8, spells::Program)>,
    pub targets: Targets,
    pub card: Card,
    pub controller: Player,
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
    pub priority_point: Option<PriorityPoint>,
    pub mana: [interaction::ManaPool; 2],
    pub stack: Vec<StackSpell>,
    pub triggers: triggers::Batch,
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
    priority_point: Option<PriorityPoint>,
    mana: [interaction::ManaPool; 2],
    stack: Vec<StackSpell>,
    triggers: triggers::Batch,
    priority: interaction::PriorityWindow,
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
fn pop_spell(stack: &mut Vec<StackSpell>) -> Option<StackSpell> {
    if stack.is_empty() {
        None
    } else {
        let last = stack.len() - 1;
        let spell = stack[last].clone();
        stack.resize(last, spell.clone());
        Some(spell)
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
    damage: [u16; OBJECT_CAPACITY],
    deathtouch: [bool; OBJECT_CAPACITY],
    gain: [u16; 2],
    face: u16,
}
impl DamageLedger {
    fn new() -> Self {
        Self {
            damage: [0; OBJECT_CAPACITY],
            deathtouch: [false; OBJECT_CAPACITY],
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
    fn mark_damage(&mut self, damage: &[u16; OBJECT_CAPACITY]) {
        let mut i = 0;
        while i < self.board.len() {
            let id = self.board[i].id;
            self.board[i].damage += damage[id as usize];
            i += 1;
        }
    }
    fn remove_lethal(&mut self, deathtouch: &[bool; OBJECT_CAPACITY]) {
        let mut survivors = Vec::new();
        let mut i = 0;
        while i < self.board.len() {
            let p = self.board[i].clone();
            if !p.is_land() && (lethal(p.lethal_toughness(), p.damage) || deathtouch[p.id as usize])
            {
                if p.token.is_none() {
                    self.graveyard.push(p.card);
                }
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
            self.board[i].temporary = spells::Temporary::NONE;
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
    fn physical_board_count(&self) -> usize {
        let mut count = 0;
        let mut n = 0;
        while n < self.board.len() {
            if self.board[n].token.is_none() {
                count += 1;
            }
            n += 1;
        }
        count
    }
    fn check_invariants(&self, ids: &mut Vec<u8>, stacked: usize) -> Result<(), InvariantError> {
        if self.hand.len()
            + self.library.len()
            + self.physical_board_count()
            + self.graveyard.len()
            + stacked
            != 40
        {
            return Err(InvariantError::CardConservation);
        }
        let mut i = 0;
        while i < self.board.len() {
            let p = self.board[i].clone();
            if p.id as usize >= OBJECT_CAPACITY || ids.contains(&p.id) {
                return Err(InvariantError::PermanentIds);
            }
            ids.push(p.id);
            if !p.is_land() && lethal(p.lethal_toughness(), p.damage) {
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
            priority_point: None,
            mana: [interaction::ManaPool::empty(); 2],
            stack: vec![],
            triggers: triggers::Batch::new(Player::One, vec![]),
            priority: interaction::PriorityWindow::new(Player::One),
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
            priority_point: self.priority_point,
            mana: self.mana,
            stack: self.stack.clone(),
            triggers: self.triggers.clone(),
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
    /// Expand a pre-priority replay menu into explicit actions. This adapter
    /// is for historical recordings, never a legal-action mask for policies.
    pub fn legacy_action_sequences(&self) -> Vec<Vec<Action>> {
        if !matches!(self.phase, Phase::Main1 | Phase::Main2) {
            return self.legal_actions().into_iter().map(|a| vec![a]).collect();
        }
        let seat = &self.seats[self.active.index()];
        let mut menu = Vec::new();
        for (hand, card) in seat.hand.iter().enumerate() {
            if card.is_land() {
                if !self.land_played {
                    menu.push(vec![Action::PlayLand(hand)]);
                }
            } else if let Some(sources) = self.legacy_payment(*card) {
                let mut payment = interaction::ManaPool::empty();
                let mut sequence = Vec::new();
                for index in sources {
                    let source = &seat.board[index];
                    payment = payment.add(mana_kind(source.card), 1).unwrap();
                    sequence.push(Action::ActivateMana(source.id));
                }
                sequence.push(Action::CastPaid { hand, payment });
                sequence.push(Action::Pass);
                sequence.push(Action::Pass);
                menu.push(sequence);
            }
        }
        menu.push(vec![Action::Pass, Action::Pass]);
        menu.push(vec![Action::Concede]);
        menu
    }

    fn legacy_payment(&self, card: Card) -> Option<Vec<usize>> {
        let colored = card.facts().colored;
        let generic = card.facts().generic;
        let color = card.facts().color;
        let board = &self.seats[self.active.index()].board;
        let mut result = Vec::new();
        let mut i = 0;
        while i < board.len() && result.len() < colored as usize {
            let p = board[i].clone();
            if p.is_land() && !p.tapped && p.card.facts().color == color {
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
            if p.is_land() && !p.tapped && !result.contains(&i) {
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
        p.keywords().deals_in_step(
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
                if self.deals_damage(&p) && !c.blockers.is_empty() && assigned < p.combat_power() {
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
            forest = forest
                || (seat.board[j].token.is_none()
                    && card.is_land()
                    && card.facts().color == Color::Green);
            j += 1;
        }
        grant && forest
    }
    fn can_assign_player(&self, c: &Combat) -> bool {
        let Some(a) = self.permanent(self.active, c.attacker) else {
            return false;
        };
        if !(a.keywords().trample || self.attacker_trample(a.card)) {
            return false;
        }
        let mut j = 0;
        let mut legal = true;
        while j < c.blockers.len() {
            match self.permanent(self.active.other(), c.blockers[j]) {
                Some(b) => {
                    legal = legal
                        && a.keywords().lethal_assignment(
                            b.lethal_toughness(),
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
    fn flying_block_legal(&self, blocker: &Permanent, attacker: u8) -> bool {
        match self.permanent(self.active, attacker) {
            Some(p) => blocker.keywords().can_block_flying(p.keywords()),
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
        if self.triggers.actor().is_some() {
            return self.trigger_actions();
        }
        if self.priority_point.is_some() {
            self.priority_actions()
        } else {
            self.decision_actions()
        }
    }
    fn priority_actions(&self) -> Vec<Action> {
        let mut actions = self.mana_actions();
        self.add_spell_actions(&mut actions);
        self.add_activation_actions(&mut actions);
        actions.push(Action::Pass);
        actions.push(Action::Concede);
        actions
    }
    fn target_legal(&self, target: Target) -> bool {
        match target {
            Target::Player(_) => true,
            Target::Creature(id) => match self.permanent(Player::One, id) {
                Some(p) => !p.is_land(),
                None => match self.permanent(Player::Two, id) {
                    Some(p) => !p.is_land(),
                    None => false,
                },
            },
        }
    }
    fn damage_targets(&self) -> Vec<Target> {
        let mut result = Vec::new();
        result.push(Target::Player(Player::One));
        result.push(Target::Player(Player::Two));
        append_creature_targets(&self.seats[0].board, &mut result);
        append_creature_targets(&self.seats[1].board, &mut result);
        result
    }
    fn add_spell_actions(&self, actions: &mut Vec<Action>) {
        let sorcery = self.priority_point.is_none()
            && self
                .priority
                .sorcery_timing(self.actor, self.phase, self.stack.is_empty());
        let targets = self.damage_targets();
        let pool = self.mana[self.actor.index()];
        add_hand_casts(
            &self.seats[self.actor.index()].hand,
            pool,
            sorcery,
            &targets,
            actions,
        );
        *actions = self.filter_spell_actions(actions);
    }
    fn filter_spell_actions(&self, actions: &[Action]) -> Vec<Action> {
        let mut filtered = Vec::new();
        let mut n = 0;
        while n < actions.len() {
            let action = actions[n].clone();
            let legal = self.program_action_legal(action.clone());
            if legal {
                filtered.push(action);
            }
            n += 1;
        }
        filtered
    }
    fn program_action_legal(&self, action: Action) -> bool {
        match action {
            Action::CastTargeted { hand, targets, .. } => {
                let card = self.seats[self.actor.index()].hand[hand];
                match card.facts().ability {
                    registry::Ability::Spell(program) => {
                        self.program_targets_legal(program, targets)
                    }
                    _ => true,
                }
            }
            _ => true,
        }
    }
    /// Legality is rechecked for every target. No state-based actions run
    /// between the two instructions of a single spell (CR 608.2b, 704.4).
    fn damage_target(&mut self, target: Target, amount: u16) {
        if !self.target_legal(target) {
            return;
        }
        match target {
            Target::Player(player) => {
                let i = player.index();
                self.seats[i].life = lose_life(self.seats[i].life, amount);
            }
            Target::Creature(id) => {
                let mut seat = 0;
                while seat < 2 {
                    let mut i = 0;
                    while i < self.seats[seat].board.len() {
                        if self.seats[seat].board[i].id == id {
                            let dealt = self.seats[seat].board[i].damage_after_prevention(amount);
                            self.seats[seat].board[i].damage += dealt;
                        }
                        i += 1;
                    }
                    seat += 1;
                }
            }
        }
    }
    fn resolve_spell(&mut self, spell: StackSpell) {
        if let Some((_, program)) = spell.ability {
            self.resolve_program(&spell, program);
            return;
        }
        let controller = spell.controller.index();
        match spell.card.facts().ability {
            registry::Ability::Spell(program) => self.resolve_program(&spell, program),
            registry::Ability::Damage { first, second } => {
                // Earlier registry records retain their compact damage encoding,
                // but execute the same typed instruction as other spell programs.
                match spell.targets {
                    Targets::One(_) => {
                        self.execute_instruction(
                            &spell,
                            spells::Instruction::Damage {
                                source: spells::SourceBinding::ThisSpell,
                                target: spells::TargetSlot::First,
                                amount: spells::Quantity::Fixed(first),
                            },
                            true,
                            false,
                        );
                    }
                    Targets::Two(_, _) => {
                        self.execute_instruction(
                            &spell,
                            spells::Instruction::Damage {
                                source: spells::SourceBinding::ThisSpell,
                                target: spells::TargetSlot::First,
                                amount: spells::Quantity::Fixed(first),
                            },
                            true,
                            true,
                        );
                        self.execute_instruction(
                            &spell,
                            spells::Instruction::Damage {
                                source: spells::SourceBinding::ThisSpell,
                                target: spells::TargetSlot::Second,
                                amount: spells::Quantity::Fixed(second),
                            },
                            true,
                            true,
                        );
                    }
                    Targets::None => {}
                }
                // All targets illegal: no effect, then graveyard; partially
                // legal: only legal targets receive their specified damage.
                self.seats[controller].graveyard.push(spell.card);
                self.remove_lethal_with_triggers(&[false; OBJECT_CAPACITY]);
                self.surviving_combat();
                if self.seats[0].life == 0 || self.seats[1].life == 0 {
                    let winner = if self.seats[0].life == 0 && self.seats[1].life == 0 {
                        None
                    } else if self.seats[0].life == 0 {
                        Some(Player::Two)
                    } else {
                        Some(Player::One)
                    };
                    self.outcome = Some(Outcome {
                        winner,
                        reason: Loss::Life,
                    });
                }
            }
            _ => {
                self.seats[controller].board.push(Permanent {
                    id: self.next_id,
                    card: spell.card,
                    token: None,
                    tapped: false,
                    sick: true,
                    damage: 0,
                    plus_one_counters: 0,
                    temporary: spells::Temporary::NONE,
                });
                self.capture_trigger(
                    spell.controller,
                    self.next_id,
                    spell.card,
                    triggers::EventKind::EntersBattlefield,
                );
                self.next_id += 1;
            }
        }
    }
    fn decision_actions(&self) -> Vec<Action> {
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
                if self
                    .priority
                    .sorcery_timing(self.actor, self.phase, self.stack.is_empty())
                {
                    let mut i = 0;
                    while i < seat.hand.len() {
                        let c = &seat.hand[i];
                        if c.is_land() && !self.land_played {
                            actions.push(Action::PlayLand(i));
                        }
                        i += 1;
                    }
                }
                self.add_spell_actions(&mut actions);
                self.add_activation_actions(&mut actions);
                let mana_actions = self.mana_actions();
                let mut i = 0;
                while i < mana_actions.len() {
                    actions.push(mana_actions[i].clone());
                    i += 1;
                }
                actions.push(Action::Pass);
            }
            Phase::Attack => {
                let mut i = 0;
                while i < seat.board.len() {
                    let p = &seat.board[i];
                    if !p.is_land()
                        && !p.tapped
                        && p.keywords().control_eligible(p.sick)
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
                    if !p.is_land() && !p.tapped && !self.blocker_used(p.id) {
                        let mut c_index = 0;
                        while c_index < self.combat.len() {
                            let attacker = self.combat[c_index].attacker;
                            let allowed = self.flying_block_legal(&p, attacker);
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
            Action::RemoveUnplaceableTrigger(index) => {
                self.triggers.take(player, index).unwrap();
                self.actor = self.active;
            }
            Action::PlaceTrigger { index, targets } => {
                let captured = self.triggers.take(player, index).unwrap();
                self.stack.push(StackSpell {
                    ability: Some((captured.source.object, captured.program)),
                    targets,
                    card: captured.source.card,
                    controller: captured.source.controller,
                });
                self.priority = interaction::PriorityWindow::new(self.active);
                self.actor = self.active;
            }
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
            Action::PlayLand(index) => {
                let c = remove_card(&mut self.seats[i].hand, index);
                self.land_played = true;
                self.seats[i].board.push(Permanent {
                    id: self.next_id,
                    card: c,
                    token: None,
                    tapped: false,
                    sick: true,
                    damage: 0,
                    plus_one_counters: 0,
                    temporary: spells::Temporary::NONE,
                });
                self.next_id += 1;
                self.priority.acted(player);
            }
            Action::ActivateMana(id) => {
                let mut n = 0;
                while self.seats[i].board[n].id != id {
                    n += 1;
                }
                let source = &self.seats[i].board[n];
                let paid = source.basic_mana_payment(self.mana[i]).unwrap();
                self.mana[i] = paid.pool;
                self.seats[i].board[n].tapped = paid.tapped;
                self.priority.acted(player);
            }
            Action::Activate {
                source,
                payment,
                targets,
            } => {
                let mut n = 0;
                while self.seats[i].board[n].id != source {
                    n += 1;
                }
                let permanent = &self.seats[i].board[n];
                let card = permanent.card;
                let ability = card.activation().unwrap();
                let paid = ability
                    .prepare(permanent.activation_source(), self.mana[i], payment)
                    .unwrap();
                self.mana[i] = paid.pool;
                self.seats[i].board[n].tapped = paid.tapped;
                if let activated::Effect::Program(program) = ability.effect {
                    self.stack.push(StackSpell {
                        ability: Some((source, program)),
                        card,
                        controller: player,
                        targets,
                    });
                }
                self.priority.acted(player);
            }
            Action::CastPaid { hand, payment } => {
                let c = self.seats[i].hand[hand];
                self.mana[i] = self.mana[i].pay(c.facts().cost, payment).unwrap();
                remove_card(&mut self.seats[i].hand, hand);
                self.stack.push(StackSpell {
                    ability: None,
                    card: c,
                    controller: player,
                    targets: Targets::None,
                });
                self.priority.acted(player);
            }
            Action::CastTargeted {
                hand,
                payment,
                targets,
            } => {
                let c = self.seats[i].hand[hand];
                self.mana[i] = self.mana[i].pay(c.facts().cost, payment).unwrap();
                remove_card(&mut self.seats[i].hand, hand);
                self.stack.push(StackSpell {
                    ability: None,
                    card: c,
                    controller: player,
                    targets,
                });
                self.priority.acted(player);
            }
            Action::Pass => match self.priority.pass(player, self.stack.is_empty()) {
                Some(interaction::PassResult::Waiting) => {
                    self.actor = self.priority.holder();
                }
                Some(interaction::PassResult::Resolve) => {
                    let spell = pop_spell(&mut self.stack).unwrap();
                    self.resolve_spell(spell);
                    self.actor = self.active;
                }
                Some(interaction::PassResult::Advance) => {
                    self.mana = [interaction::ManaPool::empty(); 2];
                    self.actor = self.active;
                    self.advance_priority_window();
                }
                None => unreachable!("legal pass requires priority"),
            },
            Action::Attack(id) => {
                let mut n = 0;
                while self.seats[i].board[n].id != id {
                    n += 1;
                }
                self.seats[i].board[n].tapped = self.seats[i].board[n].keywords().taps_to_attack();
                self.combat.push(Combat {
                    attacker: id,
                    blockers: vec![],
                    blocked: false,
                    assigned: vec![],
                    assigned_player: 0,
                });
            }
            Action::FinishAttacks => {
                self.open_priority(PriorityPoint::AfterAttackers);
            }
            Action::Block { blocker, attacker } => {
                let index = self.combat_index(attacker);
                let c = &mut self.combat[index];
                c.blockers.push(blocker);
                c.assigned.push(0);
                c.blocked = true;
            }
            Action::FinishBlocks => {
                self.open_priority(PriorityPoint::AfterBlockers);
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
                    winner: Some(self.actor.other()),
                    reason: Loss::Concession,
                })
            }
        }
        if self.outcome.is_none() {
            if let Some(player) = self.triggers.actor() {
                self.actor = player;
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
            self.open_priority(PriorityPoint::Upkeep);
        }
    }
    fn begin_damage(&mut self) {
        self.early_participants = Vec::new();
        let mut i = 0;
        while i < self.combat.len() {
            let c = self.combat[i].clone();
            if let Some(p) = self.permanent(self.active, c.attacker) {
                if p.keywords().early_damage() {
                    self.early_participants.push(p.id);
                }
            }
            let mut j = 0;
            while j < c.blockers.len() {
                if let Some(p) = self.permanent(self.active.other(), c.blockers[j]) {
                    if p.keywords().early_damage() {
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
                let ak = a.keywords();
                let a_deals = self.deals_damage(&a);
                if a_deals {
                    let player_damage = c.player_damage(
                        a.combat_power(),
                        a.keywords().trample || self.attacker_trample(a.card),
                    );
                    ledger.player(active, ak, player_damage);
                }
                let mut j = 0;
                while j < c.blockers.len() {
                    if let Some(b) = self.permanent(self.active.other(), c.blockers[j]) {
                        if a_deals {
                            let amount = c.assigned[j];
                            ledger.creature(active, b.id, ak, b.damage_after_prevention(amount));
                        }
                        if self.deals_damage(&b) {
                            let amount = b.combat_power();
                            ledger.creature(
                                defender,
                                a.id,
                                b.keywords(),
                                a.damage_after_prevention(amount),
                            );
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
        self.remove_lethal_with_triggers(&ledger.deathtouch);
        if self.seats[defender].life == 0 {
            self.outcome = Some(Outcome {
                winner: Some(self.active),
                reason: Loss::Life,
            });
        }
    }
    fn advance_damage(&mut self) {
        if self.pending_damage().is_some() {
            return;
        }
        self.resolve_damage_step();
        if self.outcome.is_some() {
            self.finish_combat();
        } else if self.first_damage_step {
            self.first_damage_step = false;
            self.surviving_combat();
            self.open_priority(PriorityPoint::AfterFirstDamage);
        } else {
            self.surviving_combat();
            self.open_priority(PriorityPoint::AfterDamage);
        }
    }
    fn finish_combat(&mut self) {
        self.combat = Vec::new();
        self.early_participants = Vec::new();
        self.first_damage_step = false;
        self.priority_point = None;
        self.phase = Phase::Main2;
        self.actor = self.active;
    }
    fn open_priority(&mut self, point: PriorityPoint) {
        self.priority = interaction::PriorityWindow::new(self.active);
        self.actor = self.active;
        self.priority_point = Some(point);
    }
    fn advance_priority_window(&mut self) {
        let point = self.priority_point;
        self.priority_point = None;
        match point {
            Some(PriorityPoint::Upkeep) => {
                if self.turn == 1 {
                    self.phase = Phase::Main1;
                } else {
                    self.draw_for_turn();
                    if self.outcome.is_none() {
                        self.open_priority(PriorityPoint::Draw);
                    }
                }
            }
            Some(PriorityPoint::Draw) => self.phase = Phase::Main1,
            Some(PriorityPoint::BeginningCombat) => self.phase = Phase::Attack,
            Some(PriorityPoint::AfterAttackers) => {
                if self.combat.is_empty() {
                    self.open_priority(PriorityPoint::EndCombat);
                } else {
                    self.phase = Phase::Block;
                    self.actor = self.active.other();
                }
            }
            Some(PriorityPoint::AfterBlockers) => {
                self.phase = Phase::Damage;
                self.begin_damage();
                self.advance_damage();
            }
            Some(PriorityPoint::AfterFirstDamage) => self.advance_damage(),
            Some(PriorityPoint::AfterDamage) => self.open_priority(PriorityPoint::EndCombat),
            Some(PriorityPoint::EndCombat) => self.finish_combat(),
            Some(PriorityPoint::EndStep) => {
                self.phase = Phase::Cleanup;
                self.cleanup();
            }
            None => {
                if self.phase == Phase::Main1 {
                    self.phase = Phase::Attack;
                    self.open_priority(PriorityPoint::BeginningCombat);
                } else {
                    self.open_priority(PriorityPoint::EndStep);
                }
            }
        }
    }
    fn mana_actions(&self) -> Vec<Action> {
        let seat = &self.seats[self.actor.index()];
        let mut actions = Vec::new();
        let mut i = 0;
        while i < seat.board.len() {
            let p = &seat.board[i];
            if p.basic_mana_payment(self.mana[self.actor.index()])
                .is_some()
            {
                actions.push(Action::ActivateMana(p.id));
            }
            i += 1;
        }
        actions
    }
    fn cleanup(&mut self) {
        if self.seats[self.active.index()].hand.len() > 7 {
            return;
        }
        self.seats[0].clear_damage();
        self.seats[1].clear_damage();
        self.active = self.active.other();
        self.priority = interaction::PriorityWindow::new(self.active);
        self.actor = self.active;
        self.turn += 1;
        self.land_played = false;
        self.seats[self.active.index()].untap();
        self.phase = Phase::Main1;
        self.open_priority(PriorityPoint::Upkeep);
    }
    fn draw_for_turn(&mut self) {
        let seat = &mut self.seats[self.active.index()];
        if let Some(c) = pop_card(&mut seat.library) {
            seat.hand.push(c);
        } else {
            self.outcome = Some(Outcome {
                winner: Some(self.active.other()),
                reason: Loss::EmptyLibrary,
            });
        }
        self.phase = Phase::Main1;
    }
    /// Useful for simulation checks; does not expose hidden card identities.
    pub fn check_invariants(&self) -> Result<(), InvariantError> {
        let mut ids = vec![];
        let mut stacked = [0usize; 2];
        let mut i = 0;
        while i < self.stack.len() {
            if self.stack[i].ability.is_none() {
                stacked[self.stack[i].controller.index()] += 1;
            }
            i += 1;
        }
        self.seats[0].check_invariants(&mut ids, stacked[0])?;
        self.seats[1].check_invariants(&mut ids, stacked[1])?;
        if self.next_id as usize > OBJECT_CAPACITY || self.turn > 83 {
            return Err(InvariantError::Capacity);
        }
        // This is a runtime diagnostic ceiling, not a proof of resource safety.
        // Token/counter compositions require weighted creation and effect fuel;
        // the historical physical-card count alone cannot justify this bound.
        if self.seats[0].life > 20 + self.turn * 400 + 1280
            || self.seats[1].life > 20 + self.turn * 400 + 1280
        {
            return Err(InvariantError::LifeBound);
        }
        Ok(())
    }
}

/// A deliberately simple public-information policy, outside the rules transitions.
fn add_paid_casts(
    actions: &mut Vec<Action>,
    pool: interaction::ManaPool,
    cost: registry::ManaCost,
    hand: usize,
) {
    let choices = interaction::payments(pool, cost);
    let mut i = 0;
    while i < choices.len() {
        actions.push(Action::CastPaid {
            hand,
            payment: choices[i],
        });
        i += 1;
    }
}

fn add_hand_casts(
    hand_cards: &[Card],
    pool: interaction::ManaPool,
    sorcery: bool,
    targets: &[Target],
    actions: &mut Vec<Action>,
) {
    let mut hand = 0;
    while hand < hand_cards.len() {
        let c = hand_cards[hand];
        if !c.is_land() && (sorcery || c.facts().card_type == registry::CardType::Instant) {
            add_card_casts(actions, pool, c, hand, targets);
        }
        hand += 1;
    }
}
fn append_creature_targets(board: &[Permanent], targets: &mut Vec<Target>) {
    let mut i = 0;
    while i < board.len() {
        let p = board[i].clone();
        if !p.is_land() {
            targets.push(Target::Creature(p.id));
        }
        i += 1;
    }
}
fn add_card_casts(
    actions: &mut Vec<Action>,
    pool: interaction::ManaPool,
    card: Card,
    hand: usize,
    targets: &[Target],
) {
    match card.facts().ability {
        registry::Ability::Spell(program) => {
            if matches!(program.targets, spells::TargetChoices::None) {
                add_paid_casts(actions, pool, card.facts().cost, hand);
            } else {
                let payments = interaction::payments(pool, card.facts().cost);
                let mut p = 0;
                while p < payments.len() {
                    add_target_choices(
                        actions,
                        hand,
                        payments[p],
                        matches!(program.targets, spells::TargetChoices::TwoDistinct(_, _)),
                        targets,
                    );
                    p += 1;
                }
            }
        }
        registry::Ability::Damage { first: _, second } => {
            let payments = interaction::payments(pool, card.facts().cost);
            let mut p = 0;
            while p < payments.len() {
                add_target_choices(actions, hand, payments[p], second != 0, targets);
                p += 1;
            }
        }
        _ => add_paid_casts(actions, pool, card.facts().cost, hand),
    }
}
fn add_target_choices(
    actions: &mut Vec<Action>,
    hand: usize,
    payment: interaction::ManaPool,
    two: bool,
    targets: &[Target],
) {
    let mut a = 0;
    while a < targets.len() {
        let first = targets[a];
        if two {
            add_second_choices(actions, hand, payment, first, targets);
        } else {
            actions.push(Action::CastTargeted {
                hand,
                payment,
                targets: Targets::One(first),
            });
        }
        a += 1;
    }
}
fn add_second_choices(
    actions: &mut Vec<Action>,
    hand: usize,
    payment: interaction::ManaPool,
    first: Target,
    targets: &[Target],
) {
    let mut b = 0;
    while b < targets.len() {
        let second = targets[b];
        if first != second {
            actions.push(Action::CastTargeted {
                hand,
                payment,
                targets: Targets::Two(first, second),
            });
        }
        b += 1;
    }
}

fn mana_kind(card: Card) -> usize {
    match card.facts().color {
        Color::White => 0,
        Color::Red => 3,
        Color::Blue => 1,
        Color::Green => 4,
    }
}

pub fn bot(observation: &Observation) -> Option<Action> {
    let o = observation;
    let actions = &o.actions;
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::PlayLand(_))) {
        return Some(a.clone());
    }
    if let Some(a) = actions
        .iter()
        .find(|a| matches!(a, Action::CastPaid { .. }))
    {
        return Some(a.clone());
    }
    // Keep instants for a response or the opponent's end step. This makes
    // response choices deterministic without spending mana on every window.
    let instant_window = !o.stack.is_empty()
        || (o.priority_point == Some(PriorityPoint::EndStep) && o.actor != o.active);
    // Prefer opposing targets, then the stable order of the legal menu. Policy
    // choices are explicit and use only this player's observation.
    if let Some(a) = actions.iter().find(|a| match a {
        Action::CastTargeted { hand, targets, .. }
            if instant_window || o.hand[*hand].facts().card_type != registry::CardType::Instant =>
        {
            match targets {
                Targets::One(Target::Player(p)) => *p == o.actor.other(),
                Targets::Two(Target::Player(p), Target::Creature(id)) => {
                    *p == o.actor.other()
                        && o.boards[o.actor.other().index()]
                            .iter()
                            .any(|c| c.id == *id)
                }
                _ => false,
            }
        }
        _ => false,
    }) {
        return Some(a.clone());
    }
    let instant_in_hand = o
        .hand
        .iter()
        .any(|c| c.facts().card_type == registry::CardType::Instant);
    if (instant_in_hand && instant_window)
        || (o.priority_point.is_none()
            && o.stack.is_empty()
            && o.actor == o.active
            && o.hand
                .iter()
                .any(|c| !c.is_land() && c.facts().card_type != registry::CardType::Instant))
    {
        if let Some(a) = actions
            .iter()
            .find(|a| matches!(a, Action::ActivateMana(_)))
        {
            return Some(a.clone());
        }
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
                if !source.keywords().lethal_assignment(
                    p.lethal_toughness(),
                    p.damage,
                    c.assigned[n],
                ) {
                    return Some(a.clone());
                }
            }
        }
    }
    if let Some(a) = actions.iter().find(|a| matches!(a, Action::Pass)) {
        return Some(a.clone());
    }
    actions.first().cloned()
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod stack_tests;
