//! Bounded spell instructions. The executable registry selects supported programs;
//! constructing a value here does not grant a card or deck playable support.
use crate::{keywords::Keywords, Color, Player, Target, Targets};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quantity {
    Fixed(u16),
}
impl Quantity {
    pub const fn value(self) -> u16 {
        match self {
            Self::Fixed(n) => n,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceBinding {
    ThisSpell,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlayerBinding {
    Controller,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetSlot {
    First,
    Second,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Duration {
    UntilCleanup,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreatureFilter {
    Any,
    Flying,
    Tapped,
    NonColor(Color),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetFilter {
    AnyTarget,
    Creature(CreatureFilter),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetChoices {
    None,
    One(TargetFilter),
    TwoDistinct(TargetFilter, TargetFilter),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Condition {
    Always,
}

/// The selected continuous-effect subset consists of ability grants (layer 6)
/// and additive power/toughness modifiers (layer 7c). No setting, switching,
/// ability removal, dependency, replacement or copy effect is representable.
/// Grants combine by union and additions by sum, so timestamp order cannot
/// alter a result within this subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Modification {
    pub power: i16,
    pub toughness: i16,
    pub grant: Keywords,
    pub duration: Duration,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Damage {
        source: SourceBinding,
        target: TargetSlot,
        amount: Quantity,
    },
    Draw {
        player: PlayerBinding,
        amount: Quantity,
    },
    CreateTokens {
        player: PlayerBinding,
        definition: crate::tokens::Definition,
        amount: Quantity,
    },
    Destroy {
        target: TargetSlot,
    },
    /// Persistent +1/+1 counters; admitted compositions must bound the total.
    AddCounters {
        target: TargetSlot,
        amount: Quantity,
    },
    Modify {
        target: TargetSlot,
        change: Modification,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Program {
    pub targets: TargetChoices,
    pub condition: Condition,
    pub first: Instruction,
    pub second: Option<Instruction>,
}
impl Program {
    /// Reject mismatched slots and effect/filter combinations before gameplay.
    /// Bounds reserve at most 4 damage/draw/stat units per instruction; supported
    /// compositions must additionally establish their total resource budget.
    pub const fn valid(self) -> bool {
        if !self.valid_instruction(self.first) {
            return false;
        }
        if let Some(second) = self.second {
            if !self.valid_instruction(second) {
                return false;
            }
        }
        // Every announced target must be used. This avoids inventing additional
        // targets that could incorrectly keep an otherwise illegal spell alive.
        match self.targets {
            TargetChoices::None => true,
            TargetChoices::One(_) => self.uses(TargetSlot::First),
            TargetChoices::TwoDistinct(_, _) => {
                self.uses(TargetSlot::First) && self.uses(TargetSlot::Second)
            }
        }
    }
    const fn uses(self, slot: TargetSlot) -> bool {
        if self.first.uses(slot) {
            return true;
        }
        match self.second {
            Some(i) => i.uses(slot),
            None => false,
        }
    }
    const fn valid_instruction(self, instruction: Instruction) -> bool {
        match instruction {
            Instruction::CreateTokens { amount, .. } => amount.value() > 0 && amount.value() <= 2,
            Instruction::Draw { amount, .. } => amount.value() > 0 && amount.value() <= 4,
            Instruction::Damage { target, amount, .. } => {
                self.filter(target).is_some() && amount.value() > 0 && amount.value() <= 4
            }
            Instruction::AddCounters { target, amount } => {
                matches!(self.filter(target), Some(TargetFilter::Creature(_)))
                    && amount.value() > 0
                    && amount.value() <= 4
            }
            Instruction::Destroy { target } => {
                matches!(self.filter(target), Some(TargetFilter::Creature(_)))
            }
            Instruction::Modify { target, change } => {
                matches!(self.filter(target), Some(TargetFilter::Creature(_)))
                    && change.power >= -4
                    && change.power <= 4
                    && change.toughness >= -4
                    && change.toughness <= 4
            }
        }
    }
    pub const fn filter(self, slot: TargetSlot) -> Option<TargetFilter> {
        match (self.targets, slot) {
            (TargetChoices::One(f), TargetSlot::First)
            | (TargetChoices::TwoDistinct(f, _), TargetSlot::First)
            | (TargetChoices::TwoDistinct(_, f), TargetSlot::Second) => Some(f),
            _ => None,
        }
    }
}
impl Instruction {
    const fn uses(self, slot: TargetSlot) -> bool {
        let target = match self {
            Self::Damage { target, .. }
            | Self::AddCounters { target, .. }
            | Self::Destroy { target }
            | Self::Modify { target, .. } => target,
            Self::Draw { .. } | Self::CreateTokens { .. } => return false,
        };
        matches!(
            (target, slot),
            (TargetSlot::First, TargetSlot::First) | (TargetSlot::Second, TargetSlot::Second)
        )
    }
}
impl TargetSlot {
    pub fn select(self, targets: Targets) -> Option<Target> {
        match (self, targets) {
            (Self::First, Targets::One(a)) | (Self::First, Targets::Two(a, _)) => Some(a),
            (Self::Second, Targets::Two(_, b)) => Some(b),
            _ => None,
        }
    }
}
impl PlayerBinding {
    pub fn resolve(self, controller: Player) -> Player {
        match self {
            Self::Controller => controller,
        }
    }
}

/// Public characteristics are supplied by the game at announcement/resolution,
/// not cached from announcement. A missing object never passes a filter.
impl TargetFilter {
    pub fn accepts_creature(self, color: Color, tapped: bool, keywords: Keywords) -> bool {
        match self {
            Self::AnyTarget | Self::Creature(CreatureFilter::Any) => true,
            Self::Creature(CreatureFilter::Flying) => keywords.flying,
            Self::Creature(CreatureFilter::Tapped) => tapped,
            Self::Creature(CreatureFilter::NonColor(excluded)) => color != excluded,
        }
    }
    pub fn accepts_player(self) -> bool {
        matches!(self, Self::AnyTarget)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn damage(target: TargetSlot, n: u16) -> Instruction {
        Instruction::Damage {
            source: SourceBinding::ThisSpell,
            target,
            amount: Quantity::Fixed(n),
        }
    }
    #[test]
    fn validates_slots_quantities_and_creature_only_operations() {
        let mut p = Program {
            targets: TargetChoices::One(TargetFilter::AnyTarget),
            condition: Condition::Always,
            first: damage(TargetSlot::First, 2),
            second: None,
        };
        assert!(p.valid());
        p.first = damage(TargetSlot::Second, 2);
        assert!(!p.valid());
        p.first = damage(TargetSlot::First, 0);
        assert!(!p.valid());
        p.first = damage(TargetSlot::First, 5);
        assert!(!p.valid());
        p.first = Instruction::Destroy {
            target: TargetSlot::First,
        };
        assert!(!p.valid());
        p.targets = TargetChoices::One(TargetFilter::Creature(CreatureFilter::Any));
        assert!(p.valid());
        p.targets = TargetChoices::TwoDistinct(
            TargetFilter::Creature(CreatureFilter::Any),
            TargetFilter::AnyTarget,
        );
        assert!(!p.valid());
        p.second = Some(damage(TargetSlot::Second, 1));
        assert!(p.valid());
        p.first = Instruction::Draw {
            player: PlayerBinding::Controller,
            amount: Quantity::Fixed(2),
        };
        assert!(!p.valid());
        p.targets = TargetChoices::None;
        p.second = None;
        assert!(p.valid());
    }
    #[test]
    fn filters_and_bindings_do_not_confuse_player_and_creature_targets() {
        let flying = TargetFilter::Creature(CreatureFilter::Flying);
        assert!(!flying.accepts_player());
        assert!(!flying.accepts_creature(Color::Green, false, Keywords::NONE));
        assert!(flying.accepts_creature(
            Color::Green,
            false,
            Keywords {
                flying: true,
                ..Keywords::NONE
            }
        ));
        assert!(
            !TargetFilter::Creature(CreatureFilter::NonColor(Color::Green)).accepts_creature(
                Color::Green,
                true,
                Keywords::NONE
            )
        );
        assert_eq!(
            TargetSlot::Second.select(Targets::One(Target::Player(Player::One))),
            None
        );
        assert_eq!(PlayerBinding::Controller.resolve(Player::Two), Player::Two);
    }
}

/// Accumulated effects for one battlefield object, discarded on zone change.
/// The supported additions and grants commute, so retaining each timestamp is
/// unnecessary. A future noncommuting operation must extend this representation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Temporary {
    pub power: i16,
    pub toughness: i16,
    pub grants: Keywords,
}
impl Temporary {
    pub const NONE: Self = Self {
        power: 0,
        toughness: 0,
        grants: Keywords::NONE,
    };
    pub fn apply(self, change: Modification) -> Self {
        Self {
            power: self.power + change.power,
            toughness: self.toughness + change.toughness,
            grants: union(self.grants, change.grant),
        }
    }
}
/// Ability-adding effects are evaluated before additive power/toughness effects.
pub fn union(a: Keywords, b: Keywords) -> Keywords {
    Keywords {
        flying: a.flying || b.flying,
        reach: a.reach || b.reach,
        vigilance: a.vigilance || b.vigilance,
        haste: a.haste || b.haste,
        first_strike: a.first_strike || b.first_strike,
        double_strike: a.double_strike || b.double_strike,
        trample: a.trample || b.trample,
        deathtouch: a.deathtouch || b.deathtouch,
        lifelink: a.lifelink || b.lifelink,
    }
}

impl Program {
    pub const fn same(self, other: Self) -> bool {
        choices_code(self.targets) == choices_code(other.targets)
            && instruction_same(self.first, other.first)
            && match (self.second, other.second) {
                (None, None) => true,
                (Some(a), Some(b)) => instruction_same(a, b),
                _ => false,
            }
    }
}
const fn filter_code(filter: TargetFilter) -> u16 {
    match filter {
        TargetFilter::AnyTarget => 1,
        TargetFilter::Creature(CreatureFilter::Any) => 2,
        TargetFilter::Creature(CreatureFilter::Flying) => 3,
        TargetFilter::Creature(CreatureFilter::Tapped) => 4,
        TargetFilter::Creature(CreatureFilter::NonColor(c)) => 5 + c as u16,
    }
}
const fn choices_code(choices: TargetChoices) -> u16 {
    match choices {
        TargetChoices::None => 0,
        TargetChoices::One(a) => filter_code(a),
        TargetChoices::TwoDistinct(a, b) => 256 + filter_code(a) * 16 + filter_code(b),
    }
}
const fn keyword_bits(k: Keywords) -> u16 {
    k.flying as u16
        | (k.reach as u16) << 1
        | (k.vigilance as u16) << 2
        | (k.haste as u16) << 3
        | (k.first_strike as u16) << 4
        | (k.double_strike as u16) << 5
        | (k.trample as u16) << 6
        | (k.deathtouch as u16) << 7
        | (k.lifelink as u16) << 8
}
const fn instruction_same(a: Instruction, b: Instruction) -> bool {
    match (a, b) {
        (
            Instruction::CreateTokens {
                definition: a,
                amount: x,
                ..
            },
            Instruction::CreateTokens {
                definition: b,
                amount: y,
                ..
            },
        ) => a as u8 == b as u8 && x.value() == y.value(),
        (
            Instruction::Damage {
                target: a,
                amount: x,
                ..
            },
            Instruction::Damage {
                target: b,
                amount: y,
                ..
            },
        ) => a as u8 == b as u8 && x.value() == y.value(),
        (Instruction::Draw { amount: x, .. }, Instruction::Draw { amount: y, .. }) => {
            x.value() == y.value()
        }
        (
            Instruction::AddCounters {
                target: a,
                amount: x,
            },
            Instruction::AddCounters {
                target: b,
                amount: y,
            },
        ) => a as u8 == b as u8 && x.value() == y.value(),
        (Instruction::Destroy { target: a }, Instruction::Destroy { target: b }) => {
            a as u8 == b as u8
        }
        (
            Instruction::Modify {
                target: a,
                change: x,
            },
            Instruction::Modify {
                target: b,
                change: y,
            },
        ) => {
            a as u8 == b as u8
                && x.power == y.power
                && x.toughness == y.toughness
                && keyword_bits(x.grant) == keyword_bits(y.grant)
        }
        _ => false,
    }
}

impl crate::Game {
    fn filtered_target(&self, filter: TargetFilter, target: Target) -> bool {
        match target {
            Target::Player(_) => filter.accepts_player(),
            Target::Creature(id) => {
                let permanent = match self.permanent(Player::One, id) {
                    Some(p) => Some(p),
                    None => self.permanent(Player::Two, id),
                };
                match permanent {
                    Some(p) => {
                        !p.is_land() && filter.accepts_creature(p.color(), p.tapped, p.keywords())
                    }
                    None => false,
                }
            }
        }
    }
    pub(crate) fn program_targets_legal(&self, program: Program, targets: Targets) -> bool {
        match (program.targets, targets) {
            (TargetChoices::None, Targets::None) => true,
            (TargetChoices::One(f), Targets::One(t)) => self.filtered_target(f, t),
            (TargetChoices::TwoDistinct(a, b), Targets::Two(x, y)) => {
                x != y && self.filtered_target(a, x) && self.filtered_target(b, y)
            }
            _ => false,
        }
    }
    fn slot_legal(&self, program: Program, targets: Targets, slot: TargetSlot) -> bool {
        match (program.filter(slot), slot.select(targets)) {
            (Some(filter), Some(target)) => self.filtered_target(filter, target),
            _ => false,
        }
    }
    /// Target validity is frozen at the start of resolution. State-based actions
    /// run after all instructions, including all individual draw attempts.
    pub(crate) fn resolve_program(&mut self, spell: &crate::StackSpell, program: Program) {
        let first = self.slot_legal(program, spell.targets, TargetSlot::First);
        let second = self.slot_legal(program, spell.targets, TargetSlot::Second);
        let mut failed_draw = false;
        if matches!(program.targets, TargetChoices::None) || first || second {
            failed_draw = self.execute_instruction(spell, program.first, first, second);
            if let Some(instruction) = program.second {
                failed_draw =
                    self.execute_instruction(spell, instruction, first, second) || failed_draw;
            }
        }
        if spell.ability.is_none() {
            self.seats[spell.controller.index()]
                .graveyard
                .push(spell.card);
        }
        self.remove_lethal_with_triggers(&[false; crate::OBJECT_CAPACITY]);
        self.surviving_combat();
        let one = self.seats[0].life == 0 || (failed_draw && spell.controller == Player::One);
        let two = self.seats[1].life == 0 || (failed_draw && spell.controller == Player::Two);
        if one || two {
            self.outcome = Some(crate::Outcome {
                winner: if one && two {
                    None
                } else if one {
                    Some(Player::Two)
                } else {
                    Some(Player::One)
                },
                reason: if failed_draw {
                    crate::Loss::EmptyLibrary
                } else {
                    crate::Loss::Life
                },
            });
        }
    }
    pub(crate) fn execute_instruction(
        &mut self,
        spell: &crate::StackSpell,
        instruction: Instruction,
        first: bool,
        second: bool,
    ) -> bool {
        if let Instruction::CreateTokens {
            player,
            definition,
            amount,
        } = instruction
        {
            let controller = player.resolve(spell.controller);
            let mut n = 0;
            while n < amount.value() {
                self.seats[controller.index()].board.push(crate::Permanent {
                    id: self.next_id,
                    card: spell.card,
                    token: Some(definition),
                    tapped: false,
                    sick: true,
                    damage: 0,
                    plus_one_counters: 0,
                    temporary: Temporary::NONE,
                });
                self.next_id += 1;
                n += 1;
            }
            return false;
        }
        if let Instruction::Draw { player, amount } = instruction {
            let seat = &mut self.seats[player.resolve(spell.controller).index()];
            let mut failed = false;
            let mut n = 0;
            while n < amount.value() {
                match crate::pop_card(&mut seat.library) {
                    Some(card) => seat.hand.push(card),
                    None => failed = true,
                }
                n += 1;
            }
            return failed;
        }
        let slot = match instruction {
            Instruction::Damage { target, .. }
            | Instruction::AddCounters { target, .. }
            | Instruction::Destroy { target }
            | Instruction::Modify { target, .. } => target,
            Instruction::Draw { .. } | Instruction::CreateTokens { .. } => return false,
        };
        let valid = match slot {
            TargetSlot::First => first,
            TargetSlot::Second => second,
        };
        if !valid {
            return false;
        }
        let Some(target) = slot.select(spell.targets) else {
            return false;
        };
        match instruction {
            Instruction::Damage { amount, .. } => self.damage_target(target, amount.value()),
            Instruction::Destroy { .. } => {
                if let Target::Creature(id) = target {
                    self.destroy_target(id);
                }
            }
            Instruction::AddCounters { amount, .. } => {
                if let Target::Creature(id) = target {
                    let mut seat = 0;
                    while seat < 2 {
                        let mut n = 0;
                        while n < self.seats[seat].board.len() {
                            if self.seats[seat].board[n].id == id {
                                self.seats[seat].board[n].plus_one_counters += amount.value();
                            }
                            n += 1;
                        }
                        seat += 1;
                    }
                }
            }
            Instruction::Modify { change, .. } => {
                if let Target::Creature(id) = target {
                    let mut seat = 0;
                    while seat < 2 {
                        let mut n = 0;
                        while n < self.seats[seat].board.len() {
                            if self.seats[seat].board[n].id == id {
                                self.seats[seat].board[n].temporary =
                                    self.seats[seat].board[n].temporary.apply(change);
                            }
                            n += 1;
                        }
                        seat += 1;
                    }
                }
            }
            Instruction::Draw { .. } | Instruction::CreateTokens { .. } => {}
        }
        false
    }
    fn destroy_target(&mut self, id: u8) {
        let mut seat = 0;
        while seat < 2 {
            let controller = if seat == 0 { Player::One } else { Player::Two };
            let mut survivors = Vec::new();
            let mut n = 0;
            while n < self.seats[seat].board.len() {
                let permanent = self.seats[seat].board[n].clone();
                if permanent.id == id {
                    if permanent.token.is_none() {
                        self.capture_trigger(
                            controller,
                            permanent.id,
                            permanent.card,
                            crate::triggers::EventKind::Dies,
                        );
                        self.seats[seat].graveyard.push(permanent.card);
                    }
                } else {
                    survivors.push(permanent);
                }
                n += 1;
            }
            self.seats[seat].board = survivors;
            seat += 1;
        }
    }
}

impl Program {
    pub const fn tokens(definition: crate::tokens::Definition, amount: u16) -> Self {
        Self {
            targets: TargetChoices::None,
            condition: Condition::Always,
            first: Instruction::CreateTokens {
                player: PlayerBinding::Controller,
                definition,
                amount: Quantity::Fixed(amount),
            },
            second: None,
        }
    }
    pub const fn draw(amount: u16) -> Self {
        Self {
            targets: TargetChoices::None,
            condition: Condition::Always,
            first: Instruction::Draw {
                player: PlayerBinding::Controller,
                amount: Quantity::Fixed(amount),
            },
            second: None,
        }
    }
    pub const fn counters(amount: u16) -> Self {
        Self {
            targets: TargetChoices::One(TargetFilter::Creature(CreatureFilter::Any)),
            condition: Condition::Always,
            first: Instruction::AddCounters {
                target: TargetSlot::First,
                amount: Quantity::Fixed(amount),
            },
            second: None,
        }
    }
    pub const fn destroy(filter: CreatureFilter) -> Self {
        Self {
            targets: TargetChoices::One(TargetFilter::Creature(filter)),
            condition: Condition::Always,
            first: Instruction::Destroy {
                target: TargetSlot::First,
            },
            second: None,
        }
    }
    pub const fn modify(power: i16, toughness: i16, grant: Keywords) -> Self {
        Self {
            targets: TargetChoices::One(TargetFilter::Creature(CreatureFilter::Any)),
            condition: Condition::Always,
            first: Instruction::Modify {
                target: TargetSlot::First,
                change: Modification {
                    power,
                    toughness,
                    grant,
                    duration: Duration::UntilCleanup,
                },
            },
            second: None,
        }
    }
}
