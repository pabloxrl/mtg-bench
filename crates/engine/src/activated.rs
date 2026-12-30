//! Bounded activation definitions and atomic cost preparation.
//! Registry/deck approval and game target validation remain separate obligations.
use crate::{interaction::ManaPool, registry::ManaCost, spells::Program};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    pub tap: bool,
    pub mana: ManaCost,
}

impl Cost {
    /// Registry costs contain at most six total mana symbols/units. Widening
    /// first also makes malformed large components reject without overflow.
    pub const fn bounded(self) -> bool {
        self.mana.generic as u32
            + self.mana.symbols[0] as u32
            + self.mana.symbols[1] as u32
            + self.mana.symbols[2] as u32
            + self.mana.symbols[3] as u32
            + self.mana.symbols[4] as u32
            <= 6
    }

    // Return a Boolean through a function boundary; the pinned translator
    // otherwise infers a local comparison binding as an undecidable Prop.
    pub const fn has_mana_cost(self) -> bool {
        if self.mana.generic > 0 {
            return true;
        }
        if self.mana.symbols[0] > 0 {
            return true;
        }
        if self.mana.symbols[1] > 0 {
            return true;
        }
        if self.mana.symbols[2] > 0 {
            return true;
        }
        if self.mana.symbols[3] > 0 {
            return true;
        }
        if self.mana.symbols[4] > 0 {
            return true;
        }
        false
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timing {
    Priority,
    Sorcery,
}

/// Mana production has no targets and never creates a stack object. Sacrifice,
/// loyalty, variable costs and arbitrary callbacks are not representable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Mana { kind: u8, amount: u16 },
    Program(Program),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ability {
    pub cost: Cost,
    pub timing: Timing,
    pub effect: Effect,
}

/// Public source characteristics at announcement, including effective haste.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Source {
    pub creature: bool,
    pub tapped: bool,
    pub sick: bool,
    pub haste: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Paid {
    pub pool: ManaPool,
    pub tapped: bool,
}

impl Ability {
    pub const fn valid(self) -> bool {
        if !self.cost.bounded() {
            return false;
        }
        let has_mana_cost = self.cost.has_mana_cost();
        match self.effect {
            // The selected subset excludes mana loops with repeatable untapped
            // producers. Supporting those requires an explicit loop policy.
            Effect::Mana { kind, amount } => self.cost.tap && kind < 6 && amount > 0 && amount <= 4,
            Effect::Program(program) => (self.cost.tap || has_mana_cost) && program.valid(),
        }
    }

    /// Prepare all resource changes without mutating the source or pool. The
    /// caller validates control, priority, timing and targets before committing.
    /// A tapped or sick creature can pay a cost that does not contain {T}.
    // Explicit matches avoid opaque Option Try helpers in pinned Charon/Aeneas.
    #[allow(clippy::question_mark)]
    pub fn prepare(self, source: Source, pool: ManaPool, payment: ManaPool) -> Option<Paid> {
        if !self.valid()
            || (self.cost.tap
                && (source.tapped || (source.creature && source.sick && !source.haste)))
        {
            return None;
        }
        let remaining = match pool.pay(self.cost.mana, payment) {
            Some(remaining) => remaining,
            None => return None,
        };
        let next = match self.effect {
            Effect::Mana { kind, amount } => match remaining.add(kind as usize, amount) {
                Some(next) => next,
                None => return None,
            },
            Effect::Program(_) => remaining,
        };
        Some(Paid {
            pool: next,
            tapped: source.tapped || self.cost.tap,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ability() -> Ability {
        Ability {
            cost: Cost {
                tap: true,
                mana: ManaCost {
                    generic: 0,
                    symbols: [0; 5],
                },
            },
            timing: Timing::Priority,
            effect: Effect::Mana { kind: 4, amount: 1 },
        }
    }
    fn source() -> Source {
        Source {
            creature: true,
            tapped: false,
            sick: false,
            haste: false,
        }
    }

    #[test]
    fn validates_total_cost_bound_without_overflow() {
        let mut a = ability();
        a.cost.mana.generic = 3;
        a.cost.mana.symbols[4] = 3;
        assert!(a.valid());
        a.cost.mana.symbols[4] = 4;
        assert!(!a.valid());
        a.cost.mana.generic = u16::MAX;
        a.cost.mana.symbols = [u16::MAX; 5];
        assert!(!a.valid());
    }

    #[test]
    fn creature_tap_cost_checks_sickness_and_effective_haste() {
        let a = ability();
        let pool = ManaPool::empty();
        let sick = Source {
            sick: true,
            ..source()
        };
        assert_eq!(a.prepare(sick, pool, pool), None);
        assert!(a
            .prepare(
                Source {
                    haste: true,
                    ..sick
                },
                pool,
                pool
            )
            .is_some());
        assert!(a
            .prepare(
                Source {
                    creature: false,
                    ..sick
                },
                pool,
                pool
            )
            .is_some());
        assert_eq!(
            a.prepare(
                Source {
                    tapped: true,
                    ..source()
                },
                pool,
                pool
            ),
            None
        );
    }

    #[test]
    fn production_cannot_pay_its_own_cost_and_overflow_is_atomic() {
        let mut a = ability();
        a.cost.mana.symbols[4] = 1;
        let empty = ManaPool::empty();
        let green = empty.add(4, 1).unwrap();
        assert_eq!(a.prepare(source(), empty, green), None);
        assert_eq!(a.prepare(source(), green, green).unwrap().pool, green);
        let full = empty.add(4, u16::MAX).unwrap();
        a.cost.mana.symbols[4] = 0;
        assert_eq!(a.prepare(source(), full, empty), None);
        assert_eq!(full.amounts[4], u16::MAX);
    }

    #[test]
    fn non_tap_costs_ignore_sickness_and_effects_are_not_paid_early() {
        let mut a = ability();
        a.cost.tap = false;
        a.cost.mana.generic = 1;
        a.effect = Effect::Program(Program::draw(1));
        let empty = ManaPool::empty();
        let pool = empty.add(5, 1).unwrap();
        let paid = a
            .prepare(
                Source {
                    tapped: true,
                    sick: true,
                    ..source()
                },
                pool,
                pool,
            )
            .unwrap();
        assert_eq!(paid.pool, empty);
        assert!(paid.tapped);
        assert_eq!(a.prepare(source(), pool, empty), None);
    }
}

#[cfg(test)]
mod ingestion_tests {
    use super::*;
    use crate::registry::parse_activation;

    #[test]
    fn parses_reusable_costs_and_distinguishes_mana_from_targeted_effects() {
        let mana = parse_activation("tap|-|priority|mana:G").unwrap();
        assert_eq!(mana.effect, Effect::Mana { kind: 4, amount: 1 });
        let damage = parse_activation("tap|{1}{R}|priority|damage:1").unwrap();
        assert_eq!(damage.cost.mana.generic, 1);
        assert_eq!(damage.cost.mana.symbols[3], 1);
        assert!(matches!(damage.effect, Effect::Program(_)));
        assert_ne!(
            damage,
            parse_activation("tap|{1}{R}|priority|damage:2").unwrap()
        );
    }

    #[test]
    fn rejects_unsupported_forms_instead_of_defaulting() {
        for text in [
            "none|-|priority|mana:G",
            "none|-|priority|draw:1",
            "tap|-|priority|draw:0",
            "sacrifice|-|priority|mana:G",
            "tap|{X}|priority|damage:1",
            "tap|-|anytime|mana:G",
            "tap|-|priority|damage:0",
            "tap|-|priority|damage:5",
            "tap|-|priority|mana:Z",
            "tap|-|priority|mana:G|extra",
            "tap|-|priority|callback:draw",
            "tap|-|priority",
            "none||priority|damage:1",
        ] {
            assert!(parse_activation(text).is_err(), "accepted {text}");
        }
    }
}

impl crate::cards::Card {
    /// Existing basic-land definitions compile to the same typed activation
    /// shape. Other definition forms remain outside this accessor's boundary.
    pub fn activation(self) -> Option<Ability> {
        let kind = match self.facts().ability {
            crate::registry::Ability::Activated(ability) => return Some(ability),
            crate::registry::Ability::BasicMana(color) => match color {
                crate::Color::White => 0,
                crate::Color::Blue => 1,
                crate::Color::Red => 3,
                crate::Color::Green => 4,
            },
            _ => return None,
        };
        Some(Ability {
            cost: Cost {
                tap: true,
                mana: ManaCost {
                    generic: 0,
                    symbols: [0; 5],
                },
            },
            timing: Timing::Priority,
            effect: Effect::Mana { kind, amount: 1 },
        })
    }
}

#[cfg(test)]
mod definition_tests {
    use super::*;
    use crate::Card;

    #[test]
    fn basic_land_definitions_share_the_typed_mana_activation() {
        for (name, kind) in [("Plains", 0), ("Island", 1), ("Mountain", 3), ("Forest", 4)] {
            let ability = Card::named(name).unwrap().activation().unwrap();
            assert!(ability.valid());
            assert!(ability.cost.tap);
            assert_eq!(ability.effect, Effect::Mana { kind, amount: 1 });
        }
        assert_eq!(Card::named("Grizzly Bears").unwrap().activation(), None);
    }
}

impl Ability {
    pub const fn same(self, other: Self) -> bool {
        if self.cost.tap != other.cost.tap
            || self.cost.mana.generic != other.cost.mana.generic
            || self.timing as u8 != other.timing as u8
        {
            return false;
        }
        let mut i = 0;
        while i < 5 {
            if self.cost.mana.symbols[i] != other.cost.mana.symbols[i] {
                return false;
            }
            i += 1;
        }
        match (self.effect, other.effect) {
            (Effect::Mana { kind: a, amount: x }, Effect::Mana { kind: b, amount: y }) => {
                a == b && x == y
            }
            (Effect::Program(a), Effect::Program(b)) => a.same(b),
            _ => false,
        }
    }
}

impl crate::Game {
    pub(crate) fn add_activation_actions(&self, actions: &mut Vec<crate::Action>) {
        let sorcery = self.priority_point.is_none()
            && self
                .priority
                .sorcery_timing(self.actor, self.phase, self.stack.is_empty());
        let board = &self.seats[self.actor.index()].board;
        let pool = self.mana[self.actor.index()];
        let targets = self.damage_targets();
        let mut i = 0;
        while i < board.len() {
            let source = &board[i];
            if let crate::registry::Ability::Activated(ability) = source.intrinsic_ability() {
                if ability.timing == Timing::Priority || sorcery {
                    let payments = crate::interaction::payments(pool, ability.cost.mana);
                    let mut j = 0;
                    while j < payments.len() {
                        if ability
                            .prepare(source.activation_source(), pool, payments[j])
                            .is_some()
                        {
                            let choices = match ability.effect {
                                Effect::Mana { .. } => crate::spells::TargetChoices::None,
                                Effect::Program(program) => program.targets,
                            };
                            let selections = target_selections(choices, &targets);
                            let mut k = 0;
                            while k < selections.len() {
                                let selected = selections[k];
                                let legal = match ability.effect {
                                    Effect::Mana { .. } => true,
                                    Effect::Program(program) => {
                                        self.program_targets_legal(program, selected)
                                    }
                                };
                                if legal {
                                    actions.push(crate::Action::Activate {
                                        source: source.id,
                                        payment: payments[j],
                                        targets: selected,
                                    });
                                }
                                k += 1;
                            }
                        }
                        j += 1;
                    }
                }
            }
            i += 1;
        }
    }
}

pub(crate) fn target_selections(
    choices: crate::spells::TargetChoices,
    targets: &[crate::Target],
) -> Vec<crate::Targets> {
    let mut result = Vec::new();
    match choices {
        crate::spells::TargetChoices::None => result.push(crate::Targets::None),
        crate::spells::TargetChoices::One(_) => {
            let mut i = 0;
            while i < targets.len() {
                result.push(crate::Targets::One(targets[i]));
                i += 1;
            }
        }
        crate::spells::TargetChoices::TwoDistinct(_, _) => {
            let mut i = 0;
            while i < targets.len() {
                let mut j = 0;
                while j < targets.len() {
                    if targets[i] != targets[j] {
                        result.push(crate::Targets::Two(targets[i], targets[j]));
                    }
                    j += 1;
                }
                i += 1;
            }
        }
    }
    result
}

impl crate::Permanent {
    /// Compatibility action for basic lands, using the same typed costs as
    /// general activations. Menus and execution share this complete transaction.
    #[allow(clippy::question_mark)] // Keep Option Try opaque helpers out of extraction.
    pub(crate) fn basic_mana_payment(&self, pool: ManaPool) -> Option<Paid> {
        if !matches!(
            self.intrinsic_ability(),
            crate::registry::Ability::BasicMana(_)
        ) {
            return None;
        }
        let ability = match self.card.activation() {
            Some(ability) => ability,
            None => return None,
        };
        ability.prepare(self.activation_source(), pool, ManaPool::empty())
    }
}
