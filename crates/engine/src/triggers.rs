//! Captured trigger placement, separate from priority and resolution.
//!
//! A batch is collected before any player receives priority. Each controller
//! chooses the order of their own entries; active-player entries are placed
//! first, so nonactive-player entries resolve first. Targets are deliberately
//! absent from captured entries: they are chosen at placement, not capture.
use crate::{spells::Program, Card, Player};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    EntersBattlefield,
    Dies,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ability {
    pub event: EventKind,
    pub program: Program,
}

/// The identity and characteristics needed by this bounded trigger subset.
/// Death events must capture these before removing the battlefield object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Source {
    pub object: u8,
    pub card: Card,
    pub controller: Player,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Captured {
    pub source: Source,
    pub event: EventKind,
    pub program: Program,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Batch {
    active: Player,
    pending: Vec<Captured>,
}

impl Batch {
    pub fn new(active: Player, pending: Vec<Captured>) -> Self {
        Self { active, pending }
    }

    /// None means placement is complete and the normal priority cycle resumes.
    pub fn actor(&self) -> Option<Player> {
        let mut i = 0;
        while i < self.pending.len() {
            if self.pending[i].source.controller == self.active {
                return Some(self.active);
            }
            i += 1;
        }
        if self.pending.is_empty() {
            None
        } else {
            Some(self.active.other())
        }
    }

    pub(crate) fn capture(&mut self, active: Player, captured: Captured) {
        self.active = active;
        self.pending.push(captured);
    }

    pub fn pending(&self) -> &[Captured] {
        &self.pending
    }

    /// Remove exactly one controller-selected entry after target validation.
    /// A rejected selection leaves the entire batch unchanged. Identical
    /// triggers retain separate entries and are never deduplicated.
    pub fn take(&mut self, player: Player, index: usize) -> Option<Captured> {
        let owns_placement = matches!(self.actor(), Some(actor) if actor == player);
        if !owns_placement {
            return None;
        }
        if index >= self.pending.len() || self.pending[index].source.controller != player {
            return None;
        }
        let selected = self.pending[index];
        let mut i = index;
        while i + 1 < self.pending.len() {
            self.pending[i] = self.pending[i + 1];
            i += 1;
        }
        self.pending.resize(self.pending.len() - 1, selected);
        Some(selected)
    }
}

impl crate::Game {
    pub(crate) fn capture_trigger(
        &mut self,
        controller: Player,
        object: u8,
        card: Card,
        event: EventKind,
    ) {
        if let crate::registry::Ability::Triggered(ability) = card.facts().ability {
            if ability.event == event {
                self.triggers.capture(
                    self.active,
                    Captured {
                        source: Source {
                            object,
                            card,
                            controller,
                        },
                        event,
                        program: ability.program,
                    },
                );
            }
        }
    }

    /// Capture every death against the pre-removal boards. Removal of one
    /// controller's objects cannot erase the other controller's source data.
    pub(crate) fn remove_lethal_with_triggers(
        &mut self,
        deathtouch: &[bool; crate::OBJECT_CAPACITY],
    ) {
        let mut seat = 0;
        while seat < 2 {
            let controller = if seat == 0 { Player::One } else { Player::Two };
            let mut i = 0;
            while i < self.seats[seat].board.len() {
                let permanent = self.seats[seat].board[i].clone();
                if !permanent.is_land()
                    && (mtg_kernel::lethal(permanent.lethal_toughness(), permanent.damage)
                        || deathtouch[permanent.id as usize])
                    && permanent.token.is_none()
                {
                    self.capture_trigger(controller, permanent.id, permanent.card, EventKind::Dies);
                }
                i += 1;
            }
            seat += 1;
        }
        self.seats[0].remove_lethal(deathtouch);
        self.seats[1].remove_lethal(deathtouch);
    }
}

impl crate::Game {
    /// Target choices use the current battlefield at placement. A mandatory
    /// trigger with no complete legal selection is removed, never resolved
    /// with a fabricated target. Players still choose their trigger order.
    pub(crate) fn trigger_actions(&self) -> Vec<crate::Action> {
        let mut actions = Vec::new();
        if let Some(player) = self.triggers.actor() {
            let candidates = self.damage_targets();
            let mut index = 0;
            while index < self.triggers.pending().len() {
                let captured = self.triggers.pending()[index];
                if captured.source.controller == player {
                    let selections =
                        crate::activated::target_selections(captured.program.targets, &candidates);
                    let mut found = false;
                    let mut j = 0;
                    while j < selections.len() {
                        let targets = selections[j];
                        if self.program_targets_legal(captured.program, targets) {
                            actions.push(crate::Action::PlaceTrigger { index, targets });
                            found = true;
                        }
                        j += 1;
                    }
                    if !found {
                        actions.push(crate::Action::RemoveUnplaceableTrigger(index));
                    }
                }
                index += 1;
            }
        }
        actions.push(crate::Action::Concede);
        actions
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{spells, Deck};

    fn captured(controller: Player, object: u8) -> Captured {
        Captured {
            source: Source {
                object,
                card: Deck::Green.cards()[0],
                controller,
            },
            event: EventKind::Dies,
            program: Program {
                targets: spells::TargetChoices::None,
                condition: spells::Condition::Always,
                first: spells::Instruction::Draw {
                    player: spells::PlayerBinding::Controller,
                    amount: spells::Quantity::Fixed(1),
                },
                second: None,
            },
        }
    }

    #[test]
    fn simultaneous_triggers_allow_controller_order_with_apnap_placement() {
        for active in [Player::One, Player::Two] {
            let other = active.other();
            let mut batch = Batch::new(
                active,
                vec![captured(other, 1), captured(active, 2), captured(active, 3)],
            );
            let before = batch.clone();
            assert_eq!(batch.take(other, 0), None);
            assert_eq!(batch.take(active, 0), None);
            assert_eq!(batch.take(active, usize::MAX), None);
            assert_eq!(batch, before);
            assert_eq!(batch.take(active, 2).unwrap().source.object, 3);
            assert_eq!(batch.take(active, 1).unwrap().source.object, 2);
            assert_eq!(batch.actor(), Some(other));
            assert_eq!(batch.take(other, 0).unwrap().source.object, 1);
            assert_eq!(batch.actor(), None);
        }
    }

    #[test]
    fn repeated_captured_events_are_not_coalesced() {
        let event = captured(Player::One, 7);
        let mut batch = Batch::new(Player::One, vec![event, event]);
        assert_eq!(batch.take(Player::One, 0), Some(event));
        assert_eq!(batch.pending(), &[event]);
        assert_eq!(batch.take(Player::One, 0), Some(event));
        assert_eq!(batch.take(Player::One, 0), None);
    }
}
