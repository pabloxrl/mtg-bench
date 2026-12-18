//! Interaction operations for the explicit-stack migration.
//!
//! Game uses these operations for main-phase priority and explicit mana.
//! Component proofs do not establish the pending whole-game refinement.
use crate::{registry::ManaCost, Phase, Player};

/// The result of passing in a two-player priority window. Resolution removes
/// exactly one stack object; the caller performs it before granting priority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PassResult {
    Waiting,
    Resolve,
    Advance,
}

/// Turn-based decisions (attackers, blockers, damage assignment, cleanup) are
/// outside this window. The active player and priority holder are independent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PriorityWindow {
    active: Player,
    holder: Player,
    passed: bool,
}

impl PriorityWindow {
    pub fn new(active: Player) -> Self {
        Self {
            active,
            holder: active,
            passed: false,
        }
    }

    pub fn holder(self) -> Player {
        self.holder
    }

    /// Casting, activating a mana ability, or taking a special action retains
    /// priority and breaks the sequence of consecutive passes (CR 117.3–4).
    /// A rejected action must not call this operation.
    pub fn acted(&mut self, player: Player) -> bool {
        if player != self.holder {
            return false;
        }
        self.passed = false;
        true
    }

    /// The caller checks state-based actions before exposing the next holder.
    /// After Resolve, no choices may be accepted until resolution completes.
    /// After Advance, the caller must enter the next step/phase, empty pools,
    /// perform turn-based actions and open a fresh window where appropriate.
    pub fn pass(&mut self, player: Player, stack_empty: bool) -> Option<PassResult> {
        if player != self.holder {
            return None;
        }
        if self.passed {
            self.holder = self.active;
            self.passed = false;
            if stack_empty {
                Some(PassResult::Advance)
            } else {
                Some(PassResult::Resolve)
            }
        } else {
            self.holder = self.holder.other();
            self.passed = true;
            Some(PassResult::Waiting)
        }
    }

    /// Noninstant spells and land special actions require an empty stack in
    /// the active player's main phase, with that player holding priority.
    pub fn sorcery_timing(self, player: Player, phase: Phase, stack_empty: bool) -> bool {
        player == self.holder
            && player == self.active
            && stack_empty
            && (phase == Phase::Main1 || phase == Phase::Main2)
    }
}

/// White, blue, black, red, green, colorless. Colorless can pay generic costs;
/// it is not a sixth color and cannot pay a colored symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManaPool {
    pub amounts: [u16; 6],
}

impl ManaPool {
    pub fn empty() -> Self {
        Self { amounts: [0; 6] }
    }

    /// An unrepresentable pool is an explicit resource failure, never a
    /// wrapped amount, partial activation, or successful game outcome.
    pub fn add(self, kind: usize, amount: u16) -> Option<Self> {
        if kind >= 6 {
            return None;
        }
        let current = self.amounts[kind];
        if amount > u16::MAX - current {
            return None;
        }
        let mut next = self;
        next.amounts[kind] = current + amount;
        Some(next)
    }

    /// Validate the complete announced payment before returning a new pool.
    /// Every supplied colored symbol must be paid by that color; the remainder
    /// pays precisely the generic cost. Overpayment and partial payment fail.
    /// `self` is immutable, so all failures are atomic, including late failures.
    pub fn pay(self, cost: ManaCost, payment: Self) -> Option<Self> {
        let mut remaining = self;
        let mut generic_paid = 0u32;
        let mut i = 0;
        while i < 6 {
            let required = if i < 5 { cost.symbols[i] } else { 0 };
            let paid = payment.amounts[i];
            if paid > self.amounts[i] || paid < required {
                return None;
            }
            remaining.amounts[i] = self.amounts[i] - paid;
            generic_paid += (paid - required) as u32;
            i += 1;
        }
        if generic_paid == cost.generic as u32 {
            Some(remaining)
        } else {
            None
        }
    }
}

#[cfg(test)]
#[path = "interaction_tests.rs"]
mod tests;

/// Enumerate complete payments without selecting mana sources for the player.
/// Colored requirements are reserved first; each remaining unit is assigned to
/// a pool kind. This produces each payment once, including colorless generic.
// The single-element vec! expansion introduces opaque MaybeUninit in Charon.
#[allow(clippy::vec_init_then_push)]
pub fn payments(pool: ManaPool, cost: ManaCost) -> Vec<ManaPool> {
    let mut reserved = ManaPool::empty();
    let mut i = 0;
    while i < 5 {
        if pool.amounts[i] < cost.symbols[i] {
            return Vec::new();
        }
        reserved.amounts[i] = cost.symbols[i];
        i += 1;
    }
    let mut frontier = Vec::new();
    frontier.push(PartialPayment {
        payment: reserved,
        remaining: cost.generic,
    });
    let mut kind = 0;
    while kind < 6 {
        frontier = expand_kind(pool, frontier, kind);
        kind += 1;
    }
    let mut result = Vec::new();
    let mut i = 0;
    while i < frontier.len() {
        if frontier[i].remaining == 0 {
            result.push(frontier[i].payment);
        }
        i += 1;
    }
    result
}

#[derive(Clone, Copy)]
struct PartialPayment {
    payment: ManaPool,
    remaining: u16,
}

fn expand_kind(pool: ManaPool, frontier: Vec<PartialPayment>, kind: usize) -> Vec<PartialPayment> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < frontier.len() {
        append_allocations(pool, frontier[i], kind, &mut result);
        i += 1;
    }
    result
}

fn append_allocations(
    pool: ManaPool,
    partial: PartialPayment,
    kind: usize,
    result: &mut Vec<PartialPayment>,
) {
    let available = pool.amounts[kind] - partial.payment.amounts[kind];
    let limit = if available < partial.remaining {
        available
    } else {
        partial.remaining
    };
    let mut amount = 0;
    loop {
        let mut next = partial;
        next.payment.amounts[kind] += amount;
        next.remaining -= amount;
        result.push(next);
        if amount == limit {
            break;
        }
        amount += 1;
    }
}
