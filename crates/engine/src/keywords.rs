//! Intrinsic, unconditional creature keywords. These predicates do not grant
//! priority, pay costs, change control history, or manufacture activated abilities.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Keywords {
    pub flying: bool,
    pub reach: bool,
    pub vigilance: bool,
    pub haste: bool,
    pub first_strike: bool,
    pub double_strike: bool,
    pub trample: bool,
    pub deathtouch: bool,
    pub lifelink: bool,
}
impl Keywords {
    pub const NONE: Self = Self {
        flying: false,
        reach: false,
        vigilance: false,
        haste: false,
        first_strike: false,
        double_strike: false,
        trample: false,
        deathtouch: false,
        lifelink: false,
    };

    /// The continuous-control restriction for attacking and creature tap/untap
    /// symbol costs. Haste does not clear the stored control-history flag.
    pub fn control_eligible(self, sick: bool) -> bool {
        !sick || self.haste
    }

    /// Eligibility for the tap symbol in a cost, before timing and payment.
    /// Noncreatures ignore sickness; creatures with haste still must be untapped.
    pub fn tap_symbol_eligible(self, creature: bool, sick: bool, tapped: bool) -> bool {
        !tapped && (!creature || self.control_eligible(sick))
    }

    /// All other attack conditions (phase, actor, creature, untapped, and not
    /// already declared) are checked by the caller.
    pub fn can_block_flying(self, attacker: Self) -> bool {
        !attacker.flying || self.flying || self.reach
    }

    pub fn taps_to_attack(self) -> bool {
        !self.vigilance
    }
}

impl Keywords {
    /// Whether this participant creates and participates in the first damage step.
    pub fn early_damage(self) -> bool {
        self.first_strike || self.double_strike
    }

    /// CR 510.4 uses the eligibility at the start of the first step, rather than
    /// whether a creature actually dealt damage (a zero-power creature still
    /// counts). Survival and continued combat participation are caller checks.
    pub fn deals_in_step(self, first_step: bool, initially_early: bool) -> bool {
        if first_step {
            initially_early
        } else {
            !initially_early || self.double_strike
        }
    }

    /// Damage of zero is not dealt and cannot mark a deathtouch victim.
    pub fn deathtouch_hit(self, damage: u16) -> bool {
        self.deathtouch && damage > 0
    }

    /// Called only for actual damage, never for a generic loss-of-life event.
    pub fn lifelink_gain(self, damage: u16) -> u16 {
        if self.lifelink {
            damage
        } else {
            0
        }
    }

    /// Lethal allocation for trample. No damage assignment order is imposed.
    /// Positive deathtouch damage is lethal even below the remaining toughness.
    pub fn lethal_assignment(self, toughness: u16, marked: u16, assigned: u16) -> bool {
        marked >= toughness || assigned >= toughness - marked || (self.deathtouch && assigned > 0)
    }
}
