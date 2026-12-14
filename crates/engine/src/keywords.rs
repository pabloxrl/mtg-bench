//! Intrinsic, unconditional creature keywords. These predicates do not grant
//! priority, pay costs, change control history, or manufacture activated abilities.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Keywords {
    pub flying: bool,
    pub reach: bool,
    pub vigilance: bool,
    pub haste: bool,
}
impl Keywords {
    pub const NONE: Self = Self {
        flying: false,
        reach: false,
        vigilance: false,
        haste: false,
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
