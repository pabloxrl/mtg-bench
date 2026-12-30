//! Selected prevention semantics, applied to each damage event before its
//! consequences. This subset has one unconditional self-prevention operation;
//! it has no competing replacements, controller ordering choices, shields,
//! damage redirection, or unpreventable damage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prevention {
    AllDamageToSelf,
}

impl Prevention {
    /// A prevented event deals zero damage. Callers must use this result for
    /// marking damage, lifelink and deathtouch, not just for marked damage.
    pub fn damage(self, _amount: u16) -> u16 {
        match self {
            Self::AllDamageToSelf => 0,
        }
    }
}
