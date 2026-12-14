//! Small, total combat primitives. No allocation, I/O, randomness, or policies.
#![forbid(unsafe_code)]

/// Life is represented as remaining positive life; zero means loss.
/// The caller aggregates simultaneous life gain before calling this function.
/// Negative life is unobservable after the immediate state-based loss.
/// This is loss of life, not a damage event, and never creates lifelink gain.
pub fn lose_life(life: u16, damage: u16) -> u16 {
    life.saturating_sub(damage)
}

pub fn lethal(toughness: u16, marked: u16) -> bool {
    marked >= toughness
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exhaustive_small_domain() {
        for life in 0..=20 {
            for damage in 0..=120 {
                assert_eq!(
                    lose_life(life, damage),
                    (i32::from(life) - i32::from(damage)).max(0) as u16
                );
                assert!(lose_life(life, damage) <= life);
                assert_eq!(lethal(life, damage), damage >= life);
            }
        }
        assert_eq!(lose_life(u16::MAX, u16::MAX), 0);
    }
}
