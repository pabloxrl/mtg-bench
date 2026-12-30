//! Typed tokens selected by exact source templates. These definitions are not
//! physical cards, cannot appear in deck recipes, and have no self triggers or
//! activated abilities. Token identity is allocated separately on every creation.
use crate::{keywords::Keywords, Color};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Soldier,
    Spirit,
    Goblin,
}

impl Definition {
    pub fn name(self) -> &'static str {
        match self {
            Self::Soldier => "Soldier token",
            Self::Spirit => "Spirit token",
            Self::Goblin => "Goblin token",
        }
    }
    pub fn color(self) -> Color {
        match self {
            Self::Soldier | Self::Spirit => Color::White,
            Self::Goblin => Color::Red,
        }
    }
    pub fn power(self) -> u16 {
        1
    }
    pub fn toughness(self) -> u16 {
        1
    }
    pub fn keywords(self) -> Keywords {
        match self {
            Self::Spirit => Keywords {
                flying: true,
                ..Keywords::NONE
            },
            Self::Soldier | Self::Goblin => Keywords::NONE,
        }
    }
}
