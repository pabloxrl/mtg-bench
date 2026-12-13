//! Closed factual catalog; arbitrary cards cannot enter a game.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Color {
    Green,
    White,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deck {
    Green,
    White,
}
impl Deck {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "green" => Ok(Self::Green),
            "white" => Ok(Self::White),
            _ => Err(format!("unsupported deck: {s}; choose green or white")),
        }
    }
    pub fn cards(self) -> Vec<Card> {
        let base = if self == Self::Green { 0 } else { 7 };
        // A fixed teaching deck: sixteen basics and four of each creature.
        // The literal is the production deck, also checked by the extracted proof.
        Vec::from([
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base),
            Card(base + 1),
            Card(base + 1),
            Card(base + 1),
            Card(base + 1),
            Card(base + 2),
            Card(base + 2),
            Card(base + 2),
            Card(base + 2),
            Card(base + 3),
            Card(base + 3),
            Card(base + 3),
            Card(base + 3),
            Card(base + 4),
            Card(base + 4),
            Card(base + 4),
            Card(base + 4),
            Card(base + 5),
            Card(base + 5),
            Card(base + 5),
            Card(base + 5),
            Card(base + 6),
            Card(base + 6),
            Card(base + 6),
            Card(base + 6),
        ])
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Card(pub(crate) usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub name: &'static str,
    pub color: Color,
    pub generic: u16,
    pub colored: u16,
    pub power: u16,
    pub toughness: u16,
}
impl Card {
    pub fn named(name: &str) -> Result<Self, String> {
        CATALOG
            .iter()
            .position(|c| c.name == name)
            .map(Self)
            .ok_or_else(|| format!("unsupported card: {name}"))
    }
    pub fn facts(self) -> Facts {
        CATALOG[self.0]
    }
    pub fn is_land(self) -> bool {
        self.facts().toughness == 0
    }
}
pub const CATALOG: [Facts; 14] = [
    Facts {
        name: "Forest",
        color: Color::Green,
        generic: 0,
        colored: 0,
        power: 0,
        toughness: 0,
    },
    Facts {
        name: "Grizzly Bears",
        color: Color::Green,
        generic: 1,
        colored: 1,
        power: 2,
        toughness: 2,
    },
    Facts {
        name: "Runeclaw Bear",
        color: Color::Green,
        generic: 1,
        colored: 1,
        power: 2,
        toughness: 2,
    },
    Facts {
        name: "Centaur Courser",
        color: Color::Green,
        generic: 2,
        colored: 1,
        power: 3,
        toughness: 3,
    },
    Facts {
        name: "Nessian Courser",
        color: Color::Green,
        generic: 2,
        colored: 1,
        power: 3,
        toughness: 3,
    },
    Facts {
        name: "Rumbling Baloth",
        color: Color::Green,
        generic: 2,
        colored: 2,
        power: 4,
        toughness: 4,
    },
    Facts {
        name: "Vastwood Gorger",
        color: Color::Green,
        generic: 5,
        colored: 1,
        power: 5,
        toughness: 6,
    },
    Facts {
        name: "Plains",
        color: Color::White,
        generic: 0,
        colored: 0,
        power: 0,
        toughness: 0,
    },
    Facts {
        name: "Savannah Lions",
        color: Color::White,
        generic: 0,
        colored: 1,
        power: 2,
        toughness: 1,
    },
    Facts {
        name: "Elite Vanguard",
        color: Color::White,
        generic: 0,
        colored: 1,
        power: 2,
        toughness: 1,
    },
    Facts {
        name: "Silvercoat Lion",
        color: Color::White,
        generic: 1,
        colored: 1,
        power: 2,
        toughness: 2,
    },
    Facts {
        name: "Traveling Philosopher",
        color: Color::White,
        generic: 1,
        colored: 1,
        power: 2,
        toughness: 2,
    },
    Facts {
        name: "Pillarfield Ox",
        color: Color::White,
        generic: 3,
        colored: 1,
        power: 2,
        toughness: 4,
    },
    Facts {
        name: "Siege Mastodon",
        color: Color::White,
        generic: 4,
        colored: 1,
        power: 3,
        toughness: 5,
    },
];
