//! Definition handles into one immutable, data-loaded registry.
use crate::registry::{Ability, CardType, Layout, ManaCost};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Color {
    Green,
    White,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deck {
    Green,
    White,
    RegistryFixture,
}
impl Deck {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "green" => Ok(Self::Green),
            "white" => Ok(Self::White),
            "fixture" => Ok(Self::RegistryFixture),
            _ => Err(format!("unsupported deck: {s}; choose green or white")),
        }
    }
    pub fn cards(self) -> Vec<Card> {
        let definitions = match self {
            Self::Green => GREEN_DECK,
            Self::White => WHITE_DECK,
            Self::RegistryFixture => REGISTRY_FIXTURE_DECK,
        };
        Vec::from(definitions)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Card(pub(crate) usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub oracle_id: &'static str,
    pub card_revision: &'static str,
    pub registry_revision: &'static str,
    pub rules_date: &'static str,
    pub layout: Layout,
    pub face: u8,
    pub card_type: CardType,
    pub cost: ManaCost,
    pub stats: Option<(u16, u16)>,
    pub ability: Ability,
    pub name: &'static str,
    pub color: Color,
    pub generic: u16,
    pub colored: u16,
    pub power: u16,
    pub toughness: u16,
}
/// Executable immutable definition; Card is its private-index handle.
pub type CardDefinition = Facts;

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
        matches!(self.facts().card_type, CardType::BasicLand)
    }
}
pub const DECK_ARTIFACT: &str = include_str!("decks.tsv");
pub const ARTIFACT: &str = include_str!("registry.tsv");
pub const DEFINITION_COUNT: usize = crate::registry::row_count(ARTIFACT);
// Generated data only; regenerated and checked against the portable artifact.
include!("registry_data.rs");

impl Facts {
    // Used only while filling a validated registry; never exposed by the loader.
    pub(crate) const EMPTY: Self = Self {
        name: "",
        oracle_id: "",
        card_revision: "",
        registry_revision: "",
        rules_date: "",
        layout: Layout::Normal,
        face: 0,
        card_type: CardType::Creature,
        cost: ManaCost {
            generic: 0,
            symbols: [0; 5],
        },
        stats: None,
        ability: Ability::Vanilla,
        color: Color::Green,
        generic: 0,
        colored: 0,
        power: 0,
        toughness: 0,
    };
}

// Rust itself validates the shipped artifact and its complete generated table.
// This constant is not a game transition: the extracted boundary is the resulting
// immutable table, with a finite checked identity and well-formedness proof.
const _: () = match crate::registry::load_reviewed(ARTIFACT) {
    Ok(_) => (),
    Err(_) => panic!("shipped registry is invalid or generated definitions drifted"),
};

const _: () = assert!(crate::registry::valid_decks(
    DECK_ARTIFACT,
    &[GREEN_DECK, WHITE_DECK, REGISTRY_FIXTURE_DECK],
    DEFINITION_COUNT,
));
