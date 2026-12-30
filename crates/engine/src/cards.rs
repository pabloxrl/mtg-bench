//! Definition handles into one immutable, data-loaded registry.
use crate::registry::{Ability, CardType, Layout, ManaCost};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Color {
    Green,
    White,
    Red,
    Blue,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deck {
    Green,
    White,
    RegistryFixture,
    ReachFixture,
    FlyingFixture,
    HasteFixture,
    StrikeFixture,
    VenomFixture,
    RaptorFixture,
    /// Internal forty-card scenario composition; intentionally absent from CLI parsing.
    StackFixture,
    /// Internal spell-composition fixture, pending formal release gates.
    SpellFixture,
    /// Internal activated-ability composition, not exposed by CLI parsing.
    ActivatedFixture,
    /// Internal trigger/counter composition; formal release gates are pending.
    TriggeredFixture,
    /// Internal prevention composition; formal release gates are pending.
    EffectsFixture,
}
impl Deck {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "green" => Ok(Self::Green),
            "white" => Ok(Self::White),
            "fixture" => Ok(Self::RegistryFixture),
            "reach" => Ok(Self::ReachFixture),
            "flying" => Ok(Self::FlyingFixture),
            "haste" => Ok(Self::HasteFixture),
            "strike" => Ok(Self::StrikeFixture),
            "venom" => Ok(Self::VenomFixture),
            "raptor" => Ok(Self::RaptorFixture),
            _ => Err(format!("unsupported deck: {s}; choose green, white, fixture, flying, reach, haste, strike, venom or raptor")),
        }
    }
    pub fn cards(self) -> Vec<Card> {
        let definitions = match self {
            Self::Green => GREEN_DECK,
            Self::White => WHITE_DECK,
            Self::RegistryFixture => REGISTRY_FIXTURE_DECK,
            Self::ReachFixture => REACH_FIXTURE_DECK,
            Self::FlyingFixture => FLYING_FIXTURE_DECK,
            Self::HasteFixture => HASTE_FIXTURE_DECK,
            Self::StrikeFixture => STRIKE_FIXTURE_DECK,
            Self::VenomFixture => VENOM_FIXTURE_DECK,
            Self::RaptorFixture => RAPTOR_FIXTURE_DECK,
            Self::StackFixture => STACK_FIXTURE_DECK,
            Self::SpellFixture => SPELL_FIXTURE_DECK,
            Self::ActivatedFixture => ACTIVATED_FIXTURE_DECK,
            Self::TriggeredFixture => TRIGGERED_FIXTURE_DECK,
            Self::EffectsFixture => EFFECTS_FIXTURE_DECK,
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
    /// Intrinsic keywords from the definition. Combat also evaluates supported
    /// continuous grants from the current public game state.
    pub fn keywords(self) -> crate::keywords::Keywords {
        match self.facts().ability {
            Ability::Keywords(value)
            | Ability::GraveyardTrample(value)
            | Ability::PreventDamage(_, value) => value,
            _ => crate::keywords::Keywords::NONE,
        }
    }
    pub fn grants_graveyard_trample(self) -> bool {
        self.0 < DEFINITION_BOUND && matches!(self.facts().ability, Ability::GraveyardTrample(_))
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
const _: () = assert!(DEFINITION_BOUND == DEFINITION_COUNT);
const _: () = match crate::registry::load_reviewed(ARTIFACT) {
    Ok(_) => (),
    Err(_) => panic!("shipped registry is invalid or generated definitions drifted"),
};

const _: () = assert!(crate::registry::valid_decks(
    DECK_ARTIFACT,
    &[
        GREEN_DECK,
        WHITE_DECK,
        REGISTRY_FIXTURE_DECK,
        REACH_FIXTURE_DECK,
        FLYING_FIXTURE_DECK,
        HASTE_FIXTURE_DECK,
        STRIKE_FIXTURE_DECK,
        VENOM_FIXTURE_DECK,
        RAPTOR_FIXTURE_DECK,
        STACK_FIXTURE_DECK,
        SPELL_FIXTURE_DECK,
        ACTIVATED_FIXTURE_DECK,
        TRIGGERED_FIXTURE_DECK,
        EFFECTS_FIXTURE_DECK
    ],
    DEFINITION_COUNT,
));
