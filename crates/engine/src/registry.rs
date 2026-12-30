//! Bounded data ingestion. This module performs no I/O and executes no Oracle prose.
//! Successfully loading a registry is not a proof of a playable deck composition.
use crate::cards::{Color, Facts};

pub const MAX_REGISTRY_BYTES: usize = 131_072;
pub const MAX_DEFINITIONS: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CardType {
    BasicLand,
    Creature,
    Instant,
    Sorcery,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    Normal,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ability {
    Vanilla,
    PreventDamage(crate::effects::Prevention, crate::keywords::Keywords),
    Triggered(crate::triggers::Ability),
    Activated(crate::activated::Ability),
    Spell(crate::spells::Program),
    /// Damage to one target, or to two distinct targets when second is nonzero.
    Damage {
        first: u16,
        second: u16,
    },
    Keywords(crate::keywords::Keywords),
    BasicMana(Color),
    /// Intrinsic keywords plus the graveyard/Forest-conditioned team grant.
    GraveyardTrample(crate::keywords::Keywords),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManaCost {
    pub generic: u16,
    /// White, blue, black, red, green. Hybrid, Phyrexian, snow, X and colorless
    /// requirements are deliberately unsupported by this schema version.
    pub symbols: [u16; 5],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegistryError {
    Size,
    Format,
    Version,
    Revision,
    Identity,
    Duplicate,
    Layout,
    Type,
    Cost,
    Stats,
    Operation,
    UnsupportedComposition,
}

const fn same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
const fn split(s: &str, byte: u8) -> (&str, &str, bool) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == byte {
            let (left, right) = s.split_at(i);
            return (left, right.split_at(1).1, true);
        }
        i += 1;
    }
    (s, "", false)
}
const fn number(s: &str, max: u16) -> Result<u16, RegistryError> {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes.len() > 5 || (bytes.len() > 1 && bytes[0] == b'0') {
        return Err(RegistryError::Format);
    }
    let mut n = 0u32;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] < b'0' || bytes[i] > b'9' {
            return Err(RegistryError::Format);
        }
        n = n * 10 + (bytes[i] - b'0') as u32;
        if n > max as u32 {
            return Err(RegistryError::Size);
        }
        i += 1;
    }
    Ok(n as u16)
}
const fn color(s: &str) -> Result<Color, RegistryError> {
    if same(s, "G") {
        Ok(Color::Green)
    } else if same(s, "W") {
        Ok(Color::White)
    } else if same(s, "R") {
        Ok(Color::Red)
    } else if same(s, "U") {
        Ok(Color::Blue)
    } else {
        Err(RegistryError::UnsupportedComposition)
    }
}
/// Strict brace-token syntax; each numeric and colored term is bounded.
pub const fn parse_cost(s: &str) -> Result<ManaCost, RegistryError> {
    let mut cost = ManaCost {
        generic: 0,
        symbols: [0; 5],
    };
    if same(s, "-") {
        return Ok(cost);
    }
    if s.is_empty() || s.len() > 32 {
        return Err(RegistryError::Cost);
    }
    let mut rest = s;
    let mut saw_generic = false;
    while !rest.is_empty() {
        if rest.as_bytes()[0] != b'{' {
            return Err(RegistryError::Cost);
        }
        let (token, tail, closed) = split(rest.split_at(1).1, b'}');
        if !closed {
            return Err(RegistryError::Cost);
        }
        let index = if same(token, "W") {
            0
        } else if same(token, "U") {
            1
        } else if same(token, "B") {
            2
        } else if same(token, "R") {
            3
        } else if same(token, "G") {
            4
        } else {
            5
        };
        if index < 5 {
            if cost.symbols[index] >= 6 {
                return Err(RegistryError::Cost);
            }
            cost.symbols[index] += 1;
        } else {
            if saw_generic || rest.len() != s.len() {
                return Err(RegistryError::Cost);
            }
            cost.generic = match number(token, 6) {
                Ok(n) => n,
                Err(_) => return Err(RegistryError::Cost),
            };
            saw_generic = true;
        }
        rest = tail;
    }
    let mut total = cost.generic;
    let mut i = 0;
    while i < 5 {
        total += cost.symbols[i];
        i += 1;
    }
    if total > 6 {
        return Err(RegistryError::Cost);
    }
    Ok(cost)
}
const fn hex_revision(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() != 64 {
        return false;
    }
    let mut i = 0;
    while i < 64 {
        if !((b[i] >= b'0' && b[i] <= b'9') || (b[i] >= b'a' && b[i] <= b'f')) {
            return false;
        }
        i += 1;
    }
    true
}
const fn oracle_id(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() != 36 {
        return false;
    }
    let mut i = 0;
    while i < 36 {
        if i == 8 || i == 13 || i == 18 || i == 23 {
            if b[i] != b'-' {
                return false;
            }
        } else if !((b[i] >= b'0' && b[i] <= b'9') || (b[i] >= b'a' && b[i] <= b'f')) {
            return false;
        }
        i += 1;
    }
    true
}

const fn valid_date(date: &str) -> bool {
    let b = date.as_bytes();
    if b.len() != 10 {
        return false;
    }
    let mut i = 0;
    while i < 10 {
        if i == 4 || i == 7 {
            if b[i] != b'-' {
                return false;
            }
        } else if b[i] < b'0' || b[i] > b'9' {
            return false;
        }
        i += 1;
    }
    let month = (b[5] - b'0') * 10 + b[6] - b'0';
    let day = (b[8] - b'0') * 10 + b[9] - b'0';
    let year = (b[0] - b'0') as u16 * 1000
        + (b[1] - b'0') as u16 * 100
        + (b[2] - b'0') as u16 * 10
        + (b[3] - b'0') as u16;
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400)) {
                29
            } else {
                28
            }
        }
        _ => 0,
    };
    year >= 1993 && day > 0 && day <= max_day
}

/// The exact row count is derived from the reviewed artifact, never a runtime
/// capacity supplied by untrusted input. Empty/trailing rows are rejected by load.
pub const fn row_count(text: &str) -> usize {
    let b = text.as_bytes();
    let mut n = 0usize;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\n' {
            n += 1;
        }
        i += 1;
    }
    n.saturating_sub(1)
}

/// Borrowed immutable registry. Construction is private; all rows pass validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registry<const N: usize> {
    definitions: [Facts; N],
}
impl<const N: usize> Registry<N> {
    pub const fn definitions(&self) -> &[Facts; N] {
        &self.definitions
    }
    /// Load the portable TSV artifact. A revision argument is mandatory: callers
    /// must select a reviewed revision rather than silently accepting drift.
    pub const fn load(text: &'static str, revision: &str) -> Result<Self, RegistryError> {
        if text.len() > MAX_REGISTRY_BYTES || N == 0 || N > MAX_DEFINITIONS {
            return Err(RegistryError::Size);
        }
        let (header, mut rest, end) = split(text, b'\n');
        if !end {
            return Err(RegistryError::Format);
        }
        let (version, tail, ok) = split(header, b'\t');
        if !ok || !same(version, "mtg-registry-v1") {
            return Err(RegistryError::Version);
        }
        let (actual, date, ok) = split(tail, b'\t');
        if !ok || !same(actual, revision) || revision.is_empty() || revision.len() > 64 {
            return Err(RegistryError::Revision);
        }
        if !valid_date(date) {
            return Err(RegistryError::Revision);
        }
        let mut definitions = [Facts::EMPTY; N];
        let mut row = 0;
        while !rest.is_empty() {
            if row >= N {
                return Err(RegistryError::Size);
            }
            let (line, tail, ended) = split(rest, b'\n');
            if !ended || line.len() > 1024 {
                return Err(RegistryError::Format);
            }
            rest = tail;
            let mut fields = [""; 12];
            let mut remaining = line;
            let mut j = 0;
            while j < 11 {
                let (field, tail, ok) = split(remaining, b'\t');
                if !ok {
                    return Err(RegistryError::Format);
                }
                fields[j] = field;
                remaining = tail;
                j += 1;
            }
            fields[11] = remaining;
            let id = match number(fields[0], 255) {
                Ok(n) => n as usize,
                Err(_) => return Err(RegistryError::Identity),
            };
            if id != row {
                return Err(RegistryError::Identity);
            }
            if fields[1].is_empty()
                || fields[1].len() > 128
                || !oracle_id(fields[2])
                || !hex_revision(fields[3])
            {
                return Err(RegistryError::Identity);
            }
            j = 0;
            while j < row {
                if same(definitions[j].oracle_id, fields[2]) || same(definitions[j].name, fields[1])
                {
                    return Err(RegistryError::Duplicate);
                }
                j += 1;
            }
            if !same(fields[4], "normal") || !same(fields[5], "0") {
                return Err(RegistryError::Layout);
            }
            let card_type = if same(fields[6], "land") {
                CardType::BasicLand
            } else if same(fields[6], "creature") {
                CardType::Creature
            } else if same(fields[6], "instant") {
                CardType::Instant
            } else if same(fields[6], "sorcery") {
                CardType::Sorcery
            } else {
                return Err(RegistryError::Type);
            };
            let cost = match parse_cost(fields[7]) {
                Ok(c) => c,
                Err(e) => return Err(e),
            };
            let c = match color(fields[10]) {
                Ok(c) => c,
                Err(e) => return Err(e),
            };
            let ci = match c {
                Color::Green => 4,
                Color::White => 0,
                Color::Red => 3,
                Color::Blue => 1,
            };
            j = 0;
            while j < 5 {
                if j != ci && cost.symbols[j] != 0 {
                    return Err(RegistryError::UnsupportedComposition);
                }
                j += 1;
            }
            let (stats, power, toughness, ability) = match card_type {
                CardType::BasicLand => {
                    if !same(fields[7], "-") || !same(fields[8], "-") || !same(fields[9], "-") {
                        return Err(RegistryError::Stats);
                    }
                    if !(same(fields[11], "mana:G") && ci == 4
                        || same(fields[11], "mana:W") && ci == 0
                        || same(fields[11], "mana:R") && ci == 3
                        || same(fields[11], "mana:U") && ci == 1)
                    {
                        return Err(RegistryError::Operation);
                    }
                    (None, 0, 0, Ability::BasicMana(c))
                }
                CardType::Instant | CardType::Sorcery => {
                    if same(fields[7], "-") {
                        return Err(RegistryError::Cost);
                    }
                    if !same(fields[8], "-") || !same(fields[9], "-") {
                        return Err(RegistryError::Stats);
                    }
                    let ability = if same(fields[11], "damage:2") {
                        Ability::Damage {
                            first: 2,
                            second: 0,
                        }
                    } else if same(fields[11], "damage:3") {
                        Ability::Damage {
                            first: 3,
                            second: 0,
                        }
                    } else if same(fields[11], "damage:2,1") {
                        Ability::Damage {
                            first: 2,
                            second: 1,
                        }
                    } else {
                        match parse_spell(fields[11]) {
                            Some(program) => Ability::Spell(program),
                            None => return Err(RegistryError::Operation),
                        }
                    };
                    (None, 0, 0, ability)
                }
                CardType::Creature => {
                    if same(fields[7], "-") {
                        return Err(RegistryError::Cost);
                    }
                    let p = match number(fields[8], 5) {
                        Ok(p) => p,
                        Err(_) => return Err(RegistryError::Stats),
                    };
                    let t = match number(fields[9], 6) {
                        Ok(t) => t,
                        Err(_) => return Err(RegistryError::Stats),
                    };
                    if t == 0 {
                        return Err(RegistryError::Stats);
                    }
                    let ability = match parse_ability(fields[11]) {
                        Ok(a) => a,
                        Err(e) => return Err(e),
                    };
                    (Some((p, t)), p, t, ability)
                }
            };
            definitions[row] = Facts {
                name: fields[1],
                oracle_id: fields[2],
                card_revision: fields[3],
                registry_revision: actual,
                rules_date: date,
                layout: Layout::Normal,
                face: 0,
                card_type,
                cost,
                stats,
                ability,
                color: c,
                generic: cost.generic,
                colored: cost.symbols[ci],
                power,
                toughness,
            };
            row += 1;
        }
        if row != N {
            return Err(RegistryError::Size);
        }
        Ok(Self { definitions })
    }
}

/// Bind ingestion to the exact reviewed and extracted executable definition set.
/// Structural validation alone never grants playable support to external data.
pub const fn load_reviewed(
    text: &str,
) -> Result<Registry<{ crate::cards::DEFINITION_COUNT }>, RegistryError> {
    if !same(text, crate::cards::ARTIFACT) {
        return Err(RegistryError::Revision);
    }
    let registry = match Registry::load(crate::cards::ARTIFACT, "teaching-v1") {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    if compiled_matches(&registry, &crate::cards::CATALOG) {
        Ok(registry)
    } else {
        Err(RegistryError::Revision)
    }
}

pub(crate) const fn compiled_matches<const N: usize>(
    registry: &Registry<N>,
    compiled: &[Facts; N],
) -> bool {
    let mut i = 0;
    while i < N {
        let a = registry.definitions[i];
        let b = compiled[i];
        if !same(a.name, b.name)
            || !same(a.oracle_id, b.oracle_id)
            || !same(a.card_revision, b.card_revision)
            || !same(a.registry_revision, b.registry_revision)
            || !same(a.rules_date, b.rules_date)
            || a.layout as u8 != b.layout as u8
            || a.face != b.face
            || a.card_type as u8 != b.card_type as u8
            || a.color as u8 != b.color as u8
            || a.generic != b.generic
            || a.colored != b.colored
            || a.power != b.power
            || a.toughness != b.toughness
            || a.cost.generic != b.cost.generic
        {
            return false;
        }
        match (a.stats, b.stats) {
            (None, None) => {}
            (Some((ap, at)), Some((bp, bt))) => {
                if ap != bp || at != bt {
                    return false;
                }
            }
            _ => return false,
        }
        match (a.ability, b.ability) {
            (Ability::Vanilla, Ability::Vanilla) => {}
            (Ability::Triggered(a), Ability::Triggered(b)) => {
                if a.event as u8 != b.event as u8 || !a.program.same(b.program) {
                    return false;
                }
            }
            (Ability::Activated(a), Ability::Activated(b)) => {
                if !a.same(b) {
                    return false;
                }
            }
            (Ability::Spell(a), Ability::Spell(b)) => {
                if !a.same(b) {
                    return false;
                }
            }
            (
                Ability::Damage {
                    first: a,
                    second: b,
                },
                Ability::Damage {
                    first: c,
                    second: d,
                },
            ) => {
                if a != c || b != d {
                    return false;
                }
            }
            (Ability::Keywords(a), Ability::Keywords(b))
            | (Ability::GraveyardTrample(a), Ability::GraveyardTrample(b))
            | (
                Ability::PreventDamage(crate::effects::Prevention::AllDamageToSelf, a),
                Ability::PreventDamage(crate::effects::Prevention::AllDamageToSelf, b),
            ) => {
                if a.flying != b.flying
                    || a.reach != b.reach
                    || a.vigilance != b.vigilance
                    || a.haste != b.haste
                    || a.first_strike != b.first_strike
                    || a.double_strike != b.double_strike
                    || a.trample != b.trample
                    || a.deathtouch != b.deathtouch
                    || a.lifelink != b.lifelink
                {
                    return false;
                }
            }
            (Ability::BasicMana(ac), Ability::BasicMana(bc)) => {
                if ac as u8 != bc as u8 {
                    return false;
                }
            }
            _ => return false,
        }
        let mut j = 0;
        while j < 5 {
            if a.cost.symbols[j] != b.cost.symbols[j] {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Validate every generated constructor against the portable reviewed recipes.
pub(crate) const fn valid_decks(
    text: &str,
    decks: &[[crate::cards::Card; 40]; 14],
    definitions: usize,
) -> bool {
    if text.len() > 4096 {
        return false;
    }
    let names = [
        "green",
        "white",
        "fixture",
        "reach",
        "flying",
        "haste",
        "strike",
        "venom",
        "raptor",
        "stack_internal",
        "spells_internal",
        "activated_internal",
        "triggered_internal",
        "effects_internal",
    ];
    let mut rest = text;
    let mut d = 0;
    while d < names.len() {
        let (line, tail, newline) = split(rest, b'\n');
        if !newline {
            return false;
        }
        let (name, mut ids, tab) = split(line, b'\t');
        if !tab || !same(name, names[d]) {
            return false;
        }
        let mut i = 0;
        while i < 40 {
            let (id, remaining, comma) = split(ids, b',');
            if comma != (i < 39) {
                return false;
            }
            let value = match number(id, 255) {
                Ok(n) => n as usize,
                Err(_) => return false,
            };
            if value >= definitions || value != decks[d][i].0 {
                return false;
            }
            ids = remaining;
            i += 1;
        }
        if !ids.is_empty() {
            return false;
        }
        rest = tail;
        d += 1;
    }
    rest.is_empty()
}

#[cfg(test)]
#[path = "registry_tests.rs"]
mod tests;

/// Canonical comma-separated intrinsic keywords, in flying/reach/vigilance/haste
/// then first_strike/double_strike/trample/deathtouch/lifelink order, followed by
/// the optional graveyard_trample_if_forest static program. Unknown, repeated,
/// empty and reordered operations fail closed.
pub const fn parse_ability(text: &str) -> Result<Ability, RegistryError> {
    let (prefix, body, found) = split(text, b':');
    if found && same(prefix, "trigger") {
        let (event, effect, separated) = split(body, b':');
        if !separated {
            return Err(RegistryError::Operation);
        }
        let event = if same(event, "enter") {
            crate::triggers::EventKind::EntersBattlefield
        } else if same(event, "dies") {
            crate::triggers::EventKind::Dies
        } else {
            return Err(RegistryError::Operation);
        };
        // Mandatory self-event triggers share spell instructions and target
        // filters. Optional effects and triggers watching other objects remain
        // unsupported; parsing a program does not admit a deck composition.
        let program = if same(effect, "draw:1") {
            crate::spells::Program::draw(1)
        } else {
            match parse_spell(effect) {
                Some(program) => program,
                None => return Err(RegistryError::Operation),
            }
        };
        return Ok(Ability::Triggered(crate::triggers::Ability {
            event,
            program,
        }));
    }
    if found && same(prefix, "activate") {
        return match parse_activation(body) {
            Ok(ability) => Ok(Ability::Activated(ability)),
            Err(e) => Err(e),
        };
    }
    if same(text, "vanilla") {
        return Ok(Ability::Vanilla);
    }
    let mut keywords = crate::keywords::Keywords::NONE;
    let mut rest = text;
    let mut last = 0;
    let mut graveyard_trample = false;
    let mut prevention = false;
    loop {
        let (word, tail, more) = split(rest, b',');
        let order = if same(word, "flying") {
            keywords.flying = true;
            1
        } else if same(word, "reach") {
            keywords.reach = true;
            2
        } else if same(word, "vigilance") {
            keywords.vigilance = true;
            3
        } else if same(word, "haste") {
            keywords.haste = true;
            4
        } else if same(word, "first_strike") {
            keywords.first_strike = true;
            5
        } else if same(word, "double_strike") {
            keywords.double_strike = true;
            6
        } else if same(word, "trample") {
            keywords.trample = true;
            7
        } else if same(word, "deathtouch") {
            keywords.deathtouch = true;
            8
        } else if same(word, "lifelink") {
            keywords.lifelink = true;
            9
        } else if same(word, "prevent_all_damage_to_self") {
            prevention = true;
            10
        } else if same(word, "graveyard_trample_if_forest") {
            graveyard_trample = true;
            10
        } else {
            return Err(RegistryError::Operation);
        };
        if order <= last {
            return Err(RegistryError::Operation);
        }
        last = order;
        if !more {
            break;
        }
        rest = tail;
    }
    if prevention {
        Ok(Ability::PreventDamage(
            crate::effects::Prevention::AllDamageToSelf,
            keywords,
        ))
    } else if graveyard_trample {
        Ok(Ability::GraveyardTrample(keywords))
    } else {
        Ok(Ability::Keywords(keywords))
    }
}

/// Canonical bounded programs selected by the executable overlay. Oracle text
/// is validated by the compiler, never interpreted by a game transition.
const fn parse_spell(s: &str) -> Option<crate::spells::Program> {
    use crate::keywords::Keywords;
    use crate::spells::{CreatureFilter, Program};
    let flying = Keywords {
        flying: true,
        ..Keywords::NONE
    };
    let program = if same(s, "draw:2") {
        Program::draw(2)
    } else if same(s, "draw:3") {
        Program::draw(3)
    } else if same(s, "tokens:spirit:1") {
        Program::tokens(crate::tokens::Definition::Spirit, 1)
    } else if same(s, "tokens:soldier:2") {
        Program::tokens(crate::tokens::Definition::Soldier, 2)
    } else if same(s, "tokens:goblin:2") {
        Program::tokens(crate::tokens::Definition::Goblin, 2)
    } else if same(s, "counters:1") {
        Program::counters(1)
    } else if same(s, "destroy:flying") {
        Program::destroy(CreatureFilter::Flying)
    } else if same(s, "destroy:tapped") {
        Program::destroy(CreatureFilter::Tapped)
    } else if same(s, "modify:3,3") {
        Program::modify(3, 3, Keywords::NONE)
    } else if same(s, "modify:4,4") {
        Program::modify(4, 4, Keywords::NONE)
    } else if same(s, "modify:0,0:flying") {
        Program::modify(0, 0, flying)
    } else if same(s, "modify:2,2:flying") {
        Program::modify(2, 2, flying)
    } else {
        return None;
    };
    if program.valid() {
        Some(program)
    } else {
        None
    }
}

/// Parse a bounded activation overlay: `tap|{1}{R}|priority|damage:1`.
/// This parses semantics only; registry/deck admission still requires a reviewed
/// definition and its composition proof. Unsupported costs never become callbacks.
pub const fn parse_activation(s: &str) -> Result<crate::activated::Ability, RegistryError> {
    use crate::activated::{Ability, Cost, Effect, Timing};
    use crate::spells::{
        Condition, Instruction, Program, Quantity, SourceBinding, TargetChoices, TargetFilter,
        TargetSlot,
    };
    let (tap, rest, found) = split(s, b'|');
    if !found {
        return Err(RegistryError::Operation);
    }
    let tap = if same(tap, "tap") {
        true
    } else if same(tap, "none") {
        false
    } else {
        return Err(RegistryError::Cost);
    };
    let (mana, rest, found) = split(rest, b'|');
    if !found {
        return Err(RegistryError::Operation);
    }
    let mana = match parse_cost(mana) {
        Ok(c) => c,
        Err(e) => return Err(e),
    };
    let (timing, effect, found) = split(rest, b'|');
    if !found {
        return Err(RegistryError::Operation);
    }
    let timing = if same(timing, "priority") {
        Timing::Priority
    } else if same(timing, "sorcery") {
        Timing::Sorcery
    } else {
        return Err(RegistryError::Operation);
    };
    let (operation, parameter, found) = split(effect, b':');
    if !found {
        return Err(RegistryError::Operation);
    }
    let effect = if same(operation, "mana") {
        let kind = if same(parameter, "W") {
            0
        } else if same(parameter, "U") {
            1
        } else if same(parameter, "B") {
            2
        } else if same(parameter, "R") {
            3
        } else if same(parameter, "G") {
            4
        } else if same(parameter, "C") {
            5
        } else {
            return Err(RegistryError::Operation);
        };
        Effect::Mana { kind, amount: 1 }
    } else if same(operation, "draw") {
        let amount = match number(parameter, 4) {
            Ok(n) => n,
            Err(_) => return Err(RegistryError::Operation),
        };
        Effect::Program(Program::draw(amount))
    } else if same(operation, "damage") {
        let amount = match number(parameter, 4) {
            Ok(n) => n,
            Err(_) => return Err(RegistryError::Operation),
        };
        Effect::Program(Program {
            targets: TargetChoices::One(TargetFilter::AnyTarget),
            condition: Condition::Always,
            first: Instruction::Damage {
                source: SourceBinding::ThisSpell,
                target: TargetSlot::First,
                amount: Quantity::Fixed(amount),
            },
            second: None,
        })
    } else {
        return Err(RegistryError::Operation);
    };
    let ability = Ability {
        cost: Cost { tap, mana },
        timing,
        effect,
    };
    if ability.valid() {
        Ok(ability)
    } else {
        Err(RegistryError::Operation)
    }
}
