//! Human-readable formatting is outside the deterministic rules call graph.
use crate::{Action, Phase, Player};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ActionError {
    GameOver,
    WrongPlayer { expected: Player, actual: Player },
    IllegalAction { action: Action, phase: Phase },
}
impl std::fmt::Display for ActionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::GameOver => write!(f, "game is over; no further actions are legal"),
            Self::WrongPlayer { expected, actual } => {
                write!(f, "waiting for {expected:?}, not {actual:?}")
            }
            Self::IllegalAction { action, phase } => write!(
                f,
                "{action:?} is not legal during {phase:?}; choose a listed action"
            ),
        }
    }
}
impl std::error::Error for ActionError {}
impl From<ActionError> for String {
    fn from(error: ActionError) -> Self {
        error.to_string()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvariantError {
    CardConservation,
    LifeBound,
    PermanentIds,
    LethalSurvivor,
    Capacity,
}
impl std::fmt::Display for InvariantError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::CardConservation => "card conservation",
            Self::LifeBound => "life bound",
            Self::PermanentIds => "permanent ID uniqueness",
            Self::LethalSurvivor => "lethal survivor",
            Self::Capacity => "deck capacity bound",
        })
    }
}
impl std::error::Error for InvariantError {}
impl From<InvariantError> for String {
    fn from(error: InvariantError) -> Self {
        error.to_string()
    }
}
