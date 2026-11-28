//! Errors of the CAP-style layer.
use std::fmt;

/// An error of a categorical operation. Every operation checks its input
/// (composability, shapes, the commutativity a universal morphism needs)
/// and reports a violation instead of computing a meaningless answer.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// `f ; g` with `range(f) ≠ source(g)`.
    NotComposable,
    /// Morphisms that should share source and range do not; also a
    /// morphism that should be an endomorphism (parallel to the identity of
    /// its source: the argument of a trace, a matrix to invert) and is not.
    NotParallel,
    /// Morphisms that should share their range (or source) do not, or a
    /// morphism does not have the ends an operation requires.
    NotADiagram,
    /// Test morphisms do not form a cone (or cocone) over the diagram, so
    /// no universal morphism is defined.
    NotACone,
    /// A list has the wrong length (`what`).
    WrongLength {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
    /// An index out of range (`what`).
    OutOfRange { what: &'static str, index: usize },
    /// A value that is not a well-defined object or morphism.
    NotWellDefined(&'static str),
    /// The morphism has no inverse.
    NotInvertible,
    /// The morphism is not a monomorphism (where one is required).
    NotMonomorphism,
    /// No lift (or colift) exists.
    NoLift,
    /// A result would not fit (a set with more than `2^32` elements).
    TooLarge,
    /// More than `limit` results would be enumerated.
    LimitExceeded { limit: usize },
    /// An exact computation leaves the range of its integers (`what`): the
    /// numerators and denominators of cyclotomic numbers are `i128`.
    Overflow(&'static str),
    /// The universal object does not exist in this category, or the
    /// category lacks the structure (`what`) an operation needs: the
    /// braiding or the pivotal structure of a [`crate::FusionCategory`]
    /// that has none.
    DoesNotExist(&'static str),
    /// A checked universal property fails (`what`): a bug in a
    /// construction, never an answer.
    UniversalPropertyFails(&'static str),
    /// A category axiom fails (`what`).
    AxiomFails(&'static str),
    /// Objects or morphisms of different categories were combined.
    CategoryMismatch,
    /// An error of the finite-category layer.
    FinCat(caylex_fincat::Error),
    /// An error of the permutation-group engine (for [`crate::GSets`]).
    Engine(caylex_core::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotComposable => write!(f, "the morphisms are not composable"),
            Self::NotParallel => write!(f, "the morphisms are not parallel"),
            Self::NotADiagram => write!(f, "the morphisms do not form the diagram"),
            Self::NotACone => write!(f, "the test morphisms do not form a cone"),
            Self::WrongLength {
                what,
                expected,
                actual,
            } => write!(f, "{what}: expected {expected}, got {actual}"),
            Self::OutOfRange { what, index } => write!(f, "{what}: index {index} out of range"),
            Self::NotWellDefined(what) => write!(f, "not a well-defined {what}"),
            Self::NotInvertible => write!(f, "the morphism is not invertible"),
            Self::NotMonomorphism => write!(f, "the morphism is not a monomorphism"),
            Self::NoLift => write!(f, "no lift exists"),
            Self::TooLarge => write!(f, "the result would have more than 2^32 elements"),
            Self::LimitExceeded { limit } => write!(f, "more than {limit} results"),
            Self::Overflow(what) => write!(f, "integer overflow in exact arithmetic: {what}"),
            Self::DoesNotExist(what) => write!(f, "the {what} does not exist"),
            Self::UniversalPropertyFails(what) => write!(f, "the universal property fails: {what}"),
            Self::AxiomFails(what) => write!(f, "a category axiom fails: {what}"),
            Self::CategoryMismatch => write!(f, "objects of different categories"),
            Self::FinCat(e) => write!(f, "{e}"),
            Self::Engine(e) => write!(f, "engine: {e}"),
        }
    }
}

impl std::error::Error for Error {}

impl Error {
    /// An error of the finite-category layer, its
    /// [`caylex_fincat::Error::LimitExceeded`] read as this layer's
    /// [`Error::LimitExceeded`] (the limit is the caller's).
    pub(crate) fn from_fincat_limit(e: caylex_fincat::Error) -> Self {
        match e {
            caylex_fincat::Error::LimitExceeded { limit, .. } => Self::LimitExceeded { limit },
            e => Self::FinCat(e),
        }
    }
}

impl From<caylex_fincat::Error> for Error {
    fn from(e: caylex_fincat::Error) -> Self {
        Self::FinCat(e)
    }
}

impl From<caylex_core::Error> for Error {
    fn from(e: caylex_core::Error) -> Self {
        Self::Engine(e)
    }
}

pub type Result<T> = std::result::Result<T, Error>;
