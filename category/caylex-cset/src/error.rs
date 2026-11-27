//! Errors of the C-set layer. Engine errors are wrapped, never flattened
//! into strings.
use std::fmt;

/// Which side of an equation a path is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// An identifier does not belong to the schema (it came from another one).
    UnknownId { kind: &'static str, index: usize },
    /// In an equation, the morphism at `position` does not start where the
    /// path has arrived.
    PathNotComposable {
        equation: usize,
        side: Side,
        position: usize,
    },
    /// The two sides of an equation start or end at different objects.
    EquationEndpoints { equation: usize },
    /// A C-set gives the wrong number of sets, maps or attribute columns.
    ShapeMismatch {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
    /// The map of `morphism` (or the column of `attribute`) has the wrong
    /// length for its domain.
    WrongLength {
        what: &'static str,
        index: usize,
        expected: usize,
        actual: usize,
    },
    /// `X(morphism)(element)` lies outside the codomain.
    ImageOutOfRange {
        morphism: usize,
        element: u32,
        image: u32,
        codomain_size: usize,
    },
    /// An attribute value has the wrong type, or is a NaN.
    InvalidValue { attribute: usize, element: u32 },
    /// The equation fails at `element` of its starting object.
    EquationFails { equation: usize, element: u32 },
    /// More elements than the `u32` point domain of the engine.
    TooManyElements(usize),
    /// Two C-sets over different schemas were compared.
    SchemaMismatch,
    /// A computed result failed its independent check (a bug, never an
    /// answer): the named certificate was rejected.
    CertificateRejected(&'static str),
    /// An error of the permutation-group and graph engine (including
    /// resource limits).
    Engine(caylex_core::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownId { kind, index } => write!(f, "{kind} {index} is not in the schema"),
            Self::PathNotComposable {
                equation,
                side,
                position,
            } => write!(
                f,
                "equation {equation}, {side:?} side: morphism {position} does not compose"
            ),
            Self::EquationEndpoints { equation } => {
                write!(f, "equation {equation}: the sides have different endpoints")
            }
            Self::ShapeMismatch {
                what,
                expected,
                actual,
            } => write!(f, "expected {expected} {what}, got {actual}"),
            Self::WrongLength {
                what,
                index,
                expected,
                actual,
            } => write!(f, "{what} {index} has length {actual}, expected {expected}"),
            Self::ImageOutOfRange {
                morphism,
                element,
                image,
                codomain_size,
            } => write!(
                f,
                "morphism {morphism} maps {element} to {image}, outside 0..{codomain_size}"
            ),
            Self::InvalidValue { attribute, element } => {
                write!(
                    f,
                    "attribute {attribute} of element {element}: wrong type or NaN"
                )
            }
            Self::EquationFails { equation, element } => {
                write!(f, "equation {equation} fails at element {element}")
            }
            Self::TooManyElements(n) => write!(f, "{n} elements exceed the u32 point domain"),
            Self::SchemaMismatch => write!(f, "the C-sets have different schemas"),
            Self::CertificateRejected(what) => write!(f, "the computed {what} failed its check"),
            Self::Engine(e) => write!(f, "engine: {e}"),
        }
    }
}
impl std::error::Error for Error {}
impl From<caylex_core::Error> for Error {
    fn from(e: caylex_core::Error) -> Self {
        Self::Engine(e)
    }
}

pub type Result<T> = std::result::Result<T, Error>;
