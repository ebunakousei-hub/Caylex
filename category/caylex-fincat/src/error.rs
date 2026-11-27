//! Errors of the finite-category layer. Engine errors are wrapped, never
//! flattened into strings.
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// A table has the wrong length.
    WrongLength {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
    /// An object or morphism index is out of range.
    OutOfRange {
        what: &'static str,
        index: usize,
        value: u32,
    },
    /// `identity[object]` is not an endomorphism of `object`.
    NotAnIdentity { object: u32 },
    /// `f ; g` is given although `cod f != dom g`, or missing although they
    /// compose.
    CompositionDomain { first: u32, second: u32 },
    /// `f ; g` does not go from `dom f` to `cod g`.
    CompositeEndpoints { first: u32, second: u32 },
    /// `id ; f != f` or `f ; id != f`.
    IdentityLaw { morphism: u32 },
    /// `(f ; g) ; h != f ; (g ; h)`.
    Associativity { first: u32, second: u32, third: u32 },
    /// More vertices in the encoding than the engine's `u32` points.
    TooLarge(usize),
    /// Generator images that do not extend to a homomorphism of groups
    /// (so to a functor out of `BG`).
    NotAHomomorphism,
    /// A permutation that is not an element of the group (a morphism of
    /// `BG`).
    NotAMorphism,
    /// Two `G`-sets of different generating tuples were compared.
    GroupMismatch,
    /// An error of the C-set layer.
    CSet(caylex_cset::Error),
    /// A computed result failed its independent check (a bug, never an
    /// answer).
    CertificateRejected(&'static str),
    /// An error of the permutation-group and graph engine (including
    /// resource limits).
    Engine(caylex_core::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongLength {
                what,
                expected,
                actual,
            } => write!(f, "{what} has length {actual}, expected {expected}"),
            Self::OutOfRange { what, index, value } => {
                write!(f, "{what}[{index}] = {value} is out of range")
            }
            Self::NotAnIdentity { object } => {
                write!(
                    f,
                    "the identity of object {object} is not an endomorphism of it"
                )
            }
            Self::CompositionDomain { first, second } => write!(
                f,
                "{first} ; {second} must be defined exactly when cod {first} = dom {second}"
            ),
            Self::CompositeEndpoints { first, second } => {
                write!(f, "{first} ; {second} has the wrong domain or codomain")
            }
            Self::IdentityLaw { morphism } => {
                write!(f, "an identity law fails for morphism {morphism}")
            }
            Self::Associativity {
                first,
                second,
                third,
            } => write!(f, "associativity fails for {first} ; {second} ; {third}"),
            Self::TooLarge(n) => write!(f, "the encoding needs {n} points, beyond u32"),
            Self::NotAHomomorphism => {
                write!(f, "the generator images do not extend to a homomorphism")
            }
            Self::NotAMorphism => write!(f, "the permutation is not in the group"),
            Self::GroupMismatch => write!(f, "the G-sets have different generators"),
            Self::CSet(e) => write!(f, "C-set: {e}"),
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

impl From<caylex_cset::Error> for Error {
    fn from(e: caylex_cset::Error) -> Self {
        match e {
            caylex_cset::Error::Engine(e) => Self::Engine(e),
            e => Self::CSet(e),
        }
    }
}

pub type Result<T> = std::result::Result<T, Error>;
