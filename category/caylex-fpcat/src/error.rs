//! Errors of the finitely presented layer. Errors of the layers below are
//! wrapped, never flattened into strings.
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Error {
    /// A presentation of a category has no attributes.
    Attributes,
    /// Knuth–Bendix completion reached `Limits::max_rules` or
    /// `Limits::max_length` without finishing (the system may be infinite).
    CompletionLimit {
        rules: usize,
    },
    /// Todd–Coxeter enumeration reached `Limits::max_elements` live
    /// elements without finishing (the result may be infinite).
    EnumerationLimit {
        elements: usize,
    },
    /// A rewriting system failed its confluence check: the two reductions
    /// of the overlap at `word` have different normal forms.
    NotConfluent {
        word: Vec<u32>,
    },
    /// The category (or a hom-set needed) is infinite.
    Infinite,
    /// More than the allowed number of morphisms or elements.
    TooLarge(usize),
    /// The image of generator `generator` has the wrong endpoints.
    FunctorEndpoints {
        generator: usize,
    },
    /// The images of the two sides of equation `equation` differ.
    FunctorEquation {
        equation: usize,
    },
    /// A path that does not compose, or a generator or object of another
    /// presentation.
    InvalidPath,
    /// Objects of different presentations, or C-sets over the wrong one.
    SchemaMismatch,
    /// A computed result failed its independent check (a bug, never an
    /// answer).
    CertificateRejected(&'static str),
    CSet(caylex_cset::Error),
    FinCat(caylex_fincat::Error),
    Engine(caylex_core::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Attributes => write!(f, "a presentation of a category has no attributes"),
            Self::CompletionLimit { rules } => {
                write!(f, "Knuth-Bendix completion stopped at {rules} rules")
            }
            Self::EnumerationLimit { elements } => {
                write!(
                    f,
                    "Todd-Coxeter enumeration stopped at {elements} live elements"
                )
            }
            Self::NotConfluent { word } => write!(f, "the overlap {word:?} is not joinable"),
            Self::Infinite => write!(f, "the category is infinite"),
            Self::TooLarge(n) => write!(f, "more than {n} morphisms or elements"),
            Self::FunctorEndpoints { generator } => {
                write!(
                    f,
                    "the image of generator {generator} has the wrong endpoints"
                )
            }
            Self::FunctorEquation { equation } => {
                write!(f, "equation {equation} is not preserved")
            }
            Self::InvalidPath => write!(f, "the path does not compose in this presentation"),
            Self::SchemaMismatch => write!(f, "the presentations do not match"),
            Self::CertificateRejected(what) => write!(f, "the computed {what} failed its check"),
            Self::CSet(e) => write!(f, "C-set: {e}"),
            Self::FinCat(e) => write!(f, "finite category: {e}"),
            Self::Engine(e) => write!(f, "engine: {e}"),
        }
    }
}
impl std::error::Error for Error {}
impl From<caylex_cset::Error> for Error {
    fn from(e: caylex_cset::Error) -> Self {
        Self::CSet(e)
    }
}
impl From<caylex_fincat::Error> for Error {
    /// Resource errors (time and memory limits) are the engine's whichever
    /// layer met them.
    fn from(e: caylex_fincat::Error) -> Self {
        match e {
            caylex_fincat::Error::Engine(e) => Self::Engine(e),
            e => Self::FinCat(e),
        }
    }
}
impl From<caylex_core::Error> for Error {
    fn from(e: caylex_core::Error) -> Self {
        Self::Engine(e)
    }
}

pub type Result<T> = std::result::Result<T, Error>;
