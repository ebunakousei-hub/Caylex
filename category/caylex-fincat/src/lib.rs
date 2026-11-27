//! Finite categories given by composition tables: validation of the
//! axioms, `Aut(C)`, canonical forms, certified isomorphisms, and skeletons
//! for deciding equivalence.
//!
//! Part of the category-theory layer in `category/`, built on the Caylex
//! engine in `crates/` (see `category/README.md` for the separation rules
//! and `category/docs/architecture.md` §2.2 for the reduction).
//!
//! ```
//! use caylex_cset::Budget;
//! use caylex_fincat::ValidatedFinCat;
//!
//! // The group C3 as a one-object category: Aut(BC3) = Aut(C3) has order 2.
//! let table: Vec<Vec<u32>> = (0..3).map(|a| (0..3).map(|b| (a + b) % 3).collect()).collect();
//! let bc3 = ValidatedFinCat::monoid(&table, 0)?;
//! assert_eq!(bc3.analyze(&Budget::default())?.automorphisms.order().to_string(), "2");
//!
//! // The chain 0 < 1 < 2 has no automorphism but the identity.
//! let chain = ValidatedFinCat::preorder(3, |a, b| a <= b)?;
//! assert_eq!(chain.analyze(&Budget::default())?.automorphisms.order().to_string(), "1");
//! # Ok::<(), caylex_fincat::Error>(())
//! ```
mod analysis;
mod category;
mod encode;
mod error;

pub use analysis::{
    FINCAT_CANONICAL_CODE_VERSION, FinCatAnalysis, FinCatAutomorphisms, FinCatCanonicalForm,
    FunctorMap, Skeleton,
};
pub use category::{FinCatData, ValidatedFinCat};
pub use error::{Error, Result};
