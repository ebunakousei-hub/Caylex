//! Finite categories given by composition tables: validation of the
//! axioms, `Aut(C)`, canonical forms, certified isomorphisms, and skeletons
//! for deciding equivalence; and `BG` for permutation groups, with functors
//! out of it, without enumerating its morphisms ([`DeloopedGroup`]).
//!
//! Part of the category-theory layer in `category/`, built on the Caylex
//! engine in `crates/` (see `category/README.md` for the separation rules,
//! `category/docs/architecture.md` §2.2 for the reduction, and
//! `category/docs/performance-2026-11-27.md` for the choice of algorithms).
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
//!
//! // BS10 has 10! morphisms, never listed; its action on 0..10 is a
//! // functor BS10 -> Set whose automorphisms (the centralizer) are trivial.
//! use caylex_fincat::DeloopedGroup;
//! use caylex_permutation::Permutation;
//! let cycle = Permutation::new((1..10).chain([0]).collect())?;
//! let swap = Permutation::from_cycles(10, &[&[0, 1]])?;
//! let s10 = DeloopedGroup::new(10, vec![cycle, swap])?;
//! assert_eq!(s10.morphism_count().to_string(), "3628800");
//! let natural = s10.natural_action();
//! assert_eq!(natural.analyze(&Budget::default())?.automorphisms.order().to_string(), "1");
//! # Ok::<(), caylex_fincat::Error>(())
//! ```
mod analysis;
mod category;
mod copresheaf;
mod error;
pub mod families;
mod functor;
mod group;
pub mod partition;
mod refine;

pub use analysis::{
    FINCAT_CANONICAL_CODE_VERSION, FinCatAnalysis, FinCatAutomorphisms, FinCatCanonicalForm,
    FunctorMap, Skeleton,
};
pub use category::{FinCatData, ValidatedFinCat};
pub use caylex_search::{AutomorphismGroup, AutomorphismOptions};
pub use copresheaf::{Colimit, Copresheaf, Elements};
pub use error::{Error, Result};
pub use functor::{FinFunctor, FinTransformation};
pub use group::{DeloopedGroup, GSet, GroupFunctor};
