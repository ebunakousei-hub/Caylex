//! Finitely presented categories (possibly infinite): the word problem by
//! Knuth–Bendix completion with a checked confluence certificate, exact
//! hom-set cardinalities, Todd–Coxeter enumeration of finitely presented
//! `C`-sets, functors between presentations, and data migration of `C`-sets
//! (`Δ_F` and `Σ_F`).
//!
//! Part of the category-theory layer in `category/` (see
//! `category/README.md` and `category/docs/functors-2026-11-27.md`). A
//! presentation is a `caylex_cset::Schema` without attributes, so the
//! functors from a presented category to finite sets are exactly the
//! `ValidatedCSet`s over it.
//!
//! ```
//! use caylex_cset::{Path, Schema};
//! use caylex_fpcat::{HomSize, Limits, Presentation, Rewriting};
//! use std::sync::Arc;
//!
//! // The monoid ⟨a, b | ab = ba⟩ (one object): infinite, commutative.
//! let mut s = Schema::builder();
//! let x = s.object("x");
//! let (a, b) = (s.morphism("a", x, x), s.morphism("b", x, x));
//! s.equation(Path::new(x, [a, b]), Path::new(x, [b, a]));
//! let p = Arc::new(Presentation::new(Arc::new(s.build()?))?);
//! let r = Rewriting::complete(Arc::clone(&p), &Limits::default())?;
//! assert!(r.equal(&Path::new(x, [b, a, b]), &Path::new(x, [a, b, b]))?);
//! assert_eq!(r.hom_size(0, 0)?, HomSize::Infinite);
//! // Normal forms a^i b^j: (i + 1) of length i ≤ 2, so 1 + 2 + 3 = 6.
//! assert_eq!(r.morphisms(0, 0, 2, 100)?.len(), 6);
//! # Ok::<(), caylex_fpcat::Error>(())
//! ```
mod enumeration;
mod error;
mod functor;
mod presentation;
mod rewriting;

pub use enumeration::{Enumerated, Relation, enumerate};
pub use error::{Error, Result};
pub use functor::{PresentedFunctor, enumerate_category, representable};
pub use presentation::Presentation;
pub use rewriting::{HomSize, Rewriting, Rule};

/// Limits of completion and enumeration, which need not terminate on
/// infinite inputs.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub struct Limits {
    /// Rules a Knuth–Bendix completion may hold at once.
    pub max_rules: usize,
    /// Longest left side a completion may create.
    pub max_length: usize,
    /// Live elements a Todd–Coxeter enumeration may hold. Elements found
    /// equal to others are reclaimed by compaction once they outnumber the
    /// live ones, so at the start of each element's turn at most about
    /// twice this many are stored.
    pub max_elements: usize,
    /// A deadline for the whole call: a completion with its certificate,
    /// an enumeration, or every enumeration of `enumerate_category` and its
    /// composites.
    pub time_limit_ms: Option<u64>,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_rules: 10_000,
            max_length: 1_000,
            max_elements: 1 << 22,
            time_limit_ms: None,
        }
    }
}
impl Limits {
    #[must_use]
    pub fn with_max_rules(mut self, rules: usize) -> Self {
        self.max_rules = rules;
        self
    }
    #[must_use]
    pub fn with_max_length(mut self, length: usize) -> Self {
        self.max_length = length;
        self
    }
    #[must_use]
    pub fn with_max_elements(mut self, elements: usize) -> Self {
        self.max_elements = elements;
        self
    }
    #[must_use]
    pub fn with_time_limit_ms(mut self, ms: u64) -> Self {
        self.time_limit_ms = Some(ms);
        self
    }
    pub(crate) fn resources(&self) -> caylex_core::ResourceLimits {
        caylex_core::ResourceLimits {
            time_limit_ms: self.time_limit_ms,
            memory_limit_bytes: None,
        }
    }
}
