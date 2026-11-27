//! Finite C-sets (presheaves on a finitely presented schema `C`) and their
//! isomorphisms, automorphism groups and canonical forms.
//!
//! Part of the category-theory layer in `category/`, built on the Caylex
//! engine in `crates/` (see `category/README.md` for the separation rules
//! and `category/docs/architecture.md` §2.1 for the reduction).
//!
//! ```
//! use caylex_cset::{Budget, CSetData, Path, Schema, ValidatedCSet};
//! use std::sync::Arc;
//!
//! // The schema of reflexive graphs: src ∘ refl = tgt ∘ refl = id.
//! let mut b = Schema::builder();
//! let (v, e) = (b.object("V"), b.object("E"));
//! let (src, tgt) = (b.morphism("src", e, v), b.morphism("tgt", e, v));
//! let refl = b.morphism("refl", v, e);
//! b.equation(Path::new(v, [refl, src]), Path::identity(v));
//! b.equation(Path::new(v, [refl, tgt]), Path::identity(v));
//! let schema = Arc::new(b.build()?);
//!
//! // Two vertices with their loops, and one edge 0 -> 1.
//! let data = CSetData {
//!     sizes: vec![2, 3],
//!     maps: vec![vec![0, 1, 0], vec![0, 1, 1], vec![0, 1]],
//!     attributes: vec![],
//! };
//! let x = ValidatedCSet::new(schema, data)?;
//! let analysis = x.analyze(&Budget::default())?;
//! assert_eq!(analysis.automorphisms.order().to_string(), "1");
//! # Ok::<(), caylex_cset::Error>(())
//! ```
mod analysis;
mod cset;
mod encode;
mod error;
mod schema;
mod value;

pub use analysis::{
    Analysis, Automorphisms, Budget, CSET_CANONICAL_CODE_VERSION, CanonicalForm, ElementMap,
};
pub use cset::{CSetData, ValidatedCSet};
pub use encode::ColorKey;
pub use error::{Error, Result, Side};
pub use schema::{AttrId, MorId, ObjId, Path, Schema, SchemaBuilder};
pub use value::{AttrType, AttrValue};
