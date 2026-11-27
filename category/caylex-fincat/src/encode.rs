//! The encoding of a finite category as a vertex- and arc-coloured digraph
//! (category/docs/architecture.md §2.2).
//!
//! - **Vertices.** Objects (colour `OBJECT`), then morphisms (`IDENTITY`
//!   for identities, `MORPHISM` otherwise), then one vertex `t` (colour
//!   `TRIPLE`) for every pair `(f, g)` of composable non-identity morphisms.
//! - **Arcs.** `f -> dom f` (`DOM`) and `f -> cod f` (`COD`) for every
//!   morphism; `t -> f` (`FIRST`), `t -> g` (`SECOND`) and `t -> f ; g`
//!   (`RESULT`) for every triple vertex.
//!
//! **Correctness.** Let `φ` preserve colours and arcs, `σ` its action on
//! objects and `τ` on morphisms. Every morphism has exactly one `DOM` and
//! one `COD` arc, so `dom τf = σ dom f` and `cod τf = σ cod f`. Every triple
//! vertex has exactly one arc of each role, and there is one triple vertex
//! per pair, so `φ` maps the vertex of `(f, g)` to that of `(τf, τg)` and
//! `τ(f ; g) = τf ; τg` for non-identity `f`, `g`. `τ` maps identities to
//! identities (colour `IDENTITY`) and preserves domains, so `τ id_c` is the
//! identity of `σc`; then the pairs left out of the triples, which involve
//! an identity, are preserved too (`τ(id ; f) = τf = id ; τf`). So `(σ, τ)`
//! is an isomorphism of categories. Conversely an isomorphism of categories
//! maps identities to identities and non-identity pairs to non-identity
//! pairs, so it extends to the triples. A colour- and arc-preserving `φ` is
//! determined by `(σ, τ)`, as every triple vertex is determined by its
//! `FIRST` and `SECOND` arcs. Hence the automorphism group of the digraph is
//! `Aut(C)`, and the digraph's canonical code is a complete invariant.
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use caylex_graph::ColoredDigraph;

pub(crate) const OBJECT: u32 = 0;
pub(crate) const IDENTITY: u32 = 1;
pub(crate) const MORPHISM: u32 = 2;
pub(crate) const TRIPLE: u32 = 3;
pub(crate) const DOM: u32 = 0;
pub(crate) const COD: u32 = 1;
pub(crate) const FIRST: u32 = 2;
pub(crate) const SECOND: u32 = 3;
pub(crate) const RESULT: u32 = 4;

pub(crate) fn encode(category: &ValidatedFinCat) -> Result<ColoredDigraph> {
    let (objects, m) = (category.object_count(), category.morphism_count());
    let morphism = |f: u32| (objects + f as usize) as u32;
    let mut colors = vec![OBJECT; objects];
    colors.extend((0..m as u32).map(|f| {
        if category.is_identity(f) {
            IDENTITY
        } else {
            MORPHISM
        }
    }));
    let mut arcs = Vec::new();
    for f in 0..m as u32 {
        arcs.push((morphism(f), category.dom(f), DOM));
        arcs.push((morphism(f), category.cod(f), COD));
    }
    for f in (0..m as u32).filter(|&f| !category.is_identity(f)) {
        for &g in category.leaving(category.cod(f)) {
            if category.is_identity(g) {
                continue;
            }
            let t = colors.len();
            if t > u32::MAX as usize {
                return Err(Error::TooLarge(t));
            }
            colors.push(TRIPLE);
            let h = category.then(f, g).expect("composable");
            arcs.push((t as u32, morphism(f), FIRST));
            arcs.push((t as u32, morphism(g), SECOND));
            arcs.push((t as u32, morphism(h), RESULT));
        }
    }
    Ok(ColoredDigraph::new(colors, &arcs)?)
}
