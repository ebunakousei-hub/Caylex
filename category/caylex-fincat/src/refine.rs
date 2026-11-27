//! The encoding of a finite category for the engine's ternary-structure
//! refiner (`caylex_graph::TernaryStructure`, category/docs/architecture.md
//! §2.2).
//!
//! **Points.** Objects `0..o`, then morphisms (`f` at `o + f`). `Aut(C)`
//! acts faithfully on them, so the group is found on this degree. Until
//! canonical-code version 1 the search ran on a digraph with an extra vertex
//! for every composable pair of non-identity morphisms (see
//! `category/docs/performance-2026-11-27.md`).
//!
//! **Structure.** The colour of a point is the rank, among the values that
//! occur, of an isomorphism invariant: for an object its out-degree,
//! in-degree and `|End(c)|`; for a morphism `f: a -> b`, whether it is an
//! identity, `|C(a, b)|`, whether it is invertible, and for an endomorphism
//! the index and period of its powers (`f^(i+p) = f^i`, `i ≥ 1` and `p ≥ 1`
//! least). Arcs `f -> dom f` (colour `DOM`) and `f -> cod f` (`COD`). One
//! operation: `f ; g` on non-identity morphisms.
//!
//! **Correctness.** A bijection of points preserving colours, arcs and the
//! operation maps objects to objects (colour), identities to identities
//! (colour) with the right objects (arcs), preserves domains and codomains,
//! and preserves every composite of non-identity morphisms; composites with
//! an identity are preserved by the identity laws. So it is an isomorphism
//! of categories, and conversely every isomorphism preserves all of these
//! (the colours are invariants). The structure's code describes all of it,
//! so equal codes mean isomorphic categories whatever the colours, which
//! only guide the search.
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use caylex_graph::{Operation, TernaryStructure};

const DOM: u32 = 0;
const COD: u32 = 1;
const COMPOSITION: u32 = 0;

pub(crate) fn encode(c: &ValidatedFinCat) -> Result<TernaryStructure> {
    let (o, m) = (c.object_count(), c.morphism_count());
    if o + m > u32::MAX as usize / 2 {
        return Err(Error::TooLarge(o + m));
    }
    let point = |f: u32| o as u32 + f;
    let mut arcs = Vec::with_capacity(2 * m);
    for f in 0..m as u32 {
        arcs.push((point(f), c.dom(f), DOM));
        arcs.push((point(f), c.cod(f), COD));
    }
    let composition = Operation::from_rows(o + m, COMPOSITION, |v, row| {
        let Some(f) = (v as usize).checked_sub(o).map(|f| f as u32) else {
            return;
        };
        if c.is_identity(f) {
            return;
        }
        for (&g, &h) in c.leaving(c.cod(f)).iter().zip(c.row_of(f)) {
            if !c.is_identity(g) {
                row.push((point(g), point(h)));
            }
        }
    })?;
    Ok(TernaryStructure::new(
        initial_colors(c),
        &arcs,
        vec![composition],
    )?)
}

/// Ranks of the isomorphism invariants of the module documentation.
fn initial_colors(c: &ValidatedFinCat) -> Vec<u32> {
    let (o, m) = (c.object_count(), c.morphism_count());
    let mut keys: Vec<[u64; 5]> = Vec::with_capacity(o + m);
    for a in 0..o as u32 {
        let endomorphisms = c.leaving(a).iter().filter(|&&f| c.cod(f) == a).count();
        keys.push([
            0,
            c.leaving(a).len() as u64,
            c.arriving(a).len() as u64,
            endomorphisms as u64,
            0,
        ]);
    }
    // |C(a, b)| for every morphism, one object `a` at a time.
    let mut hom = vec![0u64; m];
    let mut count = vec![0u64; o];
    for a in 0..o as u32 {
        for &f in c.leaving(a) {
            count[c.cod(f) as usize] += 1;
        }
        for &f in c.leaving(a) {
            hom[f as usize] = count[c.cod(f) as usize];
        }
        for &f in c.leaving(a) {
            count[c.cod(f) as usize] = 0;
        }
    }
    // Powers of endomorphisms: `seen[x] = (f, k)` when `x = f^k`. The walk
    // from `f` costs its index plus period, at most `|End(a)| + 1`.
    let mut seen = vec![(u32::MAX, 0u64); m];
    for f in 0..m as u32 {
        let (a, b) = (c.dom(f), c.cod(f));
        let invertible = c.leaving(b).iter().zip(c.row_of(f)).any(|(&g, &h)| {
            c.cod(g) == a && h == c.identity(a) && c.compose(g, f) == c.identity(b)
        });
        let (mut index, mut period) = (0, 0);
        if a == b {
            let (mut x, mut k) = (f, 1u64);
            loop {
                seen[x as usize] = (f, k);
                x = c.compose(x, f);
                k += 1;
                if seen[x as usize].0 == f {
                    index = seen[x as usize].1;
                    period = k - index;
                    break;
                }
            }
        }
        keys.push([
            1 + u64::from(!c.is_identity(f)),
            hom[f as usize],
            u64::from(invertible),
            index,
            period,
        ]);
    }
    let mut palette = keys.clone();
    palette.sort_unstable();
    palette.dedup();
    keys.iter()
        .map(|k| palette.binary_search(k).expect("a key of the palette") as u32)
        .collect()
}
