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
//! operation: `f ; g` on non-identity morphisms, read from the category's
//! own table ([`Composition`]).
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
use caylex_graph::{TernaryStructure, TripleSource};

const DOM: u32 = 0;
const COD: u32 = 1;
const COMPOSITION: u32 = 0;

pub(crate) fn encode(c: &ValidatedFinCat) -> Result<TernaryStructure<'_>> {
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
    Ok(TernaryStructure::new(
        initial_colors(c),
        &arcs,
        vec![Box::new(Composition::new(c))],
    )?)
}

/// The composition of non-identity morphisms as a source of triples, read
/// from the category's own table: rows are the rows of the table, columns
/// come from `arriving(dom g)`, and only the factorizations are indexed
/// (8 bytes per triple, against 24 for a stored `Operation`).
#[derive(Debug)]
struct Composition<'a> {
    category: &'a ValidatedFinCat,
    objects: u32,
    /// `factors[factor_start[h]..factor_start[h + 1]]`: the non-identity
    /// pairs `(f, g)` with `f ; g = h`.
    factor_start: Vec<usize>,
    factors: Vec<(u32, u32)>,
}
impl<'a> Composition<'a> {
    fn new(c: &'a ValidatedFinCat) -> Self {
        let m = c.morphism_count();
        let triples = |visit: &mut dyn FnMut(u32, u32, u32)| {
            for f in 0..m as u32 {
                if c.is_identity(f) {
                    continue;
                }
                for (&g, &h) in c.leaving(c.cod(f)).iter().zip(c.row_of(f)) {
                    if !c.is_identity(g) {
                        visit(f, g, h);
                    }
                }
            }
        };
        let mut factor_start = vec![0usize; m + 1];
        triples(&mut |_, _, h| factor_start[h as usize + 1] += 1);
        for h in 0..m {
            factor_start[h + 1] += factor_start[h];
        }
        let mut cursor = factor_start[..m].to_vec();
        let mut factors = vec![(0, 0); factor_start[m]];
        triples(&mut |f, g, h| {
            factors[cursor[h as usize]] = (f, g);
            cursor[h as usize] += 1;
        });
        Self {
            category: c,
            objects: c.object_count() as u32,
            factor_start,
            factors,
        }
    }
    /// The non-identity morphism at point `v`, if it is one.
    fn morphism(&self, v: u32) -> Option<u32> {
        let f = v.checked_sub(self.objects)?;
        (!self.category.is_identity(f)).then_some(f)
    }
}
impl TripleSource for Composition<'_> {
    fn points(&self) -> usize {
        self.objects as usize + self.category.morphism_count()
    }
    fn kind(&self) -> u32 {
        COMPOSITION
    }
    fn len(&self) -> usize {
        self.factors.len()
    }
    fn row(&self, x: u32, visit: &mut dyn FnMut(u32, u32)) {
        let (c, o) = (self.category, self.objects);
        if let Some(f) = self.morphism(x) {
            for (&g, &h) in c.leaving(c.cod(f)).iter().zip(c.row_of(f)) {
                if !c.is_identity(g) {
                    visit(o + g, o + h);
                }
            }
        }
    }
    fn column(&self, y: u32, visit: &mut dyn FnMut(u32, u32)) {
        let (c, o) = (self.category, self.objects);
        if let Some(g) = self.morphism(y) {
            for &f in c.arriving(c.dom(g)) {
                if !c.is_identity(f) {
                    visit(o + f, o + c.compose(f, g));
                }
            }
        }
    }
    fn factors(&self, z: u32, visit: &mut dyn FnMut(u32, u32)) {
        let o = self.objects;
        if let Some(h) = z.checked_sub(o) {
            let range = self.factor_start[h as usize]..self.factor_start[h as usize + 1];
            for &(f, g) in &self.factors[range] {
                visit(o + f, o + g);
            }
        }
    }
    fn get(&self, x: u32, y: u32) -> Option<u32> {
        let (f, g) = (self.morphism(x)?, self.morphism(y)?);
        self.category.then(f, g).map(|h| self.objects + h)
    }
    fn memory_bytes(&self) -> usize {
        self.factors.len() * size_of::<(u32, u32)>() + self.factor_start.len() * size_of::<usize>()
    }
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
