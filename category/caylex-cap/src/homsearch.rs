//! Homomorphism search between `C`-sets with constraints (Catlab's
//! `homomorphism`, `homomorphisms`, `is_homomorphic` with `monic`, `epic`,
//! `iso` and `initial`, from my knowledge of it): the natural maps `X ⇒ Y`
//! that are injective, surjective or bijective at every object, and extend
//! a given partial assignment; the first one, all of them up to a limit, or
//! whether one exists. It is the matching step of rewriting
//! ([`crate::rewriting`]).
//!
//! **The problem.** A natural map `h: X ⇒ Y` assigns to each element `(c,
//! x)` of `X` (`x ∈ X(c)`) a value `h_c(x) ∈ Y(c)`, such that `h_d(X(f) x) =
//! Y(f)(h_c x)` for every generator `f: c → d` of `C`. The equations for
//! the generators suffice. Every morphism is an identity or a composite of
//! generators ([`caylex_fincat::ValidatedFinCat::generating_set`]). At an
//! identity the equation holds, as `X` and `Y` send identities to
//! identities. If it holds for `f: c → d` and `g: d → e`, it holds for `f ;
//! g`: `h_e(X(f ; g) x) = h_e(X(g)(X(f) x)) = Y(g)(h_d(X(f) x)) =
//! Y(g)(Y(f)(h_c x)) = Y(f ; g)(h_c x)`, by the functoriality of `X` and
//! `Y` (in diagrammatic order, `X(f ; g) = X(g) ∘ X(f)`).
//!
//! **The search** is a depth-first search over the elements (with an
//! explicit stack, so its depth is not limited by the thread's stack): the
//! search of `caylex_fincat::families`, which the limits and the hom-sets
//! of `C`-sets share, here in a breadth-first order of the elements and
//! with the constraints below as its pruning.
//!
//! - *Order.* The elements are visited in a breadth-first order of the
//!   undirected graph of the arcs `(c, x) → (d, X(f) x)` (one arc per
//!   generator `f` and element `x`), each connected component from its
//!   least element, so each element after the first of its component is
//!   adjacent to an earlier one.
//! - *Propagation.* Assigning a value `v` to `(c, x)` forces the values
//!   along the outgoing arcs (`h_d(X(f) x) = Y(f)(v)`), and every arc whose
//!   ends are both assigned is checked when the second end is.
//! - *Branching.* The search branches on the first unassigned element `(c,
//!   x)` in the order and tries its values in increasing order. An earlier
//!   element joined to it by an arc into `(c, x)` would have forced its
//!   value, so its assigned neighbours are at the ends of its outgoing
//!   arcs. Each such arc `(c, x) → (d, X(f) x)`, with `h_d(X(f) x) = w`
//!   assigned, restricts the value to the preimage `Y(f)⁻¹(w)`. The search
//!   tries the values of the smallest such preimage (all of `Y(c)` if
//!   there is none), in increasing order. The values it skips are values
//!   whose assignment fails (on that arc), so the solutions and their order
//!   are those of trying every value of `Y(c)`.
//! - *Constraints.* They prune as soon as they can; each pruning condition
//!   is necessary for a solution, so pruning drops only branches without
//!   solutions and changes neither the solutions nor their order:
//!   - `monic`: a value is taken at most once at each object; there is no
//!     injective map unless `|X(c)| ≤ |Y(c)|` everywhere; and `x ∈ X(d)`
//!     only goes to values `v ∈ Y(d)` with `|X(f)⁻¹(x)| ≤ |Y(f)⁻¹(v)|` for
//!     every generator `f` into `d`, since `h_c` maps `X(f)⁻¹(x)` into
//!     `Y(f)⁻¹(h_d x)` (`X(f) x' = x` gives `Y(f)(h_c x') = h_d x`), and
//!     injectively;
//!   - `epic`: at each object, the elements still unassigned must be at
//!     least as many as the values not yet taken (each unassigned element
//!     takes one value, so this is necessary for surjectivity; with no
//!     element left it is surjectivity itself), and the complete
//!     assignment is checked to be surjective; there is no surjective map
//!     unless `|X(c)| ≥ |Y(c)|` everywhere;
//!   - `iso`, or `monic` and `epic`: both, and then `|X(f)⁻¹(x)| =
//!     |Y(f)⁻¹(v)|` (the inverse of a bijective natural map is natural, so
//!     the inequality holds both ways);
//!   - `initial`: the given values are assigned (and propagated) first and
//!     kept.
//!
//! **Correctness.** A returned assignment satisfies every arc equation
//! (each arc is checked once both ends are assigned) and the constraints
//! (checked again on the result), so it is a natural map satisfying them.
//! Conversely, let `h` be such a natural map. On the branch that agrees
//! with `h` so far, the value `h_c(x)` at the next branching element is
//! among the candidates (it satisfies the arc equations), and assigning it
//! succeeds: the forced values are those of `h`, and the constraints'
//! conditions are necessary. So the search finds `h`. Two solutions part
//! at a branching element, where they take different values, so each is
//! found once, and the solutions come in increasing lexicographic order of
//! `(h_c(x))` with the elements in the search order. That order is not the
//! one of [`crate::FiniteHomSets::morphisms`] (the elements in their
//! natural order); the two list the same set.
//!
//! Every found map is built by [`NaturalMap::new`], which checks naturality
//! again, and its constraints are checked again before it is returned.
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use caylex_fincat::ValidatedFinCat;
use caylex_fincat::families::{ArcMaps, Problem, Prune, Search};
use std::sync::Arc;

/// The constraints of a homomorphism search (all off by default).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SearchOptions {
    /// Injective at every object.
    pub monic: bool,
    /// Surjective at every object.
    pub epic: bool,
    /// Bijective at every object (an isomorphism).
    pub iso: bool,
    /// Prescribed values `(c, x, y)`: `h_c(x) = y`.
    pub initial: Vec<(u32, u32, u32)>,
}

impl SearchOptions {
    /// Injective at every object.
    pub fn monic() -> Self {
        Self {
            monic: true,
            ..Self::default()
        }
    }
    /// Surjective at every object.
    pub fn epic() -> Self {
        Self {
            epic: true,
            ..Self::default()
        }
    }
    /// Bijective at every object.
    pub fn iso() -> Self {
        Self {
            iso: true,
            ..Self::default()
        }
    }
    /// The same constraints with `h_c(x) = y` prescribed too.
    pub fn with_initial(mut self, c: u32, x: u32, y: u32) -> Self {
        self.initial.push((c, x, y));
        self
    }
}

/// A unary constraint on the values of a search, `allowed(c, x, v)`:
/// whether `h_c(x) = v` may be part of a solution. It must be a necessary
/// condition for the solutions wanted; the search drops every assignment
/// that violates it, wherever it is made (by branching, propagation or the
/// initial values).
pub(crate) type Allowed<'a> = &'a dyn Fn(u32, u32, u32) -> bool;

/// The preimage counts `|X(f)⁻¹(x)|` of a `C`-set, for every element `x ∈
/// X(d)` and every generator `f` into `d` (in the order of the generating
/// set). Shared by the `monic` pruning here and the dangling condition of
/// [`crate::rewriting::matches`].
pub(crate) struct PreimageCounts {
    /// The number of generators into each object.
    into: Vec<usize>,
    /// `counts[d][x · k + j]` for the `j`-th of the `k` generators into `d`.
    counts: Vec<Vec<u32>>,
}

impl PreimageCounts {
    pub(crate) fn new(category: &ValidatedFinCat, x: &CSet) -> Self {
        let objects = category.object_count();
        let mut into = vec![0usize; objects];
        for &s in category.generating_set() {
            into[category.cod(s) as usize] += 1;
        }
        let mut counts: Vec<Vec<u32>> = (0..objects)
            .map(|d| vec![0; x.size(d as u32) * into[d]])
            .collect();
        let mut slot = vec![0usize; objects];
        for &s in category.generating_set() {
            let d = category.cod(s) as usize;
            let (j, k) = (slot[d], into[d]);
            slot[d] += 1;
            for &y in x.map(s) {
                counts[d][y as usize * k + j] += 1;
            }
        }
        Self { into, counts }
    }
    /// The counts of `x ∈ X(d)`, one per generator into `d`.
    #[inline]
    pub(crate) fn of(&self, d: usize, x: usize) -> &[u32] {
        let k = self.into[d];
        &self.counts[d][x * k..(x + 1) * k]
    }
}

/// The constraints of one search ([`Prune`] for the search of
/// `caylex_fincat::families`; see the module documentation).
struct Constraints<'a> {
    /// The object of each variable; a variable is `offsets[c] + x` for the
    /// element `x ∈ X(c)`.
    object: Vec<u32>,
    offsets: Vec<usize>,
    monic: bool,
    epic: bool,
    /// For `monic`: the preimage counts of `X` and of `Y`.
    degrees: Option<(PreimageCounts, PreimageCounts)>,
    /// For `monic`/`epic`: how many variables take each value, per object.
    taken: Vec<Vec<u32>>,
    /// Unassigned variables per object, and values not yet taken.
    unassigned: Vec<usize>,
    untaken: Vec<usize>,
    allowed: Option<Allowed<'a>>,
}

impl Constraints<'_> {
    /// For `monic`: whether `v ∈ Y(a)` is not taken yet and has at least
    /// as many preimages as `x ∈ X(a)` under each generator into `a` (as
    /// many, if `epic` too); see the module documentation.
    #[inline]
    fn fits(&self, a: usize, x: usize, v: u32) -> bool {
        if self.taken[a][v as usize] > 0 {
            return false;
        }
        let Some((in_x, in_y)) = &self.degrees else {
            return true;
        };
        let (arcs, preimages) = (in_x.of(a, x), in_y.of(a, v as usize));
        if self.epic {
            arcs == preimages
        } else {
            arcs.iter()
                .zip(preimages)
                .all(|(&arcs, &preimages)| arcs <= preimages)
        }
    }
}

impl Prune for Constraints<'_> {
    #[inline]
    fn admits(&mut self, var: usize, v: u32) -> bool {
        if !self.monic && self.allowed.is_none() {
            return true;
        }
        let a = self.object[var] as usize;
        let x = var - self.offsets[a];
        if self.monic && !self.fits(a, x, v) {
            return false;
        }
        match self.allowed {
            Some(allowed) => allowed(a as u32, x as u32, v),
            None => true,
        }
    }
    #[inline]
    fn assigned(&mut self, var: usize, v: u32) -> bool {
        let a = self.object[var] as usize;
        if self.monic || self.epic {
            let taken = &mut self.taken[a][v as usize];
            if *taken == 0 {
                self.untaken[a] -= 1;
            }
            *taken += 1;
        }
        self.unassigned[a] -= 1;
        !(self.epic && self.unassigned[a] < self.untaken[a])
    }
    #[inline]
    fn unassigned(&mut self, var: usize, v: u32) {
        let a = self.object[var] as usize;
        if self.monic || self.epic {
            let taken = &mut self.taken[a][v as usize];
            *taken -= 1;
            if *taken == 0 {
                self.untaken[a] += 1;
            }
        }
        self.unassigned[a] += 1;
    }
    fn complete(&self) -> bool {
        !self.epic || self.untaken.iter().all(|&u| u == 0)
    }
}

/// Checks that `x` and `y` are `C`-sets of the category and the options
/// fit them.
fn prepare(c: &Copresheaves, x: &CSet, y: &CSet, options: &SearchOptions) -> Result<()> {
    c.check(x)?;
    c.check(y)?;
    let objects = c.category().object_count();
    for (index, &(a, e, v)) in options.initial.iter().enumerate() {
        if a as usize >= objects || e as usize >= x.size(a) || v as usize >= y.size(a) {
            return Err(Error::OutOfRange {
                what: "initial value of a homomorphism search",
                index,
            });
        }
    }
    Ok(())
}

/// Calls `found` on each natural map `x ⇒ y` satisfying `options` (and
/// `allowed`, if given), in the search order, until it returns `false`.
fn search(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    allowed: Option<Allowed<'_>>,
    found: &mut dyn FnMut(NaturalMap) -> Result<bool>,
) -> Result<()> {
    prepare(c, x, y, options)?;
    let monic = options.monic || options.iso;
    let epic = options.epic || options.iso;
    let category = &**c.category();
    let objects = category.object_count();
    // Counting: no injection into a smaller set, no surjection onto a
    // larger one.
    if (0..objects as u32)
        .any(|a| (monic && x.size(a) > y.size(a)) || (epic && x.size(a) < y.size(a)))
    {
        return Ok(());
    }
    let mut offsets = Vec::with_capacity(objects + 1);
    let mut object = Vec::new();
    for a in 0..objects {
        offsets.push(object.len());
        object.extend(std::iter::repeat_n(a as u32, x.size(a as u32)));
    }
    offsets.push(object.len());
    let generators = category.generating_set();
    // The arcs `(c, x) → (d, X(f) x)` with the maps `Y(f)`, in the order of
    // the generators, then of the elements.
    let arcs = generators.iter().enumerate().flat_map(|(i, &s)| {
        let (from, to) = (
            offsets[category.dom(s) as usize],
            offsets[category.cod(s) as usize],
        );
        x.map(s)
            .iter()
            .enumerate()
            .map(move |(e, &t)| (from + e, to + t as usize, i as u32))
    });
    let maps = ArcMaps::new(
        generators
            .iter()
            .map(|&s| (y.map(s), y.size(category.cod(s)))),
    );
    let sizes = object.iter().map(|&a| y.size(a)).collect();
    let problem = Problem::new(sizes, &maps, arcs);
    let range_sizes: Vec<usize> = (0..objects as u32).map(|a| y.size(a)).collect();
    let taken = range_sizes
        .iter()
        .map(|&m| {
            if monic || epic {
                vec![0; m]
            } else {
                Vec::new()
            }
        })
        .collect();
    let constraints = Constraints {
        unassigned: (0..objects as u32).map(|a| x.size(a)).collect(),
        untaken: range_sizes,
        object,
        offsets: offsets.clone(),
        monic,
        epic,
        degrees: monic.then(|| {
            (
                PreimageCounts::new(category, x),
                PreimageCounts::new(category, y),
            )
        }),
        taken,
        allowed,
    };
    let mut s = Search::new(&problem, problem.breadth_first_order(), constraints);
    for &(a, e, v) in &options.initial {
        if !s.assign(offsets[a as usize] + e as usize, v) {
            return Ok(());
        }
    }
    s.try_run(|values| {
        let components = offsets
            .windows(2)
            .map(|w| values[w[0]..w[1]].to_vec())
            .collect();
        let map = NaturalMap::new(Arc::clone(x), Arc::clone(y), components)?;
        if !satisfies(&map, monic, epic, options) {
            return Err(Error::UniversalPropertyFails(
                "a found homomorphism violates its constraints",
            ));
        }
        found(map)
    })
}

/// Whether a natural map satisfies the constraints (checked again on each
/// result).
fn satisfies(map: &NaturalMap, monic: bool, epic: bool, options: &SearchOptions) -> bool {
    let components = map.components();
    let range = map.range();
    let mut seen = Vec::new();
    let mut count = |a: usize| {
        seen.clear();
        seen.resize(range.size(a as u32), false);
        let mut distinct = 0;
        for &v in &components[a] {
            distinct += usize::from(!std::mem::replace(&mut seen[v as usize], true));
        }
        distinct
    };
    (0..components.len()).all(|a| {
        (!monic && !epic) || {
            let distinct = count(a);
            (!monic || distinct == components[a].len())
                && (!epic || distinct == range.size(a as u32))
        }
    }) && options
        .initial
        .iter()
        .all(|&(a, e, v)| components[a as usize][e as usize] == v)
}

/// The first natural map `x ⇒ y` satisfying `options` (in the search
/// order), or `None`.
pub fn homomorphism(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
) -> Result<Option<NaturalMap>> {
    first(c, x, y, options, None)
}

/// The first natural map `x ⇒ y` satisfying `options` and `allowed`, in
/// the search order, or `None`.
pub(crate) fn first(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    allowed: Option<Allowed<'_>>,
) -> Result<Option<NaturalMap>> {
    let mut out = None;
    search(c, x, y, options, allowed, &mut |map| {
        out = Some(map);
        Ok(false)
    })?;
    Ok(out)
}

/// Every natural map `x ⇒ y` satisfying `options`, in the search order;
/// [`Error::LimitExceeded`] if there are more than `limit`.
pub fn homomorphisms(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    collect(c, x, y, options, None, limit)
}

/// Every natural map `x ⇒ y` satisfying `options` and `allowed`, in the
/// search order; [`Error::LimitExceeded`] if there are more than `limit`.
pub(crate) fn collect(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    allowed: Option<Allowed<'_>>,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    let mut out = Vec::new();
    let mut overflow = false;
    search(c, x, y, options, allowed, &mut |map| {
        if out.len() == limit {
            overflow = true;
            return Ok(false);
        }
        out.push(map);
        Ok(true)
    })?;
    if overflow {
        return Err(Error::LimitExceeded { limit });
    }
    Ok(out)
}

/// Whether some natural map `x ⇒ y` satisfies `options`.
pub fn is_homomorphic(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
) -> Result<bool> {
    Ok(homomorphism(c, x, y, options)?.is_some())
}

/// An isomorphism `x ≅ y`, or `None` (the search with `iso`).
pub fn isomorphism(c: &Copresheaves, x: &CSet, y: &CSet) -> Result<Option<NaturalMap>> {
    homomorphism(c, x, y, &SearchOptions::iso())
}
