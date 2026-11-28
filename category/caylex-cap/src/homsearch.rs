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
//!   assigned, restricts the value to the preimage `Y(f)⁻¹(w)`, and a loop
//!   (`X(f) x = x`, for an endomorphism `f`) restricts it to the fixed
//!   points of `Y(f)`. The search tries the values of the smallest such
//!   list (all of `Y(c)` if there is none), in increasing order. The values
//!   it skips are values whose assignment fails (on that arc), so the
//!   solutions and their order are those of trying every value of `Y(c)`.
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
//!
//! **Symmetry reduction** ([`homomorphisms_up_to`]; architecture.md §7-4:
//! the orbit representatives of the action of `Aut` on the solutions, the
//! least in lexicographic order as for `canonical_tuple`). The group `G` is
//! `Aut(X)` acting by `α · h = α⁻¹ ; h`, `Aut(Y)` acting by `β · h = h ;
//! β`, or their product, each restricted to the automorphisms fixing the
//! elements named in `initial` (of `X`, and of `Y`) pointwise. Write `h <
//! h'` for the lexicographic order of the values `(h(π_1), …, h(π_n))` in
//! the search order `π` ([`search_order`]), values compared as numbers
//! (each `π_k` has its object, kept by every automorphism, so only values
//! in one set are compared).
//!
//! 1. *The group keeps the solutions.* Composing with automorphisms keeps
//!    natural maps natural, injective maps injective and surjective maps
//!    surjective at every object, and with `α(x) = x`, `β(y) = y` the
//!    value `h(x) = y` is kept: `(α⁻¹ ; h ; β)(x) = β(h(x)) = y`. So each
//!    orbit of a solution consists of solutions, and has a least member.
//! 2. *The least member is the first one found.* [`homomorphisms`] lists
//!    the solutions in increasing order (above), so the first member of an
//!    orbit in that list is its least member. The representatives are the
//!    subsequence of that list keeping the first member of each orbit.
//! 3. *Pruning by `Aut(Y)`.* For `H ≤ Aut(Y)` (acting on values), `h` is
//!    the least of its `H`-orbit if and only if, for every `k`, `h(π_k)` is
//!    the least point of its orbit under the stabilizer `H_k` of the values
//!    `h(π_1), …, h(π_{k−1})`. If `β · h < h` for some `β ∈ H`, let `k` be
//!    the first position where they differ: `β` fixes the earlier values,
//!    so `β ∈ H_k`, and `β(h(π_k)) < h(π_k)`. Conversely, if `β ∈ H_k` has
//!    `β(h(π_k)) < h(π_k)`, then `β · h < h`. The condition at position `k`
//!    depends on the values at positions up to `k` only, so the search
//!    checks it as soon as positions `1..k` are all assigned, and drops the
//!    branch when it fails: a necessary condition for being least under `G
//!    ≥ H` (a least member of a `G`-orbit is least in its `H`-orbit), and
//!    monotone (more assignments do not change it), as the search of
//!    `caylex_fincat::families` requires. With `G = Aut(Y)` it is also
//!    sufficient, so nothing more is checked. The stabilizers `H_k` are
//!    computed once per group met and shared across the branches (a
//!    stabilizer of values is determined by the points it fixes; the proof
//!    is at `LevelCache`).
//! 4. *`Aut(X)` by orbit keys* (when the acting subgroup `A` of `Aut(X)` has
//!    more than 1024 elements). A found map is kept if and only if no member
//!    of its orbit was kept before, which by 2 keeps exactly the least
//!    members. Orbit membership is decided by a complete invariant: the
//!    canonical form of the `C`-set `Z_h` that puts `X`, `Y` and `h`
//!    together (`symmetry`, module documentation: `Z_h ≅ Z_h'` if and only
//!    if `h' ∈ G · h`). Before computing it, a map with `h ∘ a < h` for a
//!    generator `a` of `A` (or its inverse) is dropped: it is not least, so
//!    its orbit's least member came before it. When `A` is trivial, its
//!    orbits are points and the product's orbits are those of the range
//!    group, decided by 3: nothing more is checked.
//! 5. *`Aut(X)` element by element* (when `|A| ≤ 1024`). The `G`-orbit of
//!    `h` is `{β ∘ h ∘ α}`, so its least member is `min_{α ∈ A} min_H(h ∘
//!    α)`, with `min_H(t)` the least member of `H · t` (`H` the acting
//!    subgroup of `Aut(Y)`, trivial if the range does not act). So a found
//!    map, which is the least of its `H`-orbit by 3, is the least of its
//!    `G`-orbit if and only if `min_H(h ∘ α) ≥ h` for every `α ∈ A`, and
//!    that is what is tested: with `H` trivial, `h ∘ α` against `h`; with
//!    `H`, `min_H(h ∘ α)` built greedily position by position from the
//!    stabilizers `H_k` of 3 while it agrees with `h` (the proof is at
//!    `precedes_up_to_range`). The maps kept are the least members, the
//!    same as by 4, in the same order; no canonical form is computed, and
//!    the maps dropped are not even built.
//!
//! So [`homomorphisms_up_to`] returns, in increasing order, one solution per
//! orbit, the least. Under `Aut(Y)` alone, or a small `Aut(X)`, it does not
//! compute canonical forms; under a large `Aut(X)`, one per solution that
//! passes the generator test. (The unit tests compare 4 and 5 on graphs
//! with many automorphisms; `tests/review_search.rs` checks both against
//! orbits listed by brute force.)
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::symmetry::{OrbitKeys, automorphisms};
use caylex_bsgs::PermutationGroup;
pub use caylex_cset::Budget;
use caylex_fincat::ValidatedFinCat;
use caylex_fincat::families::{ArcMaps, Problem, Prune, Search};
use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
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

/// Which values the marked elements of `X` may share
/// ([`crate::rewriting`]: the identification conditions of its semantics).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sharing {
    /// No other element takes the value of a marked element (DPO:
    /// identification).
    Alone,
    /// A marked and an unmarked element never take one value (SqPO: the
    /// match has no conflict).
    Apart,
}

/// A constraint on the sharing of values: `marked[c][x]` marks `x ∈ X(c)`.
/// Both kinds are necessary conditions checked on each assignment against
/// the values taken so far, so they are monotone.
pub(crate) struct Separation {
    pub(crate) marked: Vec<Vec<bool>>,
    pub(crate) sharing: Sharing,
}

/// The optional parts of a search beyond [`SearchOptions`].
#[derive(Default)]
pub(crate) struct Hooks<'a> {
    pub(crate) allowed: Option<Allowed<'a>>,
    pub(crate) separation: Option<Separation>,
    /// A subgroup of `Aut(Y)` for the symmetry reduction. The pruning keeps
    /// the least member of each orbit only if the group keeps the set of
    /// solutions (module documentation, *Symmetry reduction*, 1), which
    /// `allowed` and `separation` need not do: only
    /// [`homomorphisms_up_to`] sets it, and without them.
    pub(crate) range: Option<PermutationGroup>,
}

/// The state of a [`Separation`] in a search: the marks by variable, and
/// how many marked and unmarked variables take each value, per object.
struct SharingState {
    marked: Vec<bool>,
    sharing: Sharing,
    by_marked: Vec<Vec<u32>>,
    by_unmarked: Vec<Vec<u32>>,
}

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
    /// The global number of the first element of `Y(c)` (object by object).
    offsets_y: Vec<usize>,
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
    sharing: Option<SharingState>,
    /// The symmetry reduction by the automorphisms of the range, if asked.
    range_least: Option<RangeLeast>,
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
        if !self.monic && self.allowed.is_none() && self.sharing.is_none() {
            return true;
        }
        let a = self.object[var] as usize;
        let x = var - self.offsets[a];
        if self.monic && !self.fits(a, x, v) {
            return false;
        }
        if let Some(state) = &self.sharing {
            let (by_marked, by_unmarked) = (
                state.by_marked[a][v as usize],
                state.by_unmarked[a][v as usize],
            );
            let alone = match (state.marked[var], state.sharing) {
                (true, Sharing::Alone) => by_marked + by_unmarked == 0,
                (true, Sharing::Apart) => by_unmarked == 0,
                (false, _) => by_marked == 0,
            };
            if !alone {
                return false;
            }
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
        if let Some(state) = &mut self.sharing {
            let counts = if state.marked[var] {
                &mut state.by_marked
            } else {
                &mut state.by_unmarked
            };
            counts[a][v as usize] += 1;
        }
        if self.epic && self.unassigned[a] < self.untaken[a] {
            return false;
        }
        match &mut self.range_least {
            Some(least) => least.assigned(self.offsets_y[a] + v as usize, var),
            None => true,
        }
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
        if let Some(state) = &mut self.sharing {
            let counts = if state.marked[var] {
                &mut state.by_marked
            } else {
                &mut state.by_unmarked
            };
            counts[a][v as usize] -= 1;
        }
        if let Some(least) = &mut self.range_least {
            least.unassigned(var);
        }
    }
    fn complete(&self) -> bool {
        !self.epic || self.untaken.iter().all(|&u| u == 0)
    }
}

/// A level of [`RangeLeast`]: a subgroup of the acting group `H` (the
/// stabilizer of the values at the positions before it), or `None` once it
/// is trivial, and its number in the [`LevelCache`] (`usize::MAX` outside
/// it).
struct Level {
    orbits: Option<Orbits>,
    id: usize,
}

/// A non-trivial level: its group, the least point of the orbit of each
/// point, whether each point is fixed (its orbit is that point), and a
/// Schreier forest of the orbits, built on first use.
struct Orbits {
    group: PermutationGroup,
    least: Vec<u32>,
    alone: Vec<bool>,
    forest: OnceCell<Forest>,
}

impl Level {
    fn of(group: PermutationGroup) -> Self {
        if group.is_trivial() {
            return Self {
                orbits: None,
                id: usize::MAX,
            };
        }
        let degree = group.degree();
        let (mut least, mut alone) = (vec![0u32; degree], vec![false; degree]);
        for orbit in group.orbits() {
            for &p in &orbit {
                least[p as usize] = orbit[0];
                alone[p as usize] = orbit.len() == 1;
            }
        }
        Self {
            orbits: Some(Orbits {
                group,
                least,
                alone,
                forest: OnceCell::new(),
            }),
            id: usize::MAX,
        }
    }
    /// The least point of the orbit of `p`.
    #[inline]
    fn least(&self, p: u32) -> u32 {
        match &self.orbits {
            None => p,
            Some(orbits) => orbits.least[p as usize],
        }
    }
    /// The image of `z` under `w_p`, an element of the level that maps `p`
    /// to the least point of its orbit (the same element for every `z`).
    fn to_least(&self, p: u32, z: u32) -> u32 {
        match &self.orbits {
            None => z,
            Some(orbits) => orbits
                .forest
                .get_or_init(|| Forest::new(&orbits.group, &orbits.least))
                .apply(p, z),
        }
    }
    /// The points the level fixes, as a bit set over `0..degree`.
    fn fixed_points(&self, degree: usize) -> Vec<u64> {
        let mut bits = vec![0u64; degree.div_ceil(64)];
        for p in 0..degree {
            let fixed = self.orbits.as_ref().is_none_or(|o| o.alone[p]);
            if fixed {
                bits[p / 64] |= 1 << (p % 64);
            }
        }
        bits
    }
}

/// A Schreier forest of the orbits of a group: each orbit is a tree rooted
/// at its least point, `parent[y] = x` with `y = s(x)` for the generator
/// `s` whose inverse is `inverses[step[y]]` (a root is its own parent).
struct Forest {
    parent: Vec<u32>,
    step: Vec<u32>,
    inverses: Vec<Vec<u32>>,
}

impl Forest {
    /// Breadth-first from the least point of each orbit along the
    /// generators: the orbit of a point of a finite group is what its
    /// generators reach from it, so every point is reached.
    fn new(group: &PermutationGroup, least: &[u32]) -> Self {
        let n = least.len();
        let generators: Vec<&[u32]> = group.generators().map(|g| g.images()).collect();
        let inverses = generators
            .iter()
            .map(|g| {
                let mut inverse = vec![0u32; n];
                for (x, &y) in g.iter().enumerate() {
                    inverse[y as usize] = x as u32;
                }
                inverse
            })
            .collect();
        let (mut parent, mut step) = (vec![u32::MAX; n], vec![u32::MAX; n]);
        let mut queue: Vec<u32> = (0..n as u32).filter(|&p| least[p as usize] == p).collect();
        for &root in &queue {
            parent[root as usize] = root;
        }
        let mut at = 0;
        while at < queue.len() {
            let x = queue[at];
            at += 1;
            for (i, g) in generators.iter().enumerate() {
                let y = g[x as usize];
                if parent[y as usize] == u32::MAX {
                    parent[y as usize] = x;
                    step[y as usize] = i as u32;
                    queue.push(y);
                }
            }
        }
        debug_assert_eq!(queue.len(), n, "the forest reaches every point");
        Self {
            parent,
            step,
            inverses,
        }
    }
    /// `w_p(z)` for `w_p = s_d⁻¹ ∘ … ∘ s_1⁻¹`, where `p = s_1(x_1)`, `x_1 =
    /// s_2(x_2)`, …, `x_{d−1} = s_d(root)` is the path of `p` to its root:
    /// `w_p` is in the group and maps `p` to the root.
    fn apply(&self, mut p: u32, mut z: u32) -> u32 {
        while self.parent[p as usize] != p {
            z = self.inverses[self.step[p as usize] as usize][z as usize];
            p = self.parent[p as usize];
        }
        z
    }
}

/// The levels [`RangeLeast`] has met, shared across the branches of the
/// search (module documentation, *Symmetry reduction*, 3).
///
/// **Why sharing keeps the answers.** Let `K = Stab_H(S)` be the level of a
/// set `S` of values and `F ⊇ S` the points `K` fixes. Then `K ⊆ Stab_H(F)`
/// (it fixes `F`) and `Stab_H(F) ⊆ Stab_H(S) = K` (as `S ⊆ F`), so `K =
/// Stab_H(F)`: a level is determined by its fixed points, and two levels
/// with the same fixed points are the same group, with the same orbits.
/// The stabilizer of `g` in it is `Stab_H(F ∪ {g})`, determined by the
/// level and `g`. So a level taken from the cache has the orbits (`least`,
/// `alone`) that the level computed afresh would have, and every check
/// answers as it would without the cache. The cache only saves the calls to
/// `point_stabilizer` and the orbit computations.
#[derive(Default)]
struct LevelCache {
    /// The levels, by their fixed points.
    by_fixed: HashMap<Vec<u64>, Rc<Level>>,
    /// `(id of a level, g)` → the level of the stabilizer of `g` in it.
    children: HashMap<(usize, u32), Rc<Level>>,
}

impl LevelCache {
    /// At most this many levels are kept (more are computed, not kept).
    const LEVELS: usize = 1 << 10;
    /// At most this many children are remembered.
    const CHILDREN: usize = 1 << 16;

    /// The level `level` (if it is new, numbered and kept while there is
    /// room), or the one already kept with the same fixed points.
    fn intern(&mut self, mut level: Level, degree: usize) -> Rc<Level> {
        let fixed = level.fixed_points(degree);
        if let Some(known) = self.by_fixed.get(&fixed) {
            return Rc::clone(known);
        }
        if self.by_fixed.len() >= Self::LEVELS {
            return Rc::new(level);
        }
        level.id = self.by_fixed.len();
        let level = Rc::new(level);
        self.by_fixed.insert(fixed, Rc::clone(&level));
        level
    }
    /// The level of the stabilizer of `g` in the non-trivial `level`.
    fn child(&mut self, level: &Level, g: u32, degree: usize) -> Result<Rc<Level>> {
        let key = (level.id, g);
        if level.id != usize::MAX
            && let Some(child) = self.children.get(&key)
        {
            return Ok(Rc::clone(child));
        }
        let orbits = level.orbits.as_ref().expect("a non-trivial level");
        let child = self.intern(Level::of(orbits.group.point_stabilizer(g)?), degree);
        if level.id != usize::MAX && self.children.len() < Self::CHILDREN {
            self.children.insert(key, Rc::clone(&child));
        }
        Ok(child)
    }
}

/// The levels of [`RangeLeast`] for the positions checked so far, shared
/// with the caller of the search (the test of `Aut(X)` in
/// [`homomorphisms_up_to`] reads them for each solution found).
type Levels = Rc<RefCell<Vec<Rc<Level>>>>;

/// The pruning by the automorphisms of the range (see the module
/// documentation, *Symmetry reduction*): the values at the positions
/// `0..checked` of the search order are assigned, and each is the least
/// point of its orbit under the stabilizer of the values before it,
/// `levels[k]` being that stabilizer for position `k`.
struct RangeLeast {
    order: Vec<usize>,
    position: Vec<usize>,
    /// The global value of each variable (`u32::MAX` if unassigned).
    value: Vec<u32>,
    checked: usize,
    levels: Levels,
    cache: LevelCache,
    degree: usize,
    error: Option<Error>,
}

impl RangeLeast {
    fn new(order: Vec<usize>, group: PermutationGroup) -> Self {
        let mut position = vec![0; order.len()];
        for (k, &var) in order.iter().enumerate() {
            position[var] = k;
        }
        let degree = group.degree();
        let mut cache = LevelCache::default();
        let top = cache.intern(Level::of(group), degree);
        Self {
            value: vec![u32::MAX; order.len()],
            position,
            order,
            checked: 0,
            levels: Rc::new(RefCell::new(vec![top])),
            cache,
            degree,
            error: None,
        }
    }
    /// Records `var = global` and checks the positions that became a
    /// prefix; `false` if one of them is not the least of its orbit (or the
    /// engine failed, recorded in `error`).
    fn assigned(&mut self, global: usize, var: usize) -> bool {
        self.value[var] = global as u32;
        if self.error.is_some() {
            return false;
        }
        let mut levels = self.levels.borrow_mut();
        while self.checked < self.order.len() {
            let g = self.value[self.order[self.checked]];
            if g == u32::MAX {
                break;
            }
            let top = Rc::clone(levels.last().expect("a level per checked position"));
            let next = match &top.orbits {
                None => top,
                Some(orbits) => {
                    if orbits.least[g as usize] != g {
                        return false;
                    }
                    if orbits.alone[g as usize] {
                        top
                    } else {
                        match self.cache.child(&top, g, self.degree) {
                            Ok(child) => child,
                            Err(e) => {
                                self.error = Some(e);
                                return false;
                            }
                        }
                    }
                }
            };
            levels.push(next);
            self.checked += 1;
        }
        true
    }
    fn unassigned(&mut self, var: usize) {
        self.value[var] = u32::MAX;
        let k = self.position[var];
        if k < self.checked {
            self.checked = k;
            self.levels.borrow_mut().truncate(k + 1);
        }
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

/// The arcs `(c, x) → (d, X(f) x)` of the elements of `x` (numbered
/// `offsets[c] + x`), labelled by the position of `f` in the generating
/// set, in the order of the generators, then of the elements.
fn element_arcs<'a>(
    category: &'a ValidatedFinCat,
    x: &'a CSet,
    offsets: &'a [usize],
) -> impl Iterator<Item = (usize, usize, u32)> + Clone + 'a {
    let generators = category.generating_set();
    generators.iter().enumerate().flat_map(move |(i, &s)| {
        let (from, to) = (
            offsets[category.dom(s) as usize],
            offsets[category.cod(s) as usize],
        );
        x.map(s)
            .iter()
            .enumerate()
            .map(move |(e, &t)| (from + e, to + t as usize, i as u32))
    })
}

/// The first element of each object of `x` in the numbering of the
/// variables (object by object), and the total, as `offsets[objects]`.
fn element_offsets(x: &CSet, objects: usize) -> Vec<usize> {
    let mut offsets = Vec::with_capacity(objects + 1);
    let mut total = 0;
    for a in 0..objects {
        offsets.push(total);
        total += x.size(a as u32);
    }
    offsets.push(total);
    offsets
}

/// What [`search`] passes to its caller with each natural map: the values
/// of the variables (`offsets[c] + x` for `x ∈ X(c)`) and the search order.
struct Found<'s> {
    values: &'s [u32],
    /// With a range group: the levels of [`RangeLeast`] for this map (`k`
    /// the stabilizer of its values at the positions before `k`).
    levels: Option<&'s [Rc<Level>]>,
    /// What does not change from one map to the next.
    at: &'s Context<'s>,
}

/// The parts of a [`Found`] that are the same for every map of a search.
struct Context<'s> {
    x: &'s CSet,
    y: &'s CSet,
    options: &'s SearchOptions,
    monic: bool,
    epic: bool,
    /// The first variable of each object (`offsets[objects]` the total).
    offsets: Vec<usize>,
    order: Vec<usize>,
    /// The object of each variable, and the global number of the first
    /// element of each `Y(c)` (the global value of `var` is
    /// `offsets_y[object[var]] + values[var]`).
    object: Vec<u32>,
    offsets_y: Vec<usize>,
}

impl Found<'_> {
    /// Builds the natural map, checking naturality ([`NaturalMap::new`]) and
    /// the constraints ([`satisfies`]) again: called for every map returned
    /// (a map the caller drops is not built).
    fn map(&self) -> Result<NaturalMap> {
        let at = self.at;
        let components = components(&at.offsets, self.values);
        let map = NaturalMap::new(Arc::clone(at.x), Arc::clone(at.y), components)?;
        if !satisfies(&map, at.monic, at.epic, at.options) {
            return Err(Error::UniversalPropertyFails(
                "a found homomorphism violates its constraints",
            ));
        }
        Ok(map)
    }
}

/// Calls `found` on each natural map `x ⇒ y` satisfying `options` (and the
/// hooks: `allowed` and `separation`, if given), in the search order, until
/// it returns `false`. With `range`, a subgroup of `Aut(y)` (on the
/// elements of `y` numbered object by object), only the maps that are the
/// least of their orbit under it, in the search order, are found (see the
/// module documentation).
fn search(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    hooks: Hooks<'_>,
    found: &mut dyn FnMut(Found<'_>) -> Result<bool>,
) -> Result<()> {
    let Hooks {
        allowed,
        separation,
        range,
    } = hooks;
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
    let arcs = element_arcs(category, x, &offsets);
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
    let order = problem.breadth_first_order();
    let offsets_y: Vec<usize> = range_sizes
        .iter()
        .scan(0, |start, &m| {
            let here = *start;
            *start += m;
            Some(here)
        })
        .collect();
    let range_least = range.map(|group| RangeLeast::new(order.clone(), group));
    let levels = range_least.as_ref().map(|least| Rc::clone(&least.levels));
    let at = Context {
        x,
        y,
        options,
        monic,
        epic,
        offsets: offsets.clone(),
        order: order.clone(),
        object: object.clone(),
        offsets_y: offsets_y.clone(),
    };
    let constraints = Constraints {
        unassigned: (0..objects as u32).map(|a| x.size(a)).collect(),
        untaken: range_sizes,
        object,
        offsets: offsets.clone(),
        offsets_y,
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
        sharing: separation.map(|separation| SharingState {
            marked: separation.marked.concat(),
            sharing: separation.sharing,
            by_marked: (0..objects as u32).map(|a| vec![0; y.size(a)]).collect(),
            by_unmarked: (0..objects as u32).map(|a| vec![0; y.size(a)]).collect(),
        }),
        range_least,
    };
    let mut s = Search::new(&problem, order.clone(), constraints);
    let mut ran = Ok(());
    if options
        .initial
        .iter()
        .all(|&(a, e, v)| s.assign(offsets[a as usize] + e as usize, v))
    {
        ran = s.try_run(|values| {
            let levels = levels.as_ref().map(|levels| levels.borrow());
            found(Found {
                values,
                levels: levels.as_deref().map(Vec::as_slice),
                at: &at,
            })
        });
    }
    if let Some(e) = s.prune().range_least.as_ref().and_then(|l| l.error.clone()) {
        return Err(e);
    }
    ran
}

/// The components of the natural map with the values `values` of the
/// variables (numbered from `offsets[c]` at each object `c`).
fn components(offsets: &[usize], values: &[u32]) -> Vec<Vec<u32>> {
    offsets
        .windows(2)
        .map(|w| values[w[0]..w[1]].to_vec())
        .collect()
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
    first(c, x, y, options, Hooks::default())
}

/// The first natural map `x ⇒ y` satisfying `options` and the hooks, in
/// the search order, or `None`.
pub(crate) fn first(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    hooks: Hooks<'_>,
) -> Result<Option<NaturalMap>> {
    let mut out = None;
    search(c, x, y, options, hooks, &mut |found| {
        out = Some(found.map()?);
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
    collect(c, x, y, options, Hooks::default(), limit)
}

/// Every natural map `x ⇒ y` satisfying `options` and the hooks, in the
/// search order; [`Error::LimitExceeded`] if there are more than `limit`.
pub(crate) fn collect(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    hooks: Hooks<'_>,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    let mut out = Vec::new();
    let mut overflow = false;
    search(c, x, y, options, hooks, &mut |found| {
        if out.len() == limit {
            overflow = true;
            return Ok(false);
        }
        out.push(found.map()?);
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

/// The order in which the search visits the elements of `x` (see the module
/// documentation, *Order*), as pairs `(c, x)` with `x ∈ X(c)`: the
/// solutions of [`homomorphisms`] come in increasing lexicographic order of
/// their values listed in this order, and the representatives of
/// [`homomorphisms_up_to`] are the least of their orbits in it. It depends
/// on `x` only. [`Error::CategoryMismatch`] unless `x` is a `C`-set of `c`.
pub fn search_order(c: &Copresheaves, x: &CSet) -> Result<Vec<(u32, u32)>> {
    c.check(x)?;
    let category = &**c.category();
    let objects = category.object_count();
    let offsets = element_offsets(x, objects);
    let maps = ArcMaps::new(
        category
            .generating_set()
            .iter()
            .map(|&s| (x.map(s), x.size(category.cod(s)))),
    );
    let sizes = (0..objects)
        .flat_map(|a| std::iter::repeat_n(x.size(a as u32), x.size(a as u32)))
        .collect();
    let problem = Problem::new(sizes, &maps, element_arcs(category, x, &offsets));
    let object_of = |var: usize| offsets.partition_point(|&start| start <= var) - 1;
    Ok(problem
        .breadth_first_order()
        .into_iter()
        .map(|var| {
            let a = object_of(var);
            (a as u32, (var - offsets[a]) as u32)
        })
        .collect())
}

/// Which automorphisms act on the natural maps `h: X ⇒ Y` in
/// [`homomorphisms_up_to`] (see the module documentation, *Symmetry
/// reduction*).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Symmetry {
    /// `Aut(X)`, by `α · h = α⁻¹ ; h` (renaming the elements of `X`).
    Domain,
    /// `Aut(Y)`, by `β · h = h ; β`.
    Range,
    /// `Aut(X) × Aut(Y)`, by `(α, β) · h = α⁻¹ ; h ; β`.
    Both,
}

/// Whether `h ∘ a` (the map `x ↦ h(a(x))`, for a permutation `a` of the
/// elements of `X`, given by its images) precedes `h` in the lexicographic
/// order of the values in the search order, comparing from position
/// `start` on (before it, `a` fixes the positions, so `h ∘ a` and `h`
/// agree there).
fn precedes(values: &[u32], order: &[usize], a: &[u32], start: usize) -> bool {
    for &var in &order[start..] {
        let (moved, here) = (values[a[var] as usize], values[var]);
        if moved != here {
            return moved < here;
        }
    }
    false
}

/// Whether the least member of the `H`-orbit of `h ∘ a` precedes `h`, for an
/// `h` that passed [`RangeLeast`] (`levels` its levels: `levels[k]` is the
/// stabilizer in `H` of the values of `h` at the positions before `k`).
///
/// **Proof.** For `t = h ∘ a`, the least member of `H · t` is found greedily
/// (module documentation, *Symmetry reduction*, 5): with `K_1 = H` and `γ_0
/// = 1`, its value at position `k` is the least point `q_k` of the
/// `K_k`-orbit of `z_k = γ_{k−1}(t(π_k))`, where `K_{k+1}` is the
/// stabilizer of `q_k` in `K_k` and `γ_k = w ∘ γ_{k−1}` for any `w ∈ K_k`
/// with `w(z_k) = q_k`. (The members of `H · t` with the values `q_1, …,
/// q_{k−1}` at the first positions are `K_k ∘ γ_{k−1} · t`; the least value
/// at position `k` among them is `q_k`, reached exactly by `K_{k+1} ∘ γ_k`.)
/// While `q_j = h(π_j)` for `j < k`, `K_k` is the stabilizer of the values
/// of `h` before `k`, which is `levels[k]`; so the comparison with `h` reads
/// only these levels, and stops at the first position where `q_k ≠ h(π_k)`.
/// The element `w` is the one of the level's Schreier forest. Before
/// position `start`, `a` fixes the positions, so `z_k = h(π_k)`, which is
/// the least point of its orbit under `levels[k]` (`h` passed
/// [`RangeLeast`]): `q_k = h(π_k)` and `γ_k = 1` there, and the comparison
/// starts at `start`.
fn precedes_up_to_range(found: &Found<'_>, levels: &[Rc<Level>], a: &[u32], start: usize) -> bool {
    let global = |var: usize| {
        (found.at.offsets_y[found.at.object[var] as usize] + found.values[var] as usize) as u32
    };
    // `γ` as the steps `(k, z_k)`: apply `w_{z_k}` of level `k`, in order.
    let mut steps: Vec<(usize, u32)> = Vec::new();
    for (k, &var) in found.at.order.iter().enumerate().skip(start) {
        // `a` keeps objects, so `a(var)` is an element of the object of
        // `var`, and its global value is one of `Y` there.
        let mut z = global(a[var] as usize);
        for &(j, p) in &steps {
            z = levels[j].to_least(p, z);
        }
        let (least, here) = (levels[k].least(z), global(var));
        if least != here {
            return least < here;
        }
        if least != z {
            steps.push((k, z));
        }
    }
    false
}

/// How [`homomorphisms_up_to`] tells whether a solution is the least of its
/// orbit under the acting subgroup `A` of `Aut(X)` (with the range group
/// `H`, if it acts; module documentation, *Symmetry reduction*, 4 and 5).
enum DomainTest {
    /// Every element of `A` but the identity, as images on the elements of
    /// `X` (for a small `A`), each with the first position of the search
    /// order that it moves (filled at the first solution, when the order is
    /// known): a solution is kept iff none of them, followed by the least
    /// member of the `H`-orbit, gives a smaller map.
    Elements(Vec<Vec<u32>>, Vec<usize>),
    /// For a large `A`: its generators and their inverses (a solution that
    /// one of them makes smaller is dropped), and the orbit keys (a solution
    /// is kept iff no member of its orbit was).
    Keys(Vec<Vec<u32>>, OrbitKeys),
}

impl DomainTest {
    /// The test for `A` acting on `x` ([`Self::Elements`] if `|A|` is at
    /// most `bound`).
    fn new(
        group: &PermutationGroup,
        bound: usize,
        keys: impl FnOnce() -> Result<OrbitKeys>,
    ) -> Result<Self> {
        if let Some(elements) = group.elements(bound)? {
            let elements = elements
                .into_iter()
                .filter(|a| !a.is_identity())
                .map(|a| a.images().to_vec())
                .collect();
            return Ok(Self::Elements(elements, Vec::new()));
        }
        let mut generators: Vec<Vec<u32>> =
            group.generators().map(|a| a.images().to_vec()).collect();
        generators.extend(group.generators().map(|a| a.inverse().images().to_vec()));
        Ok(Self::Keys(generators, keys()?))
    }
    /// The largest `|A|` tested element by element: each solution then
    /// costs at most `|A|` comparisons (most stop at the first positions),
    /// against one canonical form of `Z_h` per solution with keys. Measured
    /// (`examples/search_review_bench.rs`, instructions): with `|A| = 720`
    /// the elements cost a third of the keys, with `|A| = 5040` one and a
    /// half to three times as much. The choice changes no answer.
    const ELEMENTS: usize = 1 << 10;
}

/// One natural map `x ⇒ y` satisfying `options` from each orbit of the
/// automorphisms named by `symmetry` (restricted to those fixing, pointwise,
/// the elements of `x` and of `y` named in `options.initial`): the least
/// member of the orbit in the order of [`search_order`], which is the first
/// member of the orbit in the list of [`homomorphisms`]; so the result is the
/// subsequence of that list keeping the first member of each orbit (see the
/// module documentation). [`Error::LimitExceeded`] if there are more than
/// `limit` orbits; the automorphism groups and the orbit keys (needed only
/// when the acting subgroup of `Aut(x)` has more than 1024 elements) are
/// computed within `budget`, whose errors are returned.
pub fn homomorphisms_up_to(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    symmetry: Symmetry,
    budget: &Budget,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    up_to(
        c,
        x,
        y,
        options,
        (symmetry, budget, limit),
        DomainTest::ELEMENTS,
    )
}

/// [`homomorphisms_up_to`], testing `Aut(X)` element by element when it has
/// at most `elements` elements, by orbit keys otherwise (the two tests give
/// the same answers; the unit tests compare them).
fn up_to(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    (symmetry, budget, limit): (Symmetry, &Budget, usize),
    elements: usize,
) -> Result<Vec<NaturalMap>> {
    prepare(c, x, y, options)?;
    let category = &**c.category();
    let objects = category.object_count();
    let marks = |z: &CSet| -> Vec<Vec<bool>> {
        (0..objects)
            .map(|a| vec![false; z.size(a as u32)])
            .collect()
    };
    let (mut fixed_x, mut fixed_y) = (marks(x), marks(y));
    for &(a, e, v) in &options.initial {
        fixed_x[a as usize][e as usize] = true;
        fixed_y[a as usize][v as usize] = true;
    }
    let globals = |z: &CSet, fixed: &[Vec<bool>]| -> Vec<u32> {
        let offsets = element_offsets(z, objects);
        fixed
            .iter()
            .enumerate()
            .flat_map(|(a, f)| {
                let start = offsets[a];
                f.iter()
                    .enumerate()
                    .filter(|&(_, &f)| f)
                    .map(move |(i, _)| (start + i) as u32)
            })
            .collect()
    };
    let acts_on_range = matches!(symmetry, Symmetry::Range | Symmetry::Both);
    let acts_on_domain = matches!(symmetry, Symmetry::Domain | Symmetry::Both);
    let aut_y = if acts_on_range {
        Some(automorphisms(category, y, budget)?)
    } else {
        None
    };
    let range = match &aut_y {
        Some(group) => Some(group.pointwise_stabilizer(&globals(y, &fixed_y))?),
        None => None,
    };
    let domain_group = if acts_on_domain {
        // `Aut(X)` once when `X = Y` (endomorphisms up to both sides).
        let aut_x = match aut_y {
            Some(group) if x == y => group,
            _ => automorphisms(category, x, budget)?,
        };
        let group = aut_x.pointwise_stabilizer(&globals(x, &fixed_x))?;
        // A trivial group has one-point orbits: the orbits of the product
        // are those of the range group, which the pruning already decides.
        (!group.is_trivial()).then_some(group)
    } else {
        None
    };
    let mut domain = match domain_group {
        Some(group) => Some(DomainTest::new(&group, elements, || {
            // Without the range acting, every element of `Y` is fixed.
            if !acts_on_range {
                for f in &mut fixed_y {
                    f.fill(true);
                }
            }
            OrbitKeys::new(category, x, y, &fixed_x, &fixed_y, budget)
        })?),
        None => None,
    };
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    let mut overflow = false;
    let hooks = Hooks {
        range,
        ..Hooks::default()
    };
    search(c, x, y, options, hooks, &mut |found| {
        match &mut domain {
            None => {}
            Some(DomainTest::Elements(elements, starts)) => {
                if starts.is_empty() {
                    // The elements that fix the longest prefix first: they
                    // are few (a stabilizer of many points), cheap (the
                    // comparison starts late) and catch the local
                    // reorderings that make most maps not least. The order
                    // of the tests changes no answer.
                    let start = |a: &[u32]| {
                        found
                            .at
                            .order
                            .iter()
                            .position(|&var| a[var] as usize != var)
                            .expect("an element other than the identity moves a point")
                    };
                    elements.sort_by_cached_key(|a| std::cmp::Reverse(start(a)));
                    *starts = elements.iter().map(|a| start(a)).collect();
                }
                // Not the least of its orbit (module documentation, 5).
                let smaller = match found.levels {
                    None => elements
                        .iter()
                        .zip(starts.iter())
                        .any(|(a, &start)| precedes(found.values, &found.at.order, a, start)),
                    Some(levels) => elements
                        .iter()
                        .zip(starts.iter())
                        .any(|(a, &start)| precedes_up_to_range(&found, levels, a, start)),
                };
                if smaller {
                    return Ok(true);
                }
            }
            Some(DomainTest::Keys(generators, keys)) => {
                // A map with a smaller image is not the least of its orbit;
                // the least was found before it (module documentation, 4).
                if generators
                    .iter()
                    .any(|a| precedes(found.values, &found.at.order, a, 0))
                {
                    return Ok(true);
                }
                if !seen.insert(keys.key(&components(&found.at.offsets, found.values))?) {
                    return Ok(true);
                }
            }
        }
        if out.len() == limit {
            overflow = true;
            return Ok(false);
        }
        out.push(found.map()?);
        Ok(true)
    })?;
    if overflow {
        return Err(Error::LimitExceeded { limit });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    //! The two tests of `Aut(X)` (element by element, and by orbit keys)
    //! against each other, on graphs with many automorphisms: disjoint
    //! copies of small graphs, renumbered.
    use super::*;
    use caylex_fincat::Copresheaf;

    struct Rng(u64);
    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ (z >> 31)) % n as u64) as usize
        }
        fn permutation(&mut self, n: usize) -> Vec<u32> {
            let mut p: Vec<u32> = (0..n as u32).collect();
            for i in (1..n).rev() {
                p.swap(i, self.below(i + 1));
            }
            p
        }
    }

    /// `k` copies of a random graph with `v` vertices and `e` edges, the
    /// vertices and the edges renumbered at random.
    fn copies(c: &Arc<ValidatedFinCat>, rng: &mut Rng, k: usize, v: usize, e: usize) -> CSet {
        let edges: Vec<(u32, u32)> = (0..e)
            .map(|_| (rng.below(v) as u32, rng.below(v) as u32))
            .collect();
        let (pv, pe) = (rng.permutation(k * v), rng.permutation(k * e));
        let (mut s, mut t) = (vec![0; k * e], vec![0; k * e]);
        for copy in 0..k {
            for (i, &(a, b)) in edges.iter().enumerate() {
                let edge = pe[copy * e + i] as usize;
                s[edge] = pv[copy * v + a as usize];
                t[edge] = pv[copy * v + b as usize];
            }
        }
        let maps = vec![
            (0..(k * e) as u32).collect(),
            (0..(k * v) as u32).collect(),
            s,
            t,
        ];
        Arc::new(Copresheaf::new(Arc::clone(c), vec![k * e, k * v], maps).unwrap())
    }

    #[test]
    fn elements_and_keys_agree() {
        let c = Arc::new(
            ValidatedFinCat::from_fn(2, vec![0, 1, 0, 0], vec![0, 1, 1, 1], vec![0, 1], |f, g| {
                match (f, g) {
                    (0, g) => Some(g),
                    (f, 1) => Some(f),
                    _ => None,
                }
            })
            .unwrap(),
        );
        let graphs = Copresheaves::new(Arc::clone(&c));
        let mut rng = Rng(11);
        let budget = Budget::default();
        let rounds = if cfg!(debug_assertions) { 40 } else { 120 };
        let mut kept = 0;
        for round in 0..rounds {
            let (k, v, e) = (1 + rng.below(3), 1 + rng.below(3), rng.below(3));
            let x = copies(&c, &mut rng, k, v, e);
            let (k, v, e) = (1 + rng.below(2), 1 + rng.below(3), rng.below(4));
            let y = copies(&c, &mut rng, k, v, e);
            let mut options = match round % 4 {
                0 => SearchOptions::monic(),
                1 => SearchOptions::epic(),
                _ => SearchOptions::default(),
            };
            if round % 5 == 0 && y.size(1) > 0 {
                options = options.with_initial(1, 0, rng.below(y.size(1)) as u32);
            }
            for symmetry in [Symmetry::Domain, Symmetry::Both] {
                let run = |elements| {
                    up_to(
                        &graphs,
                        &x,
                        &y,
                        &options,
                        (symmetry, &budget, 1 << 16),
                        elements,
                    )
                };
                let (by_elements, by_keys) = (run(usize::MAX), run(0));
                assert_eq!(by_elements, by_keys, "{symmetry:?} {options:?}");
                kept += by_keys.map_or(0, |found| found.len());
            }
        }
        assert!(kept > 100);
    }
}
