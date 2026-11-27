//! Limits in a category with finitely many objects and finite hom-sets,
//! found by search. Colimits are limits in [`crate::Opposite`].
//!
//! A cone `(P, λ_i: P → D_i)` is a limit iff, for every object `T`, the map
//! `Φ_T: Hom(T, P) → {cones from T}`, `u ↦ (u ; λ_i)`, is a bijection (see
//! [`crate::check`]). There are finitely many candidates `(P, λ)` and
//! finitely many `T`, so existence is decided: a finite category without,
//! say, a product of two objects is told so.
//!
//! The cones are those of a [`ConeCondition`]: legs `τ_i: T → D_i` out of
//! one object such that the composites `τ_i ; f`, for the pairs `(i, f)` of
//! the condition, are all one morphism. Terminal objects, products,
//! equalizers and fiber products are of this form.
//!
//! **What is returned.** The first limit in the order of the objects and,
//! for that vertex, the first legs in the lexicographic order of the listed
//! hom-sets ([`FiniteHomSets::morphisms`]): the cone that trying every
//! candidate in that order would return. The rules below only skip
//! candidates that cannot be limits, so the answer is the same.
//!
//! **Rules.** `#cones(T)` is the number of cones from `T`, and the
//! category's own operations are written `;` and `id`.
//!
//! 0. *`Φ_T` maps into the cones.* If `λ` is a cone, so is `u ; λ`:
//!    `(u ; λ_i) ; f = u ; (λ_i ; f)` (associativity), so composites that
//!    were equal stay equal. Hence `Φ_T` is a bijection iff it is injective
//!    and `|Hom(T, P)| = #cones(T)`: an injective map between finite sets of
//!    the same size is onto.
//! 1. *Counting.* By 0, a limit vertex `P` has `|Hom(T, P)| = #cones(T)`
//!    for every `T`, and the counts need no legs. With the equation through
//!    `B`, a cone from `T` has one common composite `g ∈ Hom(T, B)`, and for
//!    each constrained leg `i` a `τ_i` with `τ_i ; f = g` for the pairs
//!    `(i, f)`; so `#cones(T) = Π_free |Hom(T, D_i)| · Σ_g Π_i #{τ_i :
//!    τ_i ; f = g}`, a pass over the `τ_i` instead of over their products.
//!    Only the `P` that pass are candidates.
//! 2. *Sum.* Summing 1 over `T`, a limit vertex has `Σ_T #cones(T)`
//!    morphisms into it; this is tested first (one comparison per object in
//!    a [`crate::FiniteCategory`]).
//! 3. *The first injective cone decides.* Suppose `(P, λ*)` is a limit and
//!    `λ` is a cone from `P`. Then `λ = v ; λ*` for a unique `v ∈ End(P)`,
//!    and `Φ_T^λ(u) = Φ_T^{λ*}(u ; v)`. So `Φ_P^λ` is injective iff `u ↦
//!    u ; v` is injective on the finite monoid `End(P)`, iff `v` is
//!    invertible: an injective map of a finite set is onto, so `w ; v = id`
//!    for some `w`, and `(v ; w) ; v = v = id ; v` gives `v ; w = id`. Then
//!    `u ↦ u ; v` is a bijection of every `Hom(T, P)`, so `λ` is a limit.
//!    Hence, if `P` is a limit vertex, the limit cones from `P` are exactly
//!    the cones `λ` with `Φ_P^λ` injective. So only the first cone with
//!    `Φ_P^λ` injective is tested against the other `T`: if it fails, `P` is
//!    not a limit vertex, and if it passes, it is the first limit cone.
//! 4. *Early exit.* That cone fails at the first `T` where `Φ_T` is not
//!    injective, and `Φ_T` fails at the first repeated family. A cone that
//!    passes every `T` is a limit: `P` has the counts of rule 1, so by
//!    rule 0 every `Φ_T` is a bijection.
//!
//! **Cost.** The counts take one pass over `Hom(T, D_i)` for every `T` and
//! `i`, that is, over the morphisms into the `D_i`; rules 2 and 1 cost one
//! comparison and one pass over the objects per candidate. The cones from a
//! candidate are generated lazily in lexicographic order from the buckets
//! of rule 1 (the `τ_i` by common composite), so the search stops at the
//! first one that rule 3 accepts. Injectivity is tested on integers: each
//! morphism is a number, equal numbers for equal morphisms
//! ([`crate::FiniteCategory`]'s own indices, or positions in the listed
//! hom-sets for any other category), and each family `u ; λ` is one
//! integer (the positions of its members in mixed radix), marked in a table
//! or a hash set instead of being compared with the others.
//!
//! In a preorder every hom-set has at most one element, so injectivity
//! always holds and the counts alone decide: the product of `a` and `b` is
//! the object whose lower set is the set of common lower bounds, that is,
//! the meet, found in a pass over the objects.
use crate::category::{Category, FiniteHomSets, FiniteObjects};
use crate::error::{Error, Result};
use crate::limits::{Cone, ConeOf};
use std::collections::HashSet;

/// What a cone is: legs `τ_i: T → ends[i]` out of one object `T` such that
/// the composites `τ_i ; f`, for the pairs `(i, f)` of `equal`, are all one
/// morphism (into the common range of those `f`).
///
/// It is the definition shared by the search and by [`crate::check`]; the
/// algorithms are separate.
#[derive(Clone, Debug, PartialEq)]
pub struct ConeCondition<O, M> {
    ends: Vec<O>,
    equal: Vec<(usize, M)>,
    /// The common range of the morphisms of `equal`.
    range: Option<O>,
}

impl<O: Clone + PartialEq, M: Clone> ConeCondition<O, M> {
    /// Legs to `ends`, with the composites of `equal` all equal. Each `f`
    /// of a pair `(i, f)` must go out of `ends[i]`, and all into one object
    /// ([`Error::NotADiagram`] otherwise).
    pub fn new<C>(c: &C, ends: Vec<O>, equal: Vec<(usize, M)>) -> Result<Self>
    where
        C: Category<Object = O, Morphism = M>,
    {
        let mut range: Option<O> = None;
        for (i, f) in &equal {
            let end = ends.get(*i).ok_or(Error::OutOfRange {
                what: "leg of a cone condition",
                index: *i,
            })?;
            if c.source(f) != *end {
                return Err(Error::NotADiagram);
            }
            let b = c.range(f);
            if range.as_ref().is_some_and(|r| *r != b) {
                return Err(Error::NotADiagram);
            }
            range.get_or_insert(b);
        }
        Ok(Self { ends, equal, range })
    }
    /// No legs: the cones of a terminal object.
    pub fn terminal() -> Self {
        Self {
            ends: Vec::new(),
            equal: Vec::new(),
            range: None,
        }
    }
    /// Legs to the factors, with no equation.
    pub fn product(factors: &[O]) -> Self {
        Self {
            ends: factors.to_vec(),
            equal: Vec::new(),
            range: None,
        }
    }
    /// One leg `τ: T → A` with `τ ; f` the same for every `f` of the
    /// non-empty family of parallel `morphisms: A → B`
    /// ([`Error::NotParallel`] otherwise).
    pub fn equalizer<C>(c: &C, morphisms: &[M]) -> Result<Self>
    where
        C: Category<Object = O, Morphism = M>,
    {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !c.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let equal = morphisms.iter().map(|f| (0, f.clone())).collect();
        Self::new(c, vec![c.source(first)], equal)
    }
    /// Legs `τ_i: T → A_i` with `τ_i ; f_i` the same for every `i`, for a
    /// non-empty cospan `f_i: A_i → B` ([`Error::NotADiagram`] otherwise).
    pub fn fiber_product<C>(c: &C, diagram: &[M]) -> Result<Self>
    where
        C: Category<Object = O, Morphism = M>,
    {
        if diagram.is_empty() {
            return Err(Error::NotADiagram);
        }
        let ends = diagram.iter().map(|f| c.source(f)).collect();
        Self::new(c, ends, diagram.iter().cloned().enumerate().collect())
    }
    /// The objects the legs go to.
    pub fn ends(&self) -> &[O] {
        &self.ends
    }
    /// The pairs `(i, f)` whose composites `τ_i ; f` must be equal.
    pub fn equal(&self) -> &[(usize, M)] {
        &self.equal
    }
    /// Whether `family` is a cone: one leg per end, out of one object, into
    /// the ends, with the composites of the equation equal.
    pub fn is_cone<C>(&self, c: &C, family: &[M]) -> bool
    where
        C: Category<Object = O, Morphism = M>,
    {
        if family.len() != self.ends.len() {
            return false;
        }
        if let Some(first) = family.first() {
            let t = c.source(first);
            if family
                .iter()
                .zip(&self.ends)
                .any(|(tau, end)| c.source(tau) != t || c.range(tau) != *end)
            {
                return false;
            }
        }
        let mut composites = self
            .equal
            .iter()
            .map(|(i, f)| c.pre_compose(&family[*i], f));
        let Some(Ok(first)) = composites.next() else {
            return self.equal.is_empty();
        };
        composites.all(|g| g.is_ok_and(|g| c.is_equal_for_morphisms(&first, &g)))
    }
}

/// The families with one member from each list, in lexicographic order of
/// the positions (the last list fastest): one empty family when there are
/// no lists, none when a list is empty. Lists families of legs for the
/// search and for [`crate::check`].
pub(crate) struct Families<'a, M> {
    lists: Vec<&'a [M]>,
    digits: Vec<usize>,
    fresh: bool,
    done: bool,
}

impl<'a, M> Families<'a, M> {
    pub(crate) fn new(lists: Vec<&'a [M]>) -> Self {
        let done = lists.iter().any(|l| l.is_empty());
        Self {
            digits: vec![0; lists.len()],
            lists,
            fresh: true,
            done,
        }
    }
    /// The positions of the next family in the lists.
    pub(crate) fn next_positions(&mut self) -> Option<&[usize]> {
        if self.done {
            return None;
        }
        if self.fresh {
            self.fresh = false;
            return Some(&self.digits);
        }
        for i in (0..self.digits.len()).rev() {
            self.digits[i] += 1;
            if self.digits[i] < self.lists[i].len() {
                return Some(&self.digits);
            }
            self.digits[i] = 0;
        }
        self.done = true;
        None
    }
}

impl<M: Clone> Iterator for Families<'_, M> {
    type Item = Vec<M>;
    fn next(&mut self) -> Option<Vec<M>> {
        self.next_positions()?;
        Some(
            self.digits
                .iter()
                .zip(&self.lists)
                .map(|(&d, list)| list[d].clone())
                .collect(),
        )
    }
}

/// Two families are equal member by member.
pub(crate) fn same_family<C: Category>(c: &C, a: &[C::Morphism], b: &[C::Morphism]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| c.is_equal_for_morphisms(x, y))
}

/// A finite category as the search sees it: objects `0..object_count()`,
/// and morphisms numbered so that equal morphisms have equal numbers.
pub(crate) trait Model {
    fn object_count(&self) -> u32;
    /// `Hom(a, b)`, in the order of [`FiniteHomSets::morphisms`].
    fn hom(&self, a: u32, b: u32) -> &[u32];
    /// `hom(t, b)` for every object `t`, in order.
    fn column(&self, b: u32) -> Vec<&[u32]> {
        (0..self.object_count()).map(|t| self.hom(t, b)).collect()
    }
    /// The position of `f` in `hom(dom f, cod f)`.
    fn position(&self, f: u32) -> u32;
    /// The number of morphisms into `b`.
    fn arriving_count(&self, b: u32) -> usize;
    /// `f ; g`.
    fn compose(&self, f: u32, g: u32) -> Result<u32>;
}

/// A [`ConeCondition`] on numbered objects and morphisms, arranged for the
/// search: the hom-sets into its objects, read once as columns, and the
/// legs with an equation (`constrained`, with their `f`) and without
/// (`free`).
struct Shape<'m> {
    /// `homs[i][t] = Hom(t, ends[i])`.
    homs: Vec<Vec<&'m [u32]>>,
    /// `targets[t] = Hom(t, B)` for the common range `B` of the equation.
    targets: Option<Vec<&'m [u32]>>,
    constrained: Vec<(usize, Vec<u32>)>,
    /// For each leg, its index in `constrained`, if it has one.
    slot: Vec<Option<usize>>,
    free: Vec<usize>,
}

impl<'m> Shape<'m> {
    fn new<M: Model>(m: &'m M, condition: &ConeCondition<u32, u32>) -> Self {
        let mut constrained: Vec<(usize, Vec<u32>)> = Vec::new();
        let mut slot = vec![None; condition.ends.len()];
        for &(i, f) in &condition.equal {
            let s = *slot[i].get_or_insert_with(|| {
                constrained.push((i, Vec::new()));
                constrained.len() - 1
            });
            // A repeated `f` adds no equation.
            if !constrained[s].1.contains(&f) {
                constrained[s].1.push(f);
            }
        }
        let free = (0..condition.ends.len())
            .filter(|&i| slot[i].is_none())
            .collect();
        Self {
            homs: condition.ends.iter().map(|&e| m.column(e)).collect(),
            targets: condition.range.map(|b| m.column(b)),
            constrained,
            slot,
            free,
        }
    }

    /// `Hom(t, ends[i])` for every leg `i`.
    fn homs_from(&self, t: u32) -> Vec<&'m [u32]> {
        self.homs.iter().map(|column| column[t as usize]).collect()
    }

    /// `#cones(T)` by rule 1, saturating at `u64::MAX` (more than any
    /// hom-set, so a saturated count rules every vertex out, as the exact
    /// count would). `acc` and `tally` are scratch space.
    fn count<M: Model>(
        &self,
        m: &M,
        t: u32,
        acc: &mut Vec<u64>,
        tally: &mut Vec<u64>,
    ) -> Result<u64> {
        let t = t as usize;
        if self.homs.iter().any(|column| column[t].is_empty()) {
            return Ok(0);
        }
        let free = self
            .free
            .iter()
            .fold(1u64, |n, &i| n.saturating_mul(self.homs[i][t].len() as u64));
        let Some(targets) = &self.targets else {
            return Ok(free);
        };
        let targets = targets[t].len();
        acc.clear();
        acc.resize(targets, 1);
        for (i, fs) in &self.constrained {
            tally.clear();
            tally.resize(targets, 0);
            for &tau in self.homs[*i][t] {
                if let Some(g) = common_composite(m, tau, fs)? {
                    tally[m.position(g) as usize] += 1;
                }
            }
            for (a, &n) in acc.iter_mut().zip(tally.iter()) {
                *a = a.saturating_mul(n);
            }
        }
        Ok(free.saturating_mul(acc.iter().fold(0, |s, &a| s.saturating_add(a))))
    }

    /// The first cone from `t`, in lexicographic order, that satisfies
    /// `accept`. A cone is determined by its common composite `g` and, for
    /// each constrained leg, a `τ_i` in the bucket of `g` (rule 1). So the
    /// legs before the first constrained one, `c`, range over their
    /// hom-sets, `c` over the `τ` with a common composite, and each later
    /// constrained leg over the bucket of the `g` that `τ_c` fixes: the
    /// cones come in lexicographic order without being listed first.
    fn first_cone<M: Model>(
        &self,
        m: &M,
        t: u32,
        mut accept: impl FnMut(&[u32]) -> Result<bool>,
    ) -> Result<Option<Vec<u32>>> {
        let homs = self.homs_from(t);
        let (Some(targets), Some(c)) = (&self.targets, self.slot.iter().position(Option::is_some))
        else {
            for cone in Families::new(homs) {
                if accept(&cone)? {
                    return Ok(Some(cone));
                }
            }
            return Ok(None);
        };
        let targets = targets[t as usize].len();
        // The τ of leg `c` with a common composite, and that composite.
        let (mut leads, mut lead_targets) = (Vec::new(), Vec::new());
        // For each later constrained leg, its τ by common composite `g` (a
        // counting sort, stable, so in the order of the hom-set): bucket `g`
        // is `sorted[starts[g]..starts[g + 1]]`.
        let mut buckets: Vec<Option<(Vec<u32>, Vec<usize>)>> = vec![None; self.constrained.len()];
        for (s, (i, fs)) in self.constrained.iter().enumerate() {
            let mut found = Vec::new();
            for &tau in homs[*i] {
                if let Some(g) = common_composite(m, tau, fs)? {
                    found.push((tau, m.position(g) as usize));
                }
            }
            if *i == c {
                (leads, lead_targets) = found.into_iter().unzip();
                continue;
            }
            let mut starts = vec![0; targets + 1];
            for &(_, g) in &found {
                starts[g + 1] += 1;
            }
            for g in 0..targets {
                starts[g + 1] += starts[g];
            }
            let mut next = starts.clone();
            let mut sorted = vec![0; found.len()];
            for (tau, g) in found {
                sorted[next[g]] = tau;
                next[g] += 1;
            }
            buckets[s] = Some((sorted, starts));
        }
        let mut head_lists = homs[..c].to_vec();
        head_lists.push(&leads);
        let mut heads = Families::new(head_lists);
        while let Some(positions) = heads.next_positions() {
            let g = lead_targets[positions[c]];
            let head: Vec<u32> = positions
                .iter()
                .enumerate()
                .map(|(i, &p)| if i == c { leads[p] } else { homs[i][p] })
                .collect();
            let tail_lists = (c + 1..homs.len())
                .map(|i| match self.slot[i].and_then(|s| buckets[s].as_ref()) {
                    Some((sorted, starts)) => &sorted[starts[g]..starts[g + 1]],
                    None => homs[i],
                })
                .collect();
            for tail in Families::new(tail_lists) {
                let cone: Vec<u32> = head.iter().chain(&tail).copied().collect();
                if accept(&cone)? {
                    return Ok(Some(cone));
                }
            }
        }
        Ok(None)
    }

    /// Whether `Φ_T: Hom(t, vertex) → families`, `u ↦ (u ; legs_i)`, is
    /// injective, where `into = Hom(t, vertex)`. Each family is coded as one
    /// integer, the positions of its members in mixed radix, and the codes
    /// go into `seen`, stopping at the first repeat.
    fn injective<M: Model>(
        &self,
        m: &M,
        into: &[u32],
        legs: &[u32],
        t: u32,
        seen: &mut Seen,
    ) -> Result<bool> {
        if into.len() <= 1 {
            return Ok(true);
        }
        if legs.is_empty() {
            return Ok(false);
        }
        let radices: Vec<u128> = self
            .homs
            .iter()
            .map(|column| column[t as usize].len() as u128)
            .collect();
        let Some(families) = radices.iter().try_fold(1u128, |n, &r| n.checked_mul(r)) else {
            // Too many families for one integer: sort the families.
            let mut families = into
                .iter()
                .map(|&u| legs.iter().map(|&l| m.compose(u, l)).collect())
                .collect::<Result<Vec<Vec<u32>>>>()?;
            families.sort_unstable();
            return Ok(families.windows(2).all(|w| w[0] != w[1]));
        };
        seen.clear(families, into.len());
        for &u in into {
            let mut code = 0;
            for (&l, &r) in legs.iter().zip(&radices) {
                code = code * r + u128::from(m.position(m.compose(u, l)?));
            }
            if !seen.insert(code) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A set of codes below a bound, emptied in constant time: stamps (a code
/// is in the set iff its stamp is the current generation) when the bound
/// is small, absolutely and next to the number of codes to come, else a
/// hash set.
#[derive(Default)]
struct Seen {
    stamps: Vec<u32>,
    generation: u32,
    hashed: HashSet<u128>,
    hashing: bool,
}

impl Seen {
    /// The largest bound kept as stamps (16 MiB of them).
    const STAMPS: u128 = 1 << 22;

    /// Empties the set, for `count` codes below `bound`.
    fn clear(&mut self, bound: u128, count: usize) {
        self.hashing = bound > Self::STAMPS.min(4096 + 64 * count as u128);
        if self.hashing {
            self.hashed.clear();
            return;
        }
        if self.stamps.len() < bound as usize {
            self.stamps.resize(bound as usize, 0);
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.stamps.fill(0);
            self.generation = 1;
        }
    }

    /// Adds `code`; whether it was new.
    fn insert(&mut self, code: u128) -> bool {
        if self.hashing {
            return self.hashed.insert(code);
        }
        let stamp = &mut self.stamps[code as usize];
        let new = *stamp != self.generation;
        *stamp = self.generation;
        new
    }
}

/// The morphism `τ ; f`, if it is the same for every `f` of `fs`.
fn common_composite<M: Model>(m: &M, tau: u32, fs: &[u32]) -> Result<Option<u32>> {
    let Some((&first, rest)) = fs.split_first() else {
        return Ok(None);
    };
    let g = m.compose(tau, first)?;
    for &f in rest {
        if m.compose(tau, f)? != g {
            return Ok(None);
        }
    }
    Ok(Some(g))
}

/// The first limit `(vertex, legs)` for `condition` in `m` (see the module
/// documentation for the order and the rules), or `None`.
pub(crate) fn find_limit<M: Model>(
    m: &M,
    condition: &ConeCondition<u32, u32>,
) -> Result<Option<(u32, Vec<u32>)>> {
    let shape = Shape::new(m, condition);
    let objects = m.object_count();
    let (mut acc, mut tally) = (Vec::new(), Vec::new());
    let counts = (0..objects)
        .map(|t| shape.count(m, t, &mut acc, &mut tally))
        .collect::<Result<Vec<u64>>>()?;
    let total = counts.iter().fold(0u64, |s, &n| s.saturating_add(n));
    let mut seen = Seen::default();
    'vertices: for p in 0..objects {
        // Rule 2, then rule 1.
        if m.arriving_count(p) as u64 != total {
            continue;
        }
        let into = m.column(p);
        if into
            .iter()
            .zip(&counts)
            .any(|(hom, &count)| hom.len() as u64 != count)
        {
            continue;
        }
        // Rule 3: the first cone injective at `p` decides.
        let first = shape.first_cone(m, p, |legs| {
            shape.injective(m, into[p as usize], legs, p, &mut seen)
        })?;
        let Some(legs) = first else {
            continue;
        };
        // Rule 4. Injective at every object, with the counts of rule 1: a
        // limit by rule 0.
        for t in (0..objects).filter(|&t| t != p) {
            if !shape.injective(m, into[t as usize], &legs, t, &mut seen)? {
                continue 'vertices;
            }
        }
        return Ok(Some((p, legs)));
    }
    Ok(None)
}

/// The `u: test → vertex` with `u ; legs[i] = tau[i]` for every `i`, if
/// any (the legs and `tau` have the same length).
pub(crate) fn universal_in<M: Model>(
    m: &M,
    vertex: u32,
    legs: &[u32],
    test: u32,
    tau: &[u32],
) -> Result<Option<u32>> {
    'candidates: for &u in m.hom(test, vertex) {
        for (&l, &t) in legs.iter().zip(tau) {
            if m.compose(u, l)? != t {
                continue 'candidates;
            }
        }
        return Ok(Some(u));
    }
    Ok(None)
}

/// Every hom-set of a category with finitely many objects, listed once:
/// the morphisms `a → b` are numbered `starts[a·o + b]..starts[a·o + b +
/// 1]`, in the order of [`FiniteHomSets::morphisms`]. Composites are
/// numbered by finding them in the listed hom-set.
struct Listed<'a, C: Category> {
    c: &'a C,
    objects: Vec<C::Object>,
    morphisms: Vec<C::Morphism>,
    /// The source and range of each morphism, as object numbers.
    ends: Vec<(u32, u32)>,
    starts: Vec<usize>,
    numbers: Vec<u32>,
    arriving: Vec<usize>,
}

impl<'a, C: FiniteHomSets + FiniteObjects> Listed<'a, C> {
    fn new(c: &'a C, bound: usize) -> Result<Self> {
        let objects = c.objects();
        let o = u32::try_from(objects.len()).map_err(|_| Error::TooLarge)?;
        let mut morphisms = Vec::new();
        let mut ends = Vec::new();
        let mut starts = vec![0];
        let mut arriving = vec![0; objects.len()];
        for (a, x) in (0..o).zip(&objects) {
            for (b, y) in (0..o).zip(&objects) {
                let hom = c.morphisms(x, y, bound)?;
                arriving[b as usize] += hom.len();
                ends.extend(std::iter::repeat_n((a, b), hom.len()));
                morphisms.extend(hom);
                starts.push(morphisms.len());
            }
        }
        let m = u32::try_from(morphisms.len()).map_err(|_| Error::TooLarge)?;
        Ok(Self {
            c,
            objects,
            morphisms,
            ends,
            starts,
            numbers: (0..m).collect(),
            arriving,
        })
    }

    fn cell(&self, a: u32, b: u32) -> usize {
        a as usize * self.objects.len() + b as usize
    }

    /// The number of `f` in `Hom(a, b)`.
    fn find(&self, a: u32, b: u32, f: &C::Morphism) -> Option<u32> {
        self.hom(a, b).iter().copied().find(|&g| {
            self.c
                .is_equal_for_morphisms(&self.morphisms[g as usize], f)
        })
    }

    fn object(&self, x: &C::Object) -> Result<u32> {
        let i = self.objects.iter().position(|y| y == x);
        i.map(|i| i as u32).ok_or(Error::NotWellDefined("object"))
    }

    /// The condition on numbers.
    fn number(
        &self,
        condition: &ConeCondition<C::Object, C::Morphism>,
    ) -> Result<ConeCondition<u32, u32>> {
        let ends = condition
            .ends
            .iter()
            .map(|e| self.object(e))
            .collect::<Result<_>>()?;
        let equal = condition
            .equal
            .iter()
            .map(|(i, f)| {
                let (a, b) = (
                    self.object(&self.c.source(f))?,
                    self.object(&self.c.range(f))?,
                );
                let f = self
                    .find(a, b, f)
                    .ok_or(Error::NotWellDefined("morphism"))?;
                Ok((*i, f))
            })
            .collect::<Result<_>>()?;
        let range = condition
            .range
            .as_ref()
            .map(|b| self.object(b))
            .transpose()?;
        Ok(ConeCondition { ends, equal, range })
    }
}

impl<C: FiniteHomSets + FiniteObjects> Model for Listed<'_, C> {
    fn object_count(&self) -> u32 {
        self.objects.len() as u32
    }
    fn hom(&self, a: u32, b: u32) -> &[u32] {
        let cell = self.cell(a, b);
        &self.numbers[self.starts[cell]..self.starts[cell + 1]]
    }
    fn position(&self, f: u32) -> u32 {
        let (a, b) = self.ends[f as usize];
        f - self.starts[self.cell(a, b)] as u32
    }
    fn arriving_count(&self, b: u32) -> usize {
        self.arriving[b as usize]
    }
    fn compose(&self, f: u32, g: u32) -> Result<u32> {
        let (a, _) = self.ends[f as usize];
        let (_, b) = self.ends[g as usize];
        let fg = self
            .c
            .pre_compose(&self.morphisms[f as usize], &self.morphisms[g as usize])?;
        self.find(a, b, &fg).ok_or(Error::AxiomFails(
            "a composite is not among the listed morphisms between its ends",
        ))
    }
}

/// The first limit for `condition` (see the module documentation for the
/// order), or `None`. Every hom-set is listed once; one with more than
/// `bound` morphisms is [`Error::LimitExceeded`].
pub fn limit<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    condition: &ConeCondition<C::Object, C::Morphism>,
    bound: usize,
) -> Result<Option<ConeOf<C>>> {
    let listed = Listed::new(c, bound)?;
    let numbered = listed.number(condition)?;
    Ok(find_limit(&listed, &numbered)?.map(|(vertex, legs)| Cone {
        vertex: listed.objects[vertex as usize].clone(),
        legs: legs
            .iter()
            .map(|&l| listed.morphisms[l as usize].clone())
            .collect(),
    }))
}

/// The unique `u: T → P` with `u ; legs[i] = tau[i]` (a universal morphism
/// into a limit found by [`limit`]), or [`Error::NotACone`].
pub fn universal_morphism<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    test: &C::Object,
    tau: &[C::Morphism],
    limit: usize,
) -> Result<C::Morphism> {
    if tau.len() != cone.legs.len() {
        return Err(Error::NotACone);
    }
    'candidates: for u in c.morphisms(test, &cone.vertex, limit)? {
        for (l, t) in cone.legs.iter().zip(tau) {
            if !c.is_equal_for_morphisms(&c.pre_compose(&u, l)?, t) {
                continue 'candidates;
            }
        }
        return Ok(u);
    }
    Err(Error::NotACone)
}

/// A terminal object, by search.
pub fn terminal_object<C: FiniteHomSets + FiniteObjects>(c: &C, bound: usize) -> Result<C::Object> {
    limit(c, &ConeCondition::terminal(), bound)?
        .map(|cone| cone.vertex)
        .ok_or(Error::DoesNotExist("terminal object"))
}
/// The morphism into a terminal object found by search.
pub fn into_terminal<C: FiniteHomSets>(
    c: &C,
    t: &C::Object,
    a: &C::Object,
    bound: usize,
) -> Result<C::Morphism> {
    let cone = Cone {
        vertex: t.clone(),
        legs: Vec::new(),
    };
    universal_morphism(c, &cone, a, &[], bound)
}
/// A direct product of `factors`, by search.
pub fn direct_product<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    factors: &[C::Object],
    bound: usize,
) -> Result<ConeOf<C>> {
    limit(c, &ConeCondition::product(factors), bound)?.ok_or(Error::DoesNotExist("direct product"))
}
/// An equalizer of parallel `morphisms`, by search.
pub fn equalizer<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    morphisms: &[C::Morphism],
    bound: usize,
) -> Result<ConeOf<C>> {
    limit(c, &ConeCondition::equalizer(c, morphisms)?, bound)?
        .ok_or(Error::DoesNotExist("equalizer"))
}
/// The universal morphism into an equalizer found by search.
pub fn into_equalizer<C: FiniteHomSets>(
    c: &C,
    morphisms: &[C::Morphism],
    equalizer: &ConeOf<C>,
    tau: &C::Morphism,
    bound: usize,
) -> Result<C::Morphism> {
    let tau = std::slice::from_ref(tau);
    if !ConeCondition::equalizer(c, morphisms)?.is_cone(c, tau) {
        return Err(Error::NotACone);
    }
    universal_morphism(c, equalizer, &c.source(&tau[0]), tau, bound)
}
/// A fiber product of a cospan, by search.
pub fn fiber_product<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    diagram: &[C::Morphism],
    bound: usize,
) -> Result<ConeOf<C>> {
    limit(c, &ConeCondition::fiber_product(c, diagram)?, bound)?
        .ok_or(Error::DoesNotExist("fiber product"))
}
/// The universal morphism into a fiber product found by search.
pub fn into_fiber_product<C: FiniteHomSets>(
    c: &C,
    diagram: &[C::Morphism],
    fiber_product: &ConeOf<C>,
    tau: &[C::Morphism],
    bound: usize,
) -> Result<C::Morphism> {
    if !ConeCondition::fiber_product(c, diagram)?.is_cone(c, tau) {
        return Err(Error::NotACone);
    }
    universal_morphism(c, fiber_product, &c.source(&tau[0]), tau, bound)
}
