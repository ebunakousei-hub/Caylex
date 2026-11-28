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
//! explicit stack, so its depth is not limited by the thread's stack).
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

/// Lists indexed by variable, in one array (`items[start[v]..start[v +
/// 1]]`).
struct Lists<T> {
    start: Vec<usize>,
    items: Vec<T>,
}

impl<T: Copy + Default> Lists<T> {
    /// The lists of `count` indices, filled from `(index, item)` pairs in
    /// the order given (so each list keeps that order).
    fn new(count: usize, pairs: impl Iterator<Item = (usize, T)> + Clone) -> Self {
        let mut start = vec![0usize; count + 1];
        for (index, _) in pairs.clone() {
            start[index + 1] += 1;
        }
        for i in 0..count {
            start[i + 1] += start[i];
        }
        let mut fill = start.clone();
        let mut items = vec![T::default(); start[count]];
        for (index, item) in pairs {
            items[fill[index]] = item;
            fill[index] += 1;
        }
        Self { start, items }
    }
    fn get(&self, index: usize) -> &[T] {
        &self.items[self.start[index]..self.start[index + 1]]
    }
}

/// A frame of the depth-first search: the variable branched on, its
/// position in the order, the candidates still to try (`next..end`, values
/// or positions in a preimage list), and the trail length before it was
/// assigned.
struct Frame {
    var: usize,
    position: usize,
    next: usize,
    end: usize,
    /// Whether `next..end` are positions in [`Search::preimages`] (else
    /// they are the values themselves).
    listed: bool,
    mark: usize,
}

/// The state of one search.
struct Search<'a> {
    /// The object of each variable; a variable is `offsets[c] + x` for the
    /// element `x ∈ X(c)`.
    object: Vec<u32>,
    offsets: Vec<usize>,
    /// The sizes `|Y(c)|`.
    range_sizes: Vec<usize>,
    /// `Y(f)` for the `i`-th generator `f`.
    maps: Vec<&'a [u32]>,
    /// Arcs out of each variable `(target, generator slot)`, and into it
    /// `(source, generator slot)`.
    out_arcs: Lists<(u32, u32)>,
    in_arcs: Lists<(u32, u32)>,
    /// `Y(f)⁻¹(w)` for the `i`-th generator `f: c → d` and `w ∈ Y(d)`,
    /// increasing, at `preimage_base[i] + w`.
    preimages: Lists<u32>,
    preimage_base: Vec<usize>,
    /// The generator slots into each object, and for `monic` the number of
    /// arcs of each of them into each variable (`|X(f)⁻¹(x)|`, aligned
    /// with `into[c]`).
    into: Vec<Vec<u32>>,
    in_degrees: Lists<u32>,
    /// The order in which free variables are chosen.
    order: Vec<usize>,
    values: Vec<u32>,
    /// For `monic`/`epic`: how many variables take each value, per object.
    taken: Vec<Vec<u32>>,
    /// Unassigned variables per object, and values not yet taken.
    unassigned: Vec<usize>,
    untaken: Vec<usize>,
    trail: Vec<usize>,
    /// Scratch stack of [`Self::assign`].
    pending: Vec<(usize, u32)>,
    monic: bool,
    epic: bool,
    allowed: Option<Allowed<'a>>,
}

const FREE: u32 = u32::MAX;

impl<'a> Search<'a> {
    fn new(
        x: &'a CSet,
        y: &'a CSet,
        monic: bool,
        epic: bool,
        allowed: Option<Allowed<'a>>,
    ) -> Self {
        let c = &**x.category();
        let objects = c.object_count();
        let mut offsets = Vec::with_capacity(objects + 1);
        let mut object = Vec::new();
        for a in 0..objects {
            offsets.push(object.len());
            object.extend(std::iter::repeat_n(a as u32, x.size(a as u32)));
        }
        offsets.push(object.len());
        let n = object.len();
        let generators = c.generating_set();
        // The arcs in the order of the generators, then of the elements.
        let arcs = generators.iter().enumerate().flat_map(|(i, &s)| {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            let (from, to) = (offsets[a], offsets[b]);
            x.map(s)
                .iter()
                .enumerate()
                .map(move |(e, &t)| (from + e, to + t as usize, i as u32))
        });
        let out_arcs = Lists::new(n, arcs.clone().map(|(u, w, i)| (u, (w as u32, i))));
        let in_arcs = Lists::new(n, arcs.map(|(u, w, i)| (w, (u as u32, i))));
        let mut into: Vec<Vec<u32>> = vec![Vec::new(); objects];
        for (i, &s) in generators.iter().enumerate() {
            into[c.cod(s) as usize].push(i as u32);
        }
        let in_degrees = Lists::new(
            if monic { n } else { 0 },
            (0..if monic { n } else { 0 }).flat_map(|var| {
                let (into, in_arcs) = (&into, &in_arcs);
                into[object[var] as usize].iter().map(move |&i| {
                    let arcs = in_arcs.get(var).iter().filter(|arc| arc.1 == i).count();
                    (var, arcs as u32)
                })
            }),
        );
        let maps: Vec<&[u32]> = generators.iter().map(|&s| y.map(s)).collect();
        let mut preimage_base = Vec::with_capacity(generators.len());
        let mut total = 0;
        for &s in generators {
            preimage_base.push(total);
            total += y.size(c.cod(s));
        }
        let preimages = Lists::new(
            total,
            maps.iter().zip(&preimage_base).flat_map(|(map, &base)| {
                map.iter()
                    .enumerate()
                    .map(move |(v, &w)| (base + w as usize, v as u32))
            }),
        );
        // A breadth-first order on the undirected graph of the arcs, each
        // component from its least variable.
        let mut order = Vec::with_capacity(n);
        let mut seen = vec![false; n];
        for start in 0..n {
            if seen[start] {
                continue;
            }
            seen[start] = true;
            order.push(start);
            let mut at = order.len() - 1;
            while at < order.len() {
                let v = order[at];
                at += 1;
                let next = out_arcs.get(v).iter().chain(in_arcs.get(v));
                for &(w, _) in next {
                    if !std::mem::replace(&mut seen[w as usize], true) {
                        order.push(w as usize);
                    }
                }
            }
        }
        let range_sizes: Vec<usize> = (0..objects).map(|a| y.size(a as u32)).collect();
        let count = monic || epic;
        let taken = range_sizes
            .iter()
            .map(|&m| if count { vec![0; m] } else { Vec::new() })
            .collect();
        Self {
            object,
            unassigned: (0..objects).map(|a| x.size(a as u32)).collect(),
            untaken: range_sizes.clone(),
            offsets,
            range_sizes,
            maps,
            out_arcs,
            in_arcs,
            preimages,
            preimage_base,
            into,
            in_degrees,
            order,
            values: vec![FREE; n],
            taken,
            trail: Vec::new(),
            pending: Vec::new(),
            monic,
            epic,
            allowed,
        }
    }

    /// Assigns `v` to variable `var` and propagates along the arcs; `false`
    /// (with the trail to undo) on a conflict.
    fn assign(&mut self, var: usize, v: u32) -> bool {
        let count = self.monic || self.epic;
        self.pending.clear();
        self.pending.push((var, v));
        while let Some((var, v)) = self.pending.pop() {
            match self.values[var] {
                FREE => {}
                w if w == v => continue,
                _ => return false,
            }
            let a = self.object[var] as usize;
            if self.monic && !self.fits(var, a, v) {
                return false;
            }
            if let Some(allowed) = self.allowed {
                if !allowed(a as u32, (var - self.offsets[a]) as u32, v) {
                    return false;
                }
            }
            self.values[var] = v;
            self.trail.push(var);
            if count {
                let taken = &mut self.taken[a][v as usize];
                if *taken == 0 {
                    self.untaken[a] -= 1;
                }
                *taken += 1;
            }
            self.unassigned[a] -= 1;
            if self.epic && self.unassigned[a] < self.untaken[a] {
                return false;
            }
            for &(from, i) in self.in_arcs.get(var) {
                let w = self.values[from as usize];
                if w != FREE && self.maps[i as usize][w as usize] != v {
                    return false;
                }
            }
            for &(to, i) in self.out_arcs.get(var) {
                let forced = self.maps[i as usize][v as usize];
                self.pending.push((to as usize, forced));
            }
        }
        true
    }

    /// For `monic`: whether `v ∈ Y(a)` is not taken yet and has at least
    /// as many preimages as `var` under each generator into `a` (as many,
    /// if `epic` too); see the module documentation.
    fn fits(&self, var: usize, a: usize, v: u32) -> bool {
        if self.taken[a][v as usize] > 0 {
            return false;
        }
        let degrees = self.into[a].iter().zip(self.in_degrees.get(var));
        degrees.into_iter().all(|(&i, &arcs)| {
            let list = self.preimage_base[i as usize] + v as usize;
            let preimages = (self.preimages.start[list + 1] - self.preimages.start[list]) as u32;
            arcs <= preimages && (!self.epic || arcs == preimages)
        })
    }

    /// Undoes the assignments made since the trail had length `mark`.
    fn undo(&mut self, mark: usize) {
        let count = self.monic || self.epic;
        while self.trail.len() > mark {
            let var = self.trail.pop().expect("the trail is longer than the mark");
            let (a, v) = (self.object[var] as usize, self.values[var]);
            if count {
                let taken = &mut self.taken[a][v as usize];
                *taken -= 1;
                if *taken == 0 {
                    self.untaken[a] += 1;
                }
            }
            self.unassigned[a] += 1;
            self.values[var] = FREE;
        }
    }

    /// The frame branching on the free variable `var` at `position` of the
    /// order: its candidates are the smallest preimage `Y(f)⁻¹(w)` of an arc
    /// `var → u` with `u` assigned `w`, or every value (see the module
    /// documentation).
    fn frame(&self, var: usize, position: usize) -> Frame {
        let mut best: Option<(usize, usize)> = None;
        for &(to, i) in self.out_arcs.get(var) {
            let w = self.values[to as usize];
            if w != FREE {
                let list = self.preimage_base[i as usize] + w as usize;
                let (lo, hi) = (self.preimages.start[list], self.preimages.start[list + 1]);
                if best.is_none_or(|(l, h)| hi - lo < h - l) {
                    best = Some((lo, hi));
                }
            }
        }
        let mark = self.trail.len();
        match best {
            Some((next, end)) => Frame {
                var,
                position,
                next,
                end,
                listed: true,
                mark,
            },
            None => Frame {
                var,
                position,
                next: 0,
                end: self.range_sizes[self.object[var] as usize],
                listed: false,
                mark,
            },
        }
    }

    /// The components of the current (complete) assignment.
    fn components(&self) -> Vec<Vec<u32>> {
        self.offsets
            .windows(2)
            .map(|w| self.values[w[0]..w[1]].to_vec())
            .collect()
    }

    /// The depth-first search, calling `found` on each solution until it
    /// returns `false`.
    fn run(&mut self, found: &mut dyn FnMut(Vec<Vec<u32>>) -> Result<bool>) -> Result<()> {
        let n = self.order.len();
        let mut stack: Vec<Frame> = Vec::new();
        let mut at = 0;
        loop {
            while at < n && self.values[self.order[at]] != FREE {
                at += 1;
            }
            if at == n {
                let surjective = !self.epic || self.untaken.iter().all(|&u| u == 0);
                if surjective && !found(self.components())? {
                    return Ok(());
                }
            } else {
                stack.push(self.frame(self.order[at], at));
            }
            // The next candidate of the deepest frame that has one left.
            loop {
                let Some(frame) = stack.last_mut() else {
                    return Ok(());
                };
                let (var, position, mark) = (frame.var, frame.position, frame.mark);
                if frame.next == frame.end {
                    stack.pop();
                    self.undo(mark);
                    continue;
                }
                let v = if frame.listed {
                    self.preimages.items[frame.next]
                } else {
                    frame.next as u32
                };
                frame.next += 1;
                self.undo(mark);
                if self.assign(var, v) {
                    at = position + 1;
                    break;
                }
            }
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
    let objects = c.category().object_count() as u32;
    // Counting: no injection into a smaller set, no surjection onto a
    // larger one.
    if (0..objects).any(|a| (monic && x.size(a) > y.size(a)) || (epic && x.size(a) < y.size(a))) {
        return Ok(());
    }
    let mut s = Search::new(x, y, monic, epic, allowed);
    for &(a, e, v) in &options.initial {
        let var = s.offsets[a as usize] + e as usize;
        if !s.assign(var, v) {
            return Ok(());
        }
    }
    s.run(&mut |components| {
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
