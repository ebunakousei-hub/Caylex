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
//! the generators suffice: every morphism is a composite of generators, and
//! the equation for `f ; g` follows from those for `f` and `g`.
//!
//! **The search** is a depth-first search over the elements, in an order in
//! which each element after the first of its connected component (of the
//! graph of the arcs `(c, x) → (d, X(f) x)`) is adjacent to an earlier one.
//! Assigning a value forces the values along the outgoing arcs (`h_d(X(f)
//! x) = Y(f)(v)`), and every arc whose ends are both assigned is checked
//! when the second end is. The constraints prune as soon as they can:
//!
//! - `monic`: a value is taken at most once at each object;
//! - `epic`: at each object, the elements still unassigned must be at least
//!   as many as the values not yet taken (a necessary condition for
//!   surjectivity, and at the end the condition itself);
//! - `iso`: both, after checking that `|X(c)| = |Y(c)|` everywhere;
//! - `initial`: the given values are assigned first and kept.
//!
//! Every found map is built by [`NaturalMap::new`], which checks naturality
//! again, and its constraints are checked again before it is returned. The
//! search visits the assignments in increasing lexicographic order of
//! `(h_c(x))` in the search order, so results are deterministic.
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
    pub fn monic() -> Self {
        Self {
            monic: true,
            ..Self::default()
        }
    }
    pub fn epic() -> Self {
        Self {
            epic: true,
            ..Self::default()
        }
    }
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

/// An arc `(c, x) → (d, X(f) x)` of the search, with the generator `f`.
#[derive(Clone, Copy)]
struct Arc3 {
    from: usize,
    to: usize,
    generator: usize,
}

/// The state of one search.
struct Search<'a> {
    y: &'a CSet,
    /// `(object, element)` of each variable.
    variables: Vec<(usize, u32)>,
    /// The first variable of each object.
    offsets: Vec<usize>,
    /// Arcs out of and into each variable.
    out_arcs: Vec<Vec<Arc3>>,
    in_arcs: Vec<Vec<Arc3>>,
    /// The order in which free variables are chosen.
    order: Vec<usize>,
    values: Vec<u32>,
    /// For `monic`/`epic`: how many variables take each value, per object.
    taken: Vec<Vec<u32>>,
    /// Unassigned variables per object, and values not yet taken.
    unassigned: Vec<usize>,
    untaken: Vec<usize>,
    trail: Vec<usize>,
    monic: bool,
    epic: bool,
}

const FREE: u32 = u32::MAX;

impl<'a> Search<'a> {
    fn new(x: &'a CSet, y: &'a CSet, options: &SearchOptions) -> Self {
        let c = &**x.category();
        let objects = c.object_count();
        let mut offsets = Vec::with_capacity(objects + 1);
        let mut variables = Vec::new();
        for a in 0..objects {
            offsets.push(variables.len());
            variables.extend((0..x.size(a as u32) as u32).map(|e| (a, e)));
        }
        offsets.push(variables.len());
        let n = variables.len();
        let (mut out_arcs, mut in_arcs) = (vec![Vec::new(); n], vec![Vec::new(); n]);
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            for (e, &t) in x.map(s).iter().enumerate() {
                let arc = Arc3 {
                    from: offsets[a] + e,
                    to: offsets[b] + t as usize,
                    generator: s as usize,
                };
                out_arcs[arc.from].push(arc);
                in_arcs[arc.to].push(arc);
            }
        }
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
                for arc in out_arcs[v].iter().chain(&in_arcs[v]) {
                    for w in [arc.from, arc.to] {
                        if !seen[w] {
                            seen[w] = true;
                            order.push(w);
                        }
                    }
                }
            }
        }
        let monic = options.monic || options.iso;
        let epic = options.epic || options.iso;
        let taken = (0..objects).map(|a| vec![0; y.size(a as u32)]).collect();
        let unassigned = (0..objects).map(|a| x.size(a as u32)).collect();
        let untaken = (0..objects).map(|a| y.size(a as u32)).collect();
        Self {
            y,
            variables,
            offsets,
            out_arcs,
            in_arcs,
            order,
            values: vec![FREE; n],
            taken,
            unassigned,
            untaken,
            trail: Vec::new(),
            monic,
            epic,
        }
    }

    /// Whether the counting condition of `epic` still holds at object `a`.
    fn epic_possible(&self, a: usize) -> bool {
        !self.epic || self.unassigned[a] >= self.untaken[a]
    }

    /// Assigns `v` to variable `var` and propagates along the arcs; `false`
    /// (with the trail to undo) on a conflict.
    fn assign(&mut self, var: usize, v: u32) -> bool {
        let mut stack = vec![(var, v)];
        while let Some((var, v)) = stack.pop() {
            match self.values[var] {
                FREE => {}
                w if w == v => continue,
                _ => return false,
            }
            let a = self.variables[var].0;
            if self.monic && self.taken[a][v as usize] > 0 {
                return false;
            }
            self.values[var] = v;
            self.trail.push(var);
            if self.taken[a][v as usize] == 0 {
                self.untaken[a] -= 1;
            }
            self.taken[a][v as usize] += 1;
            self.unassigned[a] -= 1;
            if !self.epic_possible(a) {
                return false;
            }
            for i in 0..self.in_arcs[var].len() {
                let arc = self.in_arcs[var][i];
                let w = self.values[arc.from];
                if w != FREE && self.y.map(arc.generator as u32)[w as usize] != v {
                    return false;
                }
            }
            for i in 0..self.out_arcs[var].len() {
                let arc = self.out_arcs[var][i];
                stack.push((arc.to, self.y.map(arc.generator as u32)[v as usize]));
            }
        }
        true
    }

    /// Undoes the assignments made since the trail had length `mark`.
    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let var = self.trail.pop().expect("the trail is longer than the mark");
            let (a, v) = (self.variables[var].0, self.values[var]);
            self.taken[a][v as usize] -= 1;
            if self.taken[a][v as usize] == 0 {
                self.untaken[a] += 1;
            }
            self.unassigned[a] += 1;
            self.values[var] = FREE;
        }
    }

    /// The components of the current (complete) assignment.
    fn components(&self) -> Vec<Vec<u32>> {
        (0..self.offsets.len() - 1)
            .map(|a| self.values[self.offsets[a]..self.offsets[a + 1]].to_vec())
            .collect()
    }

    /// Depth-first search from position `at` of the order, calling `found`
    /// on each solution until it returns `false`; returns `false` if
    /// stopped.
    fn run(
        &mut self,
        at: usize,
        found: &mut dyn FnMut(Vec<Vec<u32>>) -> Result<bool>,
    ) -> Result<bool> {
        let mut at = at;
        while at < self.order.len() && self.values[self.order[at]] != FREE {
            at += 1;
        }
        if at == self.order.len() {
            if self.epic && self.untaken.iter().any(|&u| u > 0) {
                return Ok(true);
            }
            return found(self.components());
        }
        let var = self.order[at];
        let a = self.variables[var].0;
        for v in 0..self.y.size(a as u32) as u32 {
            let mark = self.trail.len();
            if self.assign(var, v) && !self.run(at + 1, found)? {
                self.undo(mark);
                return Ok(false);
            }
            self.undo(mark);
        }
        Ok(true)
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

/// Calls `found` on each natural map `x ⇒ y` satisfying `options`, in the
/// search order, until it returns `false`.
fn search(
    c: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    found: &mut dyn FnMut(NaturalMap) -> Result<bool>,
) -> Result<()> {
    prepare(c, x, y, options)?;
    let objects = c.category().object_count() as u32;
    if options.iso && (0..objects).any(|a| x.size(a) != y.size(a)) {
        return Ok(());
    }
    let mut s = Search::new(x, y, options);
    for &(a, e, v) in &options.initial {
        let var = s.offsets[a as usize] + e as usize;
        if !s.assign(var, v) {
            return Ok(());
        }
    }
    let monic = s.monic;
    let epic = s.epic;
    s.run(0, &mut |components| {
        let map = NaturalMap::new(Arc::clone(x), Arc::clone(y), components)?;
        if !satisfies(&map, monic, epic, options) {
            return Err(Error::UniversalPropertyFails(
                "a found homomorphism violates its constraints",
            ));
        }
        found(map)
    })?;
    Ok(())
}

/// Whether a natural map satisfies the constraints (checked again on each
/// result).
fn satisfies(map: &NaturalMap, monic: bool, epic: bool, options: &SearchOptions) -> bool {
    let components = map.components();
    let range = map.range();
    let injective = |a: usize| {
        let mut seen = vec![false; range.size(a as u32)];
        components[a]
            .iter()
            .all(|&v| !std::mem::replace(&mut seen[v as usize], true))
    };
    let surjective = |a: usize| {
        let mut seen = vec![false; range.size(a as u32)];
        for &v in &components[a] {
            seen[v as usize] = true;
        }
        seen.iter().all(|&s| s)
    };
    (0..components.len()).all(|a| (!monic || injective(a)) && (!epic || surjective(a)))
        && options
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
    let mut out = None;
    search(c, x, y, options, &mut |map| {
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
    let mut out = Vec::new();
    let mut overflow = false;
    search(c, x, y, options, &mut |map| {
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
