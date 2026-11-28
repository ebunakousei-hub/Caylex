//! The depth-first search for compatible families, shared by the limits,
//! right Kan extensions and natural transformations of [`crate::Copresheaf`]
//! and by the constrained homomorphism search of `caylex-cap`.
//!
//! **The problem.** Variables `0..n`, variable `u` taking values in
//! `0..sizes[u]`, and arcs `(from, to, i)` with maps `maps[i]`. A *family*
//! assigns a value to every variable with `maps[i][value(from)] =
//! value(to)` on every arc ([`Problem`]).
//!
//! **The search** ([`Search`]) is a depth-first search with an explicit
//! stack (its depth is not limited by the thread's stack).
//!
//! - *Order.* It branches on the first unassigned variable of a given
//!   order of the variables (for example the natural order, or
//!   [`Problem::breadth_first_order`]) and tries its values in increasing
//!   order.
//! - *Propagation.* Assigning `v` to `u` forces `maps[i][v]` on the far end
//!   of every arc `(u, w, i)`, and every arc whose ends are both assigned is
//!   checked when the second end is.
//! - *Candidates.* The values of the branching variable `u` are those of
//!   the smallest of these lists, in increasing order: the preimage
//!   `maps[i]⁻¹(value(w))` for each arc `(u, w, i)` with `w ≠ u` assigned,
//!   the fixed points of `maps[i]` for each loop `(u, u, i)`, and all of
//!   `0..sizes[u]`. Every value outside the list chosen fails on its arc as
//!   soon as it is assigned (the arc is checked then; a loop is an arc into
//!   `u` too), so the families found and their order are those of trying
//!   every value. (An assigned variable has forced the far ends of all its
//!   outgoing arcs, so an unassigned variable has no assigned neighbour on
//!   an arc into it other than itself.)
//! - *Pruning* ([`Prune`]). A caller's constraint is told of every
//!   assignment and every undo, and may reject a value before it is
//!   assigned, reject the assignment once it is recorded, or reject a
//!   complete family. Its conditions must be necessary for the families
//!   wanted; then pruning drops only branches without them.
//!
//! **What it finds (proof).** Whether an assignment succeeds does not depend
//! on the order in which the forced values are processed: it succeeds iff
//! the values forced from it along the arcs are consistent with each other
//! and with those already assigned, satisfy every arc between assigned
//! variables, and pass the constraint. Every forced value is processed
//! unless a failure stops the propagation first, and each kind of failure
//! (a variable forced twice differently, an arc checked at its second end,
//! a rejected value) is met whichever order the values are processed in,
//! provided the constraint's rejections are monotone (once an assignment
//! is rejected, adding more assignments does not lift the rejection), as
//! the constraints here are. So the search explores the tree of the
//! lexicographic order of the families, read in the given order of the
//! variables: the families come out in increasing lexicographic order of
//! their values in that order, each once (two families part at a branching
//! variable, where they take different values).
use std::cell::OnceCell;
use std::convert::Infallible;

/// Lists indexed by number, in one array (`items[start[k]..start[k + 1]]`).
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

/// The maps of a family problem, with the preimage of every value under
/// each of them, and the fixed points of those that are endomaps (both
/// listed on first use, so a search that never needs them does not pay
/// for them).
pub struct ArcMaps<'a> {
    maps: Vec<&'a [u32]>,
    ranges: Vec<usize>,
    /// `maps[i]⁻¹(w)`, increasing, as list `w` of `preimages[i]`.
    preimages: Vec<OnceCell<Lists<u32>>>,
    /// The `v` with `maps[i][v] = v`, increasing.
    fixed: Vec<OnceCell<Vec<u32>>>,
}

impl<'a> ArcMaps<'a> {
    /// The maps `maps[i].0: 0..maps[i].0.len() → 0..maps[i].1` (each value
    /// below its range size).
    pub fn new(maps: impl IntoIterator<Item = (&'a [u32], usize)>) -> Self {
        let (maps, ranges): (Vec<&[u32]>, Vec<usize>) = maps.into_iter().unzip();
        Self {
            preimages: maps.iter().map(|_| OnceCell::new()).collect(),
            fixed: maps.iter().map(|_| OnceCell::new()).collect(),
            maps,
            ranges,
        }
    }
    /// `maps[i]`.
    #[inline]
    pub fn map(&self, i: usize) -> &'a [u32] {
        self.maps[i]
    }
    /// The preimage lists of `maps[i]`.
    #[inline]
    fn preimages(&self, i: usize) -> &Lists<u32> {
        self.preimages[i].get_or_init(|| {
            let map = self.maps[i];
            Lists::new(
                self.ranges[i],
                map.iter().enumerate().map(|(v, &w)| (w as usize, v as u32)),
            )
        })
    }
    /// `maps[i]⁻¹(w)`, increasing.
    #[inline]
    pub fn preimage(&self, i: usize, w: u32) -> &[u32] {
        self.preimages(i).get(w as usize)
    }
    /// The fixed points of `maps[i]` (the values `v` with `maps[i][v] =
    /// v`), increasing.
    pub fn fixed_points(&self, i: usize) -> &[u32] {
        self.fixed[i].get_or_init(|| {
            let map = self.maps[i];
            (0..map.len() as u32)
                .filter(|&v| map[v as usize] == v)
                .collect()
        })
    }
}

/// The variables and arcs of a family problem (see the module
/// documentation).
pub struct Problem<'m> {
    sizes: Vec<usize>,
    maps: &'m ArcMaps<'m>,
    /// The arcs out of each variable `(to, map)`, and into it `(from,
    /// map)`, each in the order the arcs were given.
    out_arcs: Lists<(u32, u32)>,
    in_arcs: Lists<(u32, u32)>,
}

impl<'m> Problem<'m> {
    /// Variable `u` takes values in `0..sizes[u]`; each arc `(from, to, i)`
    /// asks for `maps.map(i)[value(from)] = value(to)` (so `maps.map(i)`
    /// must be defined on `0..sizes[from]`, with values below
    /// `sizes[to]`).
    pub fn new(
        sizes: Vec<usize>,
        maps: &'m ArcMaps<'m>,
        arcs: impl Iterator<Item = (usize, usize, u32)> + Clone,
    ) -> Self {
        let n = sizes.len();
        let out_arcs = Lists::new(n, arcs.clone().map(|(u, w, i)| (u, (w as u32, i))));
        let in_arcs = Lists::new(n, arcs.map(|(u, w, i)| (w, (u as u32, i))));
        Self {
            sizes,
            maps,
            out_arcs,
            in_arcs,
        }
    }
    /// The number of variables.
    pub fn len(&self) -> usize {
        self.sizes.len()
    }
    /// Whether there is no variable.
    pub fn is_empty(&self) -> bool {
        self.sizes.is_empty()
    }
    /// A breadth-first order of the variables on the undirected graph of
    /// the arcs, each connected component from its least variable (so each
    /// variable after the first of its component is adjacent to an earlier
    /// one); the neighbours of a variable are taken along its outgoing
    /// arcs, then its incoming ones, each in the order given.
    pub fn breadth_first_order(&self) -> Vec<usize> {
        let n = self.len();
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
                let next = self.out_arcs.get(v).iter().chain(self.in_arcs.get(v));
                for &(w, _) in next {
                    if !std::mem::replace(&mut seen[w as usize], true) {
                        order.push(w as usize);
                    }
                }
            }
        }
        order
    }
}

/// A constraint on the families of a [`Search`] (see the module
/// documentation). Each method may reject; the rejections must be
/// necessary for the families wanted, and monotone.
pub trait Prune {
    /// Whether `var` may take `v` (asked before it is assigned).
    fn admits(&mut self, var: usize, v: u32) -> bool {
        let _ = (var, v);
        true
    }
    /// Records the assignment `var = v`; `false` if no wanted family
    /// extends the assignment. It is recorded either way, and undone by
    /// [`Prune::unassigned`].
    fn assigned(&mut self, var: usize, v: u32) -> bool {
        let _ = (var, v);
        true
    }
    /// Undoes [`Prune::assigned`] of `var = v`.
    fn unassigned(&mut self, var: usize, v: u32) {
        let _ = (var, v);
    }
    /// Whether a complete family is wanted.
    fn complete(&self) -> bool {
        true
    }
}

/// No constraint: every family is wanted.
pub struct NoPruning;
impl Prune for NoPruning {}

const FREE: u32 = u32::MAX;

/// A frame of the depth-first search: the variable branched on, its
/// position in the order, the candidates still to try (`next..end`: the
/// values themselves, or positions in `list`), and the trail length before
/// it was assigned.
struct Frame<'p> {
    var: usize,
    position: usize,
    next: usize,
    end: usize,
    list: Option<&'p [u32]>,
    mark: usize,
}

/// The arcs of each variable, read from a [`Problem`] once (the search
/// reads them through these slices only).
struct Arcs<'p> {
    start: &'p [usize],
    items: &'p [(u32, u32)],
}

impl<'p> Arcs<'p> {
    fn of(lists: &'p Lists<(u32, u32)>) -> Self {
        Self {
            start: &lists.start,
            items: &lists.items,
        }
    }
    #[inline]
    fn get(&self, var: usize) -> &'p [(u32, u32)] {
        &self.items[self.start[var]..self.start[var + 1]]
    }
}

/// The depth-first search of the families of a [`Problem`] (see the module
/// documentation).
pub struct Search<'p, P> {
    problem: &'p Problem<'p>,
    /// The maps, the arcs out of and into each variable, and the sizes, as
    /// in `problem` (copied out of it, so that the hot loops read plain
    /// slices: the preimage lists in [`ArcMaps`] are filled lazily, behind
    /// a cell).
    maps: Vec<&'p [u32]>,
    out_arcs: Arcs<'p>,
    in_arcs: Arcs<'p>,
    order: Vec<usize>,
    values: Vec<u32>,
    trail: Vec<usize>,
    /// Scratch stack of [`Self::assign`].
    pending: Vec<(usize, u32)>,
    prune: P,
}

impl<'p, P: Prune> Search<'p, P> {
    /// The search branching in `order` (a permutation of the variables).
    pub fn new(problem: &'p Problem<'p>, order: Vec<usize>, prune: P) -> Self {
        debug_assert_eq!(order.len(), problem.len(), "an order of the variables");
        Self {
            problem,
            maps: problem.maps.maps.clone(),
            out_arcs: Arcs::of(&problem.out_arcs),
            in_arcs: Arcs::of(&problem.in_arcs),
            order,
            values: vec![FREE; problem.len()],
            trail: Vec::new(),
            pending: Vec::new(),
            prune,
        }
    }
    /// The search branching in the natural order of the variables.
    pub fn in_natural_order(problem: &'p Problem<'p>, prune: P) -> Self {
        Self::new(problem, (0..problem.len()).collect(), prune)
    }
    /// The constraint.
    pub fn prune(&self) -> &P {
        &self.prune
    }

    /// Assigns `v` to `var` and propagates along the arcs; `false` on a
    /// conflict or a rejection (see the module documentation). An
    /// assignment made before [`Self::run`] (an initial value) is kept by
    /// it; after a `false`, nothing more should be assigned.
    pub fn assign(&mut self, var: usize, v: u32) -> bool {
        self.pending.clear();
        self.pending.push((var, v));
        while let Some((var, v)) = self.pending.pop() {
            match self.values[var] {
                FREE => {}
                w if w == v => continue,
                _ => return false,
            }
            if !self.prune.admits(var, v) {
                return false;
            }
            self.values[var] = v;
            self.trail.push(var);
            if !self.prune.assigned(var, v) {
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

    /// Undoes the assignments made since the trail had length `mark`.
    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let var = self.trail.pop().expect("the trail is longer than the mark");
            self.prune.unassigned(var, self.values[var]);
            self.values[var] = FREE;
        }
    }

    /// The frame branching on the free variable `var` at `position` of the
    /// order (see the candidates in the module documentation).
    fn frame(&self, var: usize, position: usize) -> Frame<'p> {
        let maps: &'p ArcMaps<'p> = self.problem.maps;
        let mut best: (Option<&'p [u32]>, usize) = (None, self.problem.sizes[var]);
        for &(to, i) in self.out_arcs.get(var) {
            let i = i as usize;
            let list = if to as usize == var {
                maps.fixed_points(i)
            } else {
                let w = self.values[to as usize];
                if w == FREE {
                    continue;
                }
                maps.preimage(i, w)
            };
            if list.len() < best.1 {
                best = (Some(list), list.len());
            }
        }
        Frame {
            var,
            position,
            next: 0,
            end: best.1,
            list: best.0,
            mark: self.trail.len(),
        }
    }

    /// Calls `found` on each family (its values by variable) in the order
    /// of the search, until it returns `Ok(false)` or an error (returned).
    pub fn try_run<E>(
        &mut self,
        mut found: impl FnMut(&[u32]) -> Result<bool, E>,
    ) -> Result<(), E> {
        let n = self.order.len();
        let mut stack: Vec<Frame<'p>> = Vec::new();
        let mut at = 0;
        loop {
            while at < n && self.values[self.order[at]] != FREE {
                at += 1;
            }
            if at == n {
                if self.prune.complete() && !found(&self.values)? {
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
                let v = match frame.list {
                    Some(list) => list[frame.next],
                    None => frame.next as u32,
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

    /// [`Self::try_run`] with a `found` that cannot fail.
    pub fn run(&mut self, mut found: impl FnMut(&[u32]) -> bool) {
        let done: Result<(), Infallible> = self.try_run(|values| Ok(found(values)));
        let Ok(()) = done;
    }
}
