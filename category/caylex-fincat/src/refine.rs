//! Partition refinement directly on a finite category, for the engine's
//! canonical search (category/docs/architecture.md §2.2).
//!
//! **Points.** The search acts on the `o + m` points `0..o` (objects) and
//! `o..o + m` (morphisms, `f` at `o + f`). `Aut(C)` acts faithfully on
//! them, so the group is found on this degree. Until canonical-code
//! version 1 the search ran on a digraph with an extra vertex for every
//! composable pair of non-identity morphisms (up to `m²` more points); see
//! `category/docs/performance-2026-11-27.md` for the measurements behind
//! the change.
//!
//! **Initial colours.** The rank, among the values that occur, of an
//! isomorphism invariant of each point: for an object, its out-degree,
//! in-degree and `|End(c)|`; for a morphism `f: a -> b`, whether it is an
//! identity, `|C(a, b)|`, whether it is invertible, and for an endomorphism
//! the index and period of its powers (`f^(i+p) = f^i` with `i ≥ 1` and
//! `p ≥ 1` least). Isomorphisms of categories preserve every one of these,
//! and ranks are taken among the values of the category itself, so
//! isomorphic categories get corresponding colours. Colours only guide the
//! search: the leaf code ([`CategoryRefiner::append_code`]) describes the
//! whole category, so it is a complete invariant whatever the colours.
//!
//! **Refinement.** Let `T` be the triples `(f, g, f ; g)` with `f`, `g` not
//! identities. Every cell carries a label (below). Each point `y` carries
//! the sum of `H(position, pattern, labels of the other two entries)` over
//! the triples it occurs in, one term per position it occupies, where
//! `pattern` records which of the three entries are equal; plus terms for
//! `dom` and `cod` (a morphism sees the labels of its endpoints, an object
//! those of the morphisms leaving and arriving). `H` is a fixed 64-bit
//! mixing function. Cells are split by this sum until it is constant on
//! every cell. The fixpoint is the colour refinement of the triple
//! hypergraph, which is at least as fine as that of the old digraph
//! encoding (whose triple vertices could not see equal entries).
//!
//! **Labels and equivariance.** At the root, labels are cell numbers. When
//! a cell splits, its largest part (the first of equal sizes) keeps the
//! label and every other part gets the next fresh label (Hopcroft's rule,
//! so a point is relabelled `O(log n)` times per path). A node starts from
//! the labels and sums its parent ended with, then relabels the one cell
//! that individualization split. Labels, sums, the order in which cells
//! are split (by cell number) and the trace are therefore functions of the
//! category and of the sequence of individualized cells, computed by the
//! same rule on both sides of any relabelling: the refinement commutes
//! with relabelling (is equivariant). A collision of `H` can only make it
//! coarser, never wrong.
//!
//! **Cost.** The root computes the sums once, `O(o + m + P)` for `P`
//! composable pairs. After that, when a point is relabelled only the terms
//! of the triples containing it change, `O(1 + deg)` for its degree in
//! `T`, and a node costs `O(o + m)` to restore its parent's state plus
//! these updates. The parent's state is kept for the current path, up to a
//! fixed memory budget ([`SNAPSHOT_BUDGET_BYTES`]); deeper nodes (the same
//! depth on every path, so still equivariant) start from scratch.
use crate::analysis::FunctorMap;
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use caylex_backtrack::{Partition, RefinementContext, Refiner, Side, TraceEvent};
use caylex_permutation::Permutation;
use std::sync::Mutex;

/// Positions in a triple, then the arcs to and from objects.
const FIRST: usize = 0;
const SECOND: usize = 1;
const RESULT: usize = 2;
const DOM: usize = 3 * 8;
const COD: usize = 4 * 8;
const OUT: usize = 5 * 8;
const IN: usize = 6 * 8;
const KINDS: usize = 7 * 8;
const TAG_COLOR: u32 = 0;
const TAG_TRIPLE: u32 = 1;
/// First word of every leaf code.
const CODE_TAG: u64 = 0xCA7E_60E1_0000_0002;
/// Memory for the parents' states on the current search path.
pub(crate) const SNAPSHOT_BUDGET_BYTES: usize = 64 << 20;

/// SplitMix64's finalizer, a bijection of `u64`.
const fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
const SALT: [u64; KINDS] = {
    let mut salt = [0; KINDS];
    let mut i = 0;
    while i < KINDS {
        salt[i] = mix(0x9E37_79B9_7F4A_7C15_u64.wrapping_mul(i as u64 + 1));
        i += 1;
    }
    salt
};
/// `H(kind, x, y)`: injective in `(x, y)` for a fixed kind.
fn term(kind: usize, x: u32, y: u32) -> u64 {
    mix((u64::from(x) << 32 | u64::from(y)) ^ SALT[kind])
}
/// Which entries of a triple `(f, g, h)` are equal.
fn pattern(f: u32, g: u32, h: u32) -> usize {
    usize::from(f == g) | (usize::from(h == f) << 1) | (usize::from(h == g) << 2)
}
/// The term of position `i` of a triple with pattern `p` whose entries
/// have labels `l`: it depends on the labels of the other two positions.
fn position_term(i: usize, p: usize, l: [u32; 3]) -> u64 {
    let (x, y) = match i {
        FIRST => (l[SECOND], l[RESULT]),
        SECOND => (l[FIRST], l[RESULT]),
        _ => (l[FIRST], l[SECOND]),
    };
    term(i * 8 + p, x, y)
}

/// The refiner of a category (see the module documentation).
pub(crate) struct CategoryRefiner<'a> {
    category: &'a ValidatedFinCat,
    /// Initial colour of every point.
    colors: Vec<u32>,
    /// `factors[factor_start[h]..factor_start[h + 1]]` lists the pairs of
    /// non-identity morphisms `(f, g)` with `f ; g = h`.
    factor_start: Vec<usize>,
    factors: Vec<(u32, u32)>,
    /// How many states of the current path are kept.
    max_depth: usize,
    path: Mutex<Vec<Snapshot>>,
}

/// The state a node ended with, for its children.
struct Snapshot {
    /// The partition's checkpoint at the end of the node.
    checkpoint: usize,
    /// The cell of every point then.
    cells: Vec<u32>,
    labels: Vec<u32>,
    hash: Vec<u64>,
    next_label: u32,
}

/// Scratch of one refinement call.
struct State {
    /// The label of the cell of each point, as the sums currently assume.
    /// Distinct cells have distinct labels.
    labels: Vec<u32>,
    next_label: u32,
    hash: Vec<u64>,
    keys: Vec<u32>,
    /// Points whose sum changed since the last split, without repeats.
    changed: Vec<u32>,
    is_changed: Vec<bool>,
}
impl State {
    fn add(&mut self, point: u32, plus: u64, minus: u64) {
        let h = &mut self.hash[point as usize];
        *h = h.wrapping_add(plus).wrapping_sub(minus);
        if !std::mem::replace(&mut self.is_changed[point as usize], true) {
            self.changed.push(point);
        }
    }
    fn fresh_label(&mut self) -> u32 {
        let label = self.next_label;
        self.next_label += 1;
        label
    }
}

impl<'a> CategoryRefiner<'a> {
    pub(crate) fn new(category: &'a ValidatedFinCat) -> Result<Self> {
        let (o, m) = (category.object_count(), category.morphism_count());
        let n = o + m;
        // Labels stay below `n` plus the number of splits on a path, `2n`.
        if 2 * n > u32::MAX as usize {
            return Err(Error::TooLarge(n));
        }
        let mut factor_start = vec![0usize; m + 1];
        for_each_triple(category, |_, _, h| factor_start[h as usize + 1] += 1);
        for h in 0..m {
            factor_start[h + 1] += factor_start[h];
        }
        let mut cursor = factor_start[..m].to_vec();
        let mut factors = vec![(0, 0); factor_start[m]];
        for_each_triple(category, |f, g, h| {
            factors[cursor[h as usize]] = (f, g);
            cursor[h as usize] += 1;
        });
        let snapshot_bytes = n * (2 * size_of::<u32>() + size_of::<u64>()) + 64;
        Ok(Self {
            category,
            colors: initial_colors(category),
            factor_start,
            factors,
            max_depth: (SNAPSHOT_BUDGET_BYTES / snapshot_bytes).max(1),
            path: Mutex::new(Vec::new()),
        })
    }
    /// Keeps at most `depth` (at least one) parent states on the path.
    pub(crate) fn keep_depth(&mut self, depth: usize) {
        self.max_depth = depth.max(1);
    }
    fn point(&self, f: u32) -> u32 {
        self.category.object_count() as u32 + f
    }

    /// The state for `labels`, with every sum computed from scratch.
    fn state_from_scratch(&self, labels: Vec<u32>) -> State {
        let c = self.category;
        let o = c.object_count() as u32;
        let n = labels.len();
        let mut hash = vec![0u64; n];
        for f in 0..c.morphism_count() as u32 {
            let (fp, a, b) = ((o + f) as usize, c.dom(f) as usize, c.cod(f) as usize);
            hash[fp] = hash[fp]
                .wrapping_add(term(DOM, labels[a], 0))
                .wrapping_add(term(COD, labels[b], 0));
            hash[a] = hash[a].wrapping_add(term(OUT, labels[fp], 0));
            hash[b] = hash[b].wrapping_add(term(IN, labels[fp], 0));
        }
        for_each_triple(c, |f, g, h| {
            let points = [o + f, o + g, o + h];
            let l = points.map(|w| labels[w as usize]);
            let p = pattern(f, g, h);
            for (i, &w) in points.iter().enumerate() {
                hash[w as usize] = hash[w as usize].wrapping_add(position_term(i, p, l));
            }
        });
        State {
            labels,
            next_label: n as u32,
            hash,
            keys: vec![0; n],
            changed: Vec::new(),
            is_changed: vec![false; n],
        }
    }

    /// Relabels point `v` from `labels[v]` to `new` in the sums, marking
    /// every point whose sum changes.
    fn relabel(&self, v: u32, new: u32, state: &mut State) {
        let c = self.category;
        let o = c.object_count() as u32;
        let old = state.labels[v as usize];
        if v < o {
            for &f in c.leaving(v) {
                state.add(o + f, term(DOM, new, 0), term(DOM, old, 0));
            }
            for &f in c.arriving(v) {
                state.add(o + f, term(COD, new, 0), term(COD, old, 0));
            }
            state.labels[v as usize] = new;
            return;
        }
        let f = v - o;
        state.add(c.dom(f), term(OUT, new, 0), term(OUT, old, 0));
        state.add(c.cod(f), term(IN, new, 0), term(IN, old, 0));
        // Each triple containing `f` once, whatever positions it occupies.
        // The term of a position changes iff `v` occupies another one.
        let triple = |x: u32, y: u32, z: u32, state: &mut State| {
            let p = pattern(x, y, z);
            let points = [o + x, o + y, o + z];
            let before = points.map(|w| {
                if w == v {
                    old
                } else {
                    state.labels[w as usize]
                }
            });
            let mut after = before;
            for i in 0..3 {
                if points[i] == v {
                    after[i] = new;
                }
            }
            for i in 0..3 {
                if points[(i + 1) % 3] == v || points[(i + 2) % 3] == v {
                    state.add(
                        points[i],
                        position_term(i, p, after),
                        position_term(i, p, before),
                    );
                }
            }
        };
        if !c.is_identity(f) {
            for (&g, &h) in c.leaving(c.cod(f)).iter().zip(c.row_of(f)) {
                if !c.is_identity(g) {
                    triple(f, g, h, state);
                }
            }
            for &e in c.arriving(c.dom(f)) {
                if e != f && !c.is_identity(e) {
                    triple(e, f, c.compose(e, f), state);
                }
            }
        }
        let factors =
            &self.factors[self.factor_start[f as usize]..self.factor_start[f as usize + 1]];
        for &(x, y) in factors {
            if x != f && y != f {
                triple(x, y, f, state);
            }
        }
        state.labels[v as usize] = new;
    }

    /// Splits the cells of `dirty` (sorted, distinct) by their sums,
    /// tracing every split, and returns `false` if the trace rejects it.
    /// The points of all parts but the largest are pushed to `moved` with
    /// their fresh labels.
    fn split(
        &self,
        partition: &mut Partition,
        dirty: &[usize],
        state: &mut State,
        moved: &mut Vec<(u32, u32)>,
        context: &mut RefinementContext<'_>,
    ) -> bool {
        let mut parts = Vec::new();
        let mut members: Vec<(u64, u32)> = Vec::new();
        for &cell in dirty {
            let points = partition.cell(cell);
            let first = state.hash[points[0] as usize];
            if points.iter().all(|&w| state.hash[w as usize] == first) {
                continue;
            }
            // `Partition` splits by `u32` keys; the rank of each sum in its
            // cell orders the parts exactly as the sums would.
            members.clear();
            members.extend(points.iter().map(|&w| (state.hash[w as usize], w)));
            members.sort_unstable();
            let mut rank = 0u32;
            for i in 0..members.len() {
                if i > 0 && members[i].0 != members[i - 1].0 {
                    rank += 1;
                }
                state.keys[members[i].1 as usize] = rank;
            }
            partition.split_by_key_into(cell, &state.keys, &mut parts);
            let mut largest = 0;
            for (i, &part) in parts.iter().enumerate() {
                if partition.cell(part).len() > partition.cell(parts[largest]).len() {
                    largest = i;
                }
            }
            for (i, &part) in parts.iter().enumerate() {
                let points = partition.cell(part);
                if !context.emit(TraceEvent::ColorCount {
                    tag: TAG_TRIPLE,
                    cell: part,
                    color: state.hash[points[0] as usize],
                    count: points.len() as u32,
                }) {
                    return false;
                }
                if i != largest {
                    let label = state.fresh_label();
                    moved.extend(points.iter().map(|&w| (w, label)));
                }
            }
        }
        true
    }

    /// The starting state of a node: from scratch at the root and below the
    /// kept depth, otherwise its parent's final state, with the cell split
    /// by individualization to be relabelled. The parent's state is checked
    /// exactly against the partition; a mismatch means the engine called
    /// the refiner in an unexpected order, and is an error.
    fn start(
        &self,
        partition: &Partition,
        root: bool,
        path: &mut Vec<Snapshot>,
    ) -> caylex_core::Result<(State, Vec<(u32, u32)>)> {
        let n = self.colors.len();
        let cells = || (0..n as u32).map(|v| partition.cell_of(v) as u32).collect();
        if root {
            path.clear();
            return Ok((self.state_from_scratch(cells()), Vec::new()));
        }
        let checkpoint = partition.checkpoint();
        while path.last().is_some_and(|s| s.checkpoint >= checkpoint) {
            path.pop();
        }
        let lost =
            || caylex_core::Error::Verification("category refiner lost its path state".into());
        let Some(parent) = path.last() else {
            return Err(lost());
        };
        if parent.checkpoint + 1 != checkpoint {
            // Only a node below the kept depth has no parent state.
            return if path.len() == self.max_depth {
                Ok((self.state_from_scratch(cells()), Vec::new()))
            } else {
                Err(lost())
            };
        }
        let Some((start, new_start, length)) = partition.splits_since(parent.checkpoint).next()
        else {
            return Err(lost());
        };
        let consistent = new_start == start + 1
            && (0..n as u32).all(|v| {
                let (now, then) = (partition.cell_of(v) as u32, parent.cells[v as usize]);
                now == then || (then as usize == start && now as usize == new_start)
            });
        if !consistent {
            return Err(lost());
        }
        let mut state = State {
            labels: parent.labels.clone(),
            next_label: parent.next_label,
            hash: parent.hash.clone(),
            keys: vec![0; n],
            changed: Vec::new(),
            is_changed: vec![false; n],
        };
        // Hopcroft's rule on the split `{v} | rest`: the rest keeps the
        // label unless both parts are single points.
        let label = state.fresh_label();
        let moved = if length > 2 {
            vec![(partition.cell(start)[0], label)]
        } else {
            vec![(partition.cell(new_start)[0], label)]
        };
        Ok((state, moved))
    }
}

/// Calls `visit(f, g, f ; g)` for every composable pair of non-identity
/// morphisms, in table order.
fn for_each_triple(c: &ValidatedFinCat, mut visit: impl FnMut(u32, u32, u32)) {
    for f in 0..c.morphism_count() as u32 {
        if c.is_identity(f) {
            continue;
        }
        for (&g, &h) in c.leaving(c.cod(f)).iter().zip(c.row_of(f)) {
            if !c.is_identity(g) {
                visit(f, g, h);
            }
        }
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

impl Refiner for CategoryRefiner<'_> {
    fn degree(&self) -> usize {
        self.colors.len()
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn supports_canonicalization(&self) -> bool {
        true
    }
    fn memory_bytes(&self) -> usize {
        let path = self.path.lock().map_or(0, |path| path.len());
        self.colors.len() * size_of::<u32>()
            + self.factors.len() * size_of::<(u32, u32)>()
            + self.factor_start.len() * size_of::<usize>()
            + path * self.colors.len() * (2 * size_of::<u32>() + size_of::<u64>())
    }
    fn refine(
        &self,
        partition: &mut Partition,
        side: Side,
        context: &mut RefinementContext<'_>,
    ) -> bool {
        // The engine calls `try_refine`; this is for other callers.
        self.try_refine(partition, side, context).unwrap_or(false)
    }
    fn try_refine(
        &self,
        partition: &mut Partition,
        _side: Side,
        context: &mut RefinementContext<'_>,
    ) -> caylex_core::Result<bool> {
        let root = context.is_root();
        if root && !context.split_by_labels(partition, &self.colors, TAG_COLOR) {
            return Ok(false);
        }
        let mut path = self.path.lock().unwrap_or_else(|e| e.into_inner());
        let (mut state, mut moved) = self.start(partition, root, &mut path)?;
        // From scratch (no relabelling pending), every cell is to be split.
        let mut dirty: Vec<usize> = if moved.is_empty() {
            partition.cells().collect()
        } else {
            Vec::new()
        };
        loop {
            for &(v, label) in &moved {
                self.relabel(v, label, &mut state);
            }
            for &v in &state.changed {
                state.is_changed[v as usize] = false;
                dirty.push(partition.cell_of(v));
            }
            state.changed.clear();
            dirty.sort_unstable();
            dirty.dedup();
            dirty.retain(|&cell| partition.cell(cell).len() > 1);
            if dirty.is_empty() || partition.is_discrete() {
                break;
            }
            moved.clear();
            if !self.split(partition, &dirty, &mut state, &mut moved, context) {
                return Ok(false);
            }
            dirty.clear();
        }
        // Children need this state only while the partition is not discrete.
        if !partition.is_discrete() && path.len() < self.max_depth {
            path.push(Snapshot {
                checkpoint: partition.checkpoint(),
                cells: (0..self.colors.len() as u32)
                    .map(|v| partition.cell_of(v) as u32)
                    .collect(),
                labels: state.labels,
                hash: state.hash,
                next_label: state.next_label,
            });
        }
        Ok(true)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        let c = self.category;
        let o = c.object_count();
        let images = p.images();
        if images.len() != self.colors.len()
            || images[..o].iter().any(|&x| x as usize >= o)
            || images[o..].iter().any(|&x| (x as usize) < o)
        {
            return false;
        }
        FunctorMap::from_vertices(c, images).is_isomorphism(c, c)
    }
    /// The whole category in the order `order` (position `i` holds point
    /// `order[i]`): the counts; for each point in order its kind, and for a
    /// morphism whether it is an identity and the positions of its
    /// endpoints; then for each morphism `f` in order the positions of
    /// `f ; g` for `g` leaving `cod f`, taken by increasing position (two
    /// per word). Every part's length is fixed by the parts before it, so
    /// the code determines the category up to the order of its points.
    fn append_code(&self, order: &[u32], _side: Side, out: &mut Vec<u64>) {
        let c = self.category;
        let o = c.object_count() as u32;
        let mut position = vec![0u32; order.len()];
        for (i, &v) in order.iter().enumerate() {
            position[v as usize] = i as u32;
        }
        out.extend([CODE_TAG, u64::from(o), c.morphism_count() as u64]);
        for &v in order {
            if v < o {
                out.push(0);
            } else {
                let f = v - o;
                out.extend([
                    1 + u64::from(c.is_identity(f)),
                    u64::from(position[c.dom(f) as usize]),
                    u64::from(position[c.cod(f) as usize]),
                ]);
            }
        }
        let sorted: Vec<Vec<u32>> = (0..o)
            .map(|b| {
                let mut list = c.leaving(b).to_vec();
                list.sort_unstable_by_key(|&g| position[self.point(g) as usize]);
                list
            })
            .collect();
        let mut pending: Option<u32> = None;
        for &v in order {
            if v < o {
                continue;
            }
            let f = v - o;
            for &g in &sorted[c.cod(f) as usize] {
                let h = position[self.point(c.compose(f, g)) as usize];
                match pending.take() {
                    None => pending = Some(h),
                    Some(first) => out.push(u64::from(first) << 32 | u64::from(h)),
                }
            }
        }
        if let Some(first) = pending {
            out.push(u64::from(first) << 32 | u64::from(u32::MAX));
        }
    }
}
