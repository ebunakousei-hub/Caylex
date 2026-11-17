//! Maximal strong modules of a vertex- and arc-coloured digraph.
//!
//! The *label* of an ordered pair `(x, y)` of distinct vertices is the pair
//! (colours of the arcs `x -> y`, colours of the arcs `y -> x`); the label of
//! `(y, x)` is its reverse. A *module* is a vertex set `M` such that every
//! outside vertex `z` has one label towards all of `M`. Loops and vertex
//! colours belong to the vertices and play no part. This is a reversible
//! 2-structure, and the theory of Ehrenfeucht and Rozenberg applies: the
//! strong modules (those overlapping no module) form a tree, the maximal
//! proper strong modules `M_1, …, M_k` (`k >= 2`) partition the vertices of a
//! digraph with at least two vertices, and the quotient on them is
//!
//! * **complete**: all pairs `(M_i, M_j)` carry one symmetric label `L`;
//! * **linear**: for an order of the `M_i`, every pair `(M_i, M_j)` with
//!   `i < j` carries one label `r` different from its reverse; or
//! * **prime**: the quotient has no nontrivial module (`k >= 3`).
//!
//! Weakly connected components are the complete case with the empty label,
//! and the caller handles them (and twins) first.
//!
//! **`P(v)` and the forcing graph.** As in the undirected `modules`, `P(v)`
//! is the partition of the other vertices into the maximal modules not
//! containing `v`, reached by partition refinement where a pivot `x` splits
//! a class by the labels of `(x, y)`. A class `Y` *forces* a class `X` when
//! some vertex of `Y` distinguishes `v` from `X` (both are modules, so one
//! representative pair decides it). The modules containing `v` are `{v}` with
//! the unions of classes closed under forcing (Ehrenfeucht, Gabow, McConnell
//! and Sullivan). Along the path of strong modules `V = N_0 ⊃ N_1 ⊃ … ⊃ {v}`
//! the classes split into levels: the siblings of `N_{i+1}` inside `N_i` (one
//! class each at a prime node, their union at a complete node, the unions
//! before and after `N_{i+1}` at a linear node). A class forces only classes
//! of its own or a deeper level, and every class of level 0 forces all
//! deeper ones, so the level-0 classes are exactly the classes of the
//! source components of the forcing graph. One source component with two or
//! more classes is a prime root, whose maximal strong modules are those
//! classes and `N_1`, the rest. A single source class, or two, leaves a
//! complete or a linear root, decided by the label from `v` to the class.
//!
//! **Complete and linear roots.** The children of a complete root with label
//! `L` are the connected components of the relation "label is not `L`"
//! (a child splitting into two parts joined by `L` alone would not be
//! strong). In a linear root with label `r`, a vertex of child `C_i` has
//! label `r` towards every vertex of a later child, plus fewer than `|C_i|`
//! inside its own; so sorting by the number of such pairs lists the children
//! in order, and a prefix ends a child exactly when all pairs from it to the
//! rest carry `r`. Both depend only on the digraph, not on `v`.
use super::Adjacency;
use caylex_core::{Result, resources::checkpoint};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// The decomposition of a weakly connected, twin-free root.
pub(super) enum Root {
    /// Maximal strong modules of a prime root (at least one has two or more
    /// vertices).
    Prime(Vec<Vec<u32>>),
    /// Children pairwise joined by the symmetric label `label`.
    Complete { label: u32, parts: Vec<Vec<u32>> },
    /// Children in order; every earlier child has label `label` towards
    /// every later one.
    Linear { label: u32, parts: Vec<Vec<u32>> },
}

#[derive(Default)]
struct Mix(u64);
impl Hasher for Mix {
    fn finish(&self) -> u64 {
        super::mix64(self.0)
    }
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = super::mix64(self.0 ^ u64::from(b));
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = super::mix64(self.0 ^ x);
    }
    fn write_u32(&mut self, x: u32) {
        self.0 = super::mix64(self.0 ^ u64::from(x));
    }
    fn write_usize(&mut self, x: usize) {
        self.0 = super::mix64(self.0 ^ x as u64);
    }
}
type Fast<K> = HashMap<K, u32, BuildHasherDefault<Mix>>;

/// Ids of the labels with at most one colour each way, keyed by
/// `(forward, backward)` with `0` for no arc and `c + 1` for colour `c`: a
/// direct table when the colours are small, a hash map otherwise.
enum PackedIds {
    Table { side: usize, ids: Vec<u32> },
    Map(Fast<u64>),
}
impl PackedIds {
    /// Colours below `TABLE_SIDE - 1` use a table of at most
    /// `TABLE_SIDE^2` entries.
    const TABLE_SIDE: u32 = 64;
    fn new(largest_color: u32) -> Self {
        if largest_color < Self::TABLE_SIDE - 1 {
            let side = largest_color as usize + 2;
            Self::Table {
                side,
                ids: vec![u32::MAX; side * side],
            }
        } else {
            Self::Map(Fast::default())
        }
    }
    fn get(&self, f: u64, b: u64) -> Option<u32> {
        match self {
            Self::Table { side, ids } => {
                let k = ids[f as usize * side + b as usize];
                (k != u32::MAX).then_some(k)
            }
            Self::Map(map) => map.get(&(f | b << 32)).copied(),
        }
    }
    fn insert(&mut self, f: u64, b: u64, k: u32) {
        match self {
            Self::Table { side, ids } => ids[f as usize * *side + b as usize] = k,
            Self::Map(map) => {
                map.insert(f | b << 32, k);
            }
        }
    }
}

/// Labels of the vertex pairs joined by at least one arc, as interned ids
/// (`0` is the empty label of non-adjacent pairs).
pub(super) struct Labels {
    offsets: Vec<usize>,
    neighbors: Vec<u32>,
    keys: Vec<u32>,
    /// `inverse[k]` is the label of `(y, x)` when `(x, y)` has label `k`.
    inverse: Vec<u32>,
    /// `[outgoing count, outgoing colours…, incoming count, incoming
    /// colours…]` of each label, for canonical comparisons and codes.
    encodings: Vec<Vec<u32>>,
}
impl Labels {
    pub(super) fn new(adj: &Adjacency) -> Self {
        let n = adj.out.len();
        let mut offsets = Vec::with_capacity(n + 1);
        offsets.push(0);
        let arcs: usize = adj.out.iter().map(Vec::len).sum();
        let mut neighbors = Vec::with_capacity(2 * arcs);
        let mut keys = Vec::with_capacity(2 * arcs);
        let mut encodings: Vec<Vec<u32>> = vec![vec![0, 0]];
        // Labels with at most one colour each way (the common case) are
        // interned by a packed key; others by their encoding.
        let largest = adj.out.iter().flatten().map(|&(_, c)| c).max().unwrap_or(0);
        let mut packed = PackedIds::new(largest);
        let mut general: HashMap<Vec<u32>, u32> = HashMap::new();
        let mut buffer = Vec::new();
        for x in 0..n {
            let (out, inn) = (&adj.out[x], &adj.inn[x]);
            let (mut i, mut j) = (0, 0);
            while i < out.len() || j < inn.len() {
                let w = match (out.get(i), inn.get(j)) {
                    (Some(&(a, _)), Some(&(b, _))) => a.min(b),
                    (Some(&(a, _)), None) => a,
                    (None, Some(&(b, _))) => b,
                    (None, None) => unreachable!(),
                };
                let i0 = i;
                while i < out.len() && out[i].0 == w {
                    i += 1;
                }
                let j0 = j;
                while j < inn.len() && inn[j].0 == w {
                    j += 1;
                }
                let (forward, backward) = (&out[i0..i], &inn[j0..j]);
                let simple = forward.len() <= 1
                    && backward.len() <= 1
                    && forward.iter().chain(backward).all(|&(_, c)| c < u32::MAX);
                let encode = |buffer: &mut Vec<u32>| {
                    buffer.clear();
                    buffer.push(forward.len() as u32);
                    buffer.extend(forward.iter().map(|&(_, c)| c));
                    buffer.push(backward.len() as u32);
                    buffer.extend(backward.iter().map(|&(_, c)| c));
                };
                let key = if simple {
                    let f = forward.first().map_or(0, |&(_, c)| u64::from(c) + 1);
                    let b = backward.first().map_or(0, |&(_, c)| u64::from(c) + 1);
                    packed.get(f, b).unwrap_or_else(|| {
                        encode(&mut buffer);
                        encodings.push(buffer.clone());
                        let k = (encodings.len() - 1) as u32;
                        packed.insert(f, b, k);
                        k
                    })
                } else {
                    encode(&mut buffer);
                    if let Some(&k) = general.get(buffer.as_slice()) {
                        k
                    } else {
                        encodings.push(buffer.clone());
                        let k = (encodings.len() - 1) as u32;
                        general.insert(buffer.clone(), k);
                        k
                    }
                };
                neighbors.push(w);
                keys.push(key);
            }
            offsets.push(neighbors.len());
        }
        // Every pair is seen from both ends, so every reverse is interned,
        // and a label and its reverse are interned the same way.
        let inverse = encodings
            .iter()
            .enumerate()
            .map(|(k, e)| {
                if k == 0 {
                    return 0;
                }
                let split = 1 + e[0] as usize;
                let (forward, backward) = (&e[1..split], &e[split + 1..]);
                if forward.len() <= 1
                    && backward.len() <= 1
                    && forward.iter().chain(backward).all(|&c| c < u32::MAX)
                {
                    let f = forward.first().map_or(0, |&c| u64::from(c) + 1);
                    let b = backward.first().map_or(0, |&c| u64::from(c) + 1);
                    packed.get(b, f).expect("reverse interned")
                } else {
                    let mut reversed = e[split..].to_vec();
                    reversed.extend_from_slice(&e[..split]);
                    general[reversed.as_slice()]
                }
            })
            .collect();
        Self {
            offsets,
            neighbors,
            keys,
            inverse,
            encodings,
        }
    }
    fn n(&self) -> usize {
        self.offsets.len() - 1
    }
    fn row(&self, v: usize) -> (&[u32], &[u32]) {
        let (a, b) = (self.offsets[v], self.offsets[v + 1]);
        (&self.neighbors[a..b], &self.keys[a..b])
    }
    fn degree(&self, v: usize) -> usize {
        self.offsets[v + 1] - self.offsets[v]
    }
    /// Label of `(x, y)` for distinct `x`, `y`.
    fn label(&self, x: usize, y: u32) -> u32 {
        let (row, keys) = self.row(x);
        row.binary_search(&y).map_or(0, |i| keys[i])
    }
    pub(super) fn encoding(&self, k: u32) -> &[u32] {
        &self.encodings[k as usize]
    }
    /// The label of `(y, x)` when `(x, y)` has label `k`.
    pub(super) fn reverse(&self, k: u32) -> u32 {
        self.inverse[k as usize]
    }
}

/// Partition refinement by labels (see the undirected `modules::Refinement`
/// for the scheduling argument; a pivot here splits a class into the parts
/// of each label, one binary split per label).
struct Refinement<'a> {
    labels: &'a Labels,
    order: Vec<u32>,
    pos: Vec<u32>,
    class_of: Vec<u32>,
    start: Vec<u32>,
    end: Vec<u32>,
    moved: Vec<u32>,
    touched: Vec<u32>,
    tasks: Vec<(u32, u32)>,
    stamp: Vec<u32>,
    epoch: u32,
    /// Per label: a count, then a running offset, while a pivot is split
    /// by (all zero between pivots).
    count: Vec<u32>,
    seen: Vec<u32>,
    bucket: Vec<u32>,
    triples: Vec<(u32, u32, u32)>,
    marked: Vec<u32>,
    part: Vec<u32>,
}
impl<'a> Refinement<'a> {
    fn new(labels: &'a Labels) -> Self {
        let n = labels.n();
        Self {
            labels,
            order: (0..n as u32).collect(),
            pos: (0..n as u32).collect(),
            class_of: vec![0; n],
            start: vec![0],
            end: vec![n as u32],
            moved: vec![0],
            touched: vec![],
            tasks: vec![],
            stamp: vec![0; n],
            epoch: 0,
            count: vec![0; labels.encodings.len()],
            seen: vec![],
            bucket: vec![],
            triples: vec![],
            marked: vec![],
            part: vec![],
        }
    }
    /// Split every class by membership in `marked`, scheduling the smaller
    /// part of each split.
    fn refine_by(&mut self, marked: &[u32]) {
        for &t in marked {
            let c = self.class_of[t as usize] as usize;
            if self.end[c] - self.start[c] == 1 {
                continue;
            }
            if self.moved[c] == 0 {
                self.touched.push(c as u32);
            }
            let back = self.end[c] - 1 - self.moved[c];
            let other = self.order[back as usize];
            let here = self.pos[t as usize];
            self.order.swap(here as usize, back as usize);
            self.pos[other as usize] = here;
            self.pos[t as usize] = back;
            self.moved[c] += 1;
        }
        while let Some(c) = self.touched.pop() {
            let c = c as usize;
            let m = self.moved[c];
            self.moved[c] = 0;
            let size = self.end[c] - self.start[c];
            if m == size {
                continue;
            }
            let id = self.start.len() as u32;
            let (lo, hi) = if 2 * m <= size {
                let lo = self.end[c] - m;
                let hi = self.end[c];
                self.end[c] = lo;
                (lo, hi)
            } else {
                let lo = self.start[c];
                let hi = self.end[c] - m;
                self.start[c] = hi;
                (lo, hi)
            };
            self.start.push(lo);
            self.end.push(hi);
            self.moved.push(0);
            for &x in &self.order[lo as usize..hi as usize] {
                self.class_of[x as usize] = id;
            }
            self.tasks.push((lo, hi));
        }
    }
    /// Refine every class not containing `x` by the labels of `(x, y)`.
    fn split_by(&mut self, x: u32) {
        let own = self.class_of[x as usize];
        let (row, keys) = self.labels.row(x as usize);
        // Group the neighbours outside the own class by label (a counting
        // sort; labels in order of first appearance).
        let mut seen = std::mem::take(&mut self.seen);
        seen.clear();
        let mut total = 0u32;
        for (&w, &k) in row.iter().zip(keys) {
            if self.class_of[w as usize] != own {
                if self.count[k as usize] == 0 {
                    seen.push(k);
                }
                self.count[k as usize] += 1;
                total += 1;
            }
        }
        let mut offset = 0;
        for &k in &seen {
            let c = self.count[k as usize];
            self.count[k as usize] = offset;
            offset += c;
        }
        let mut bucket = std::mem::take(&mut self.bucket);
        bucket.clear();
        bucket.resize(total as usize, 0);
        for (&w, &k) in row.iter().zip(keys) {
            if self.class_of[w as usize] != own {
                bucket[self.count[k as usize] as usize] = w;
                self.count[k as usize] += 1;
            }
        }
        let mut begin = 0;
        for &k in &seen {
            let end = std::mem::replace(&mut self.count[k as usize], 0);
            self.refine_by(&bucket[begin as usize..end as usize]);
            begin = end;
        }
        self.bucket = bucket;
        self.seen = seen;
    }
    fn run(&mut self) -> Result<()> {
        let n = self.order.len();
        while let Some((lo, hi)) = self.tasks.pop() {
            checkpoint()?;
            if self.start.len() == n {
                break;
            }
            self.epoch += 1;
            let epoch = self.epoch;
            for i in lo..hi {
                let y = self.order[i as usize];
                self.stamp[y as usize] = epoch;
            }
            let mut part = std::mem::take(&mut self.part);
            part.clear();
            part.extend_from_slice(&self.order[lo as usize..hi as usize]);
            for &y in &part {
                self.split_by(y);
            }
            // Every outside vertex refines the classes inside the part by
            // its labels towards them (grouped by the reverse labels, which
            // determine them).
            let mut triples = std::mem::take(&mut self.triples);
            triples.clear();
            for &y in &part {
                let (row, keys) = self.labels.row(y as usize);
                for (&x, &k) in row.iter().zip(keys) {
                    if self.stamp[x as usize] != epoch {
                        triples.push((x, k, y));
                    }
                }
            }
            triples.sort_unstable();
            let mut marked = std::mem::take(&mut self.marked);
            let mut i = 0;
            while i < triples.len() {
                let (x, k) = (triples[i].0, triples[i].1);
                marked.clear();
                while i < triples.len() && (triples[i].0, triples[i].1) == (x, k) {
                    marked.push(triples[i].2);
                    i += 1;
                }
                self.refine_by(&marked);
            }
            self.marked = marked;
            self.triples = triples;
            self.part = part;
        }
        Ok(())
    }
}

/// Whether colour refinement by vertex colours, loops and labels ends with
/// every vertex in its own cell (then the group is trivial and the generic
/// search's root refinement is discrete as well; see the undirected
/// `modules::refinement_is_discrete`). Isomorphism invariant.
pub(super) fn refinement_is_discrete(adj: &Adjacency, colors: &[u32]) -> Result<bool> {
    let n = adj.out.len();
    let mut start: Vec<(u32, &[u32], u32)> = (0..n)
        .map(|v| (colors[v], adj.loops[v].as_slice(), v as u32))
        .collect();
    start.sort_unstable();
    let mut cells = vec![0u32; n];
    let mut next = 0u32;
    for i in 0..n {
        if i > 0 && (start[i].0, start[i].1) != (start[i - 1].0, start[i - 1].1) {
            next += 1;
        }
        cells[start[i].2 as usize] = next;
    }
    drop(start);
    let mut count = next as usize + 1;
    let mut keys: Vec<(u32, u64, u32)> = Vec::with_capacity(n);
    loop {
        checkpoint()?;
        if count == n {
            return Ok(true);
        }
        keys.clear();
        for v in 0..n {
            // Arcs one at a time, outgoing and incoming apart: the same
            // information as the labels, without interning them.
            let arc = |&(w, c): &(u32, u32)| u64::from(cells[w as usize]) << 32 | u64::from(c);
            let hash = adj.out[v]
                .iter()
                .map(|e| super::mix64(arc(e)))
                .chain(
                    adj.inn[v]
                        .iter()
                        .map(|e| super::mix64(arc(e) ^ 0x5555_5555_5555_5555)),
                )
                .fold(0u64, u64::wrapping_add);
            keys.push((cells[v], hash, v as u32));
        }
        keys.sort_unstable();
        let mut next = 0u32;
        for i in 0..n {
            if i > 0 && (keys[i].0, keys[i].1) != (keys[i - 1].0, keys[i - 1].1) {
                next += 1;
            }
            cells[keys[i].2 as usize] = next;
        }
        let refined = next as usize + 1;
        if refined == count {
            return Ok(false);
        }
        count = refined;
    }
}

/// Strongly connected components (Tarjan, iterative) of a graph on `0..m`
/// with the out-neighbours of `x` at `targets[offsets[x]..offsets[x + 1]]`;
/// returns the component of each node.
fn strong_components(offsets: &[usize], targets: &[u32]) -> Vec<u32> {
    let m = offsets.len() - 1;
    let mut index = vec![u32::MAX; m];
    let mut low = vec![0u32; m];
    let mut on_stack = vec![false; m];
    let mut component = vec![u32::MAX; m];
    let mut stack: Vec<u32> = Vec::new();
    let mut calls: Vec<(u32, usize)> = Vec::new();
    let (mut counter, mut components) = (0u32, 0u32);
    for root in 0..m as u32 {
        if index[root as usize] != u32::MAX {
            continue;
        }
        calls.push((root, 0));
        index[root as usize] = counter;
        low[root as usize] = counter;
        counter += 1;
        stack.push(root);
        on_stack[root as usize] = true;
        while let Some(&mut (x, ref mut next)) = calls.last_mut() {
            let xs = x as usize;
            if let Some(&y) = targets[offsets[xs]..offsets[xs + 1]].get(*next) {
                *next += 1;
                let ys = y as usize;
                if index[ys] == u32::MAX {
                    index[ys] = counter;
                    low[ys] = counter;
                    counter += 1;
                    stack.push(y);
                    on_stack[ys] = true;
                    calls.push((y, 0));
                } else if on_stack[ys] {
                    low[xs] = low[xs].min(index[ys]);
                }
                continue;
            }
            calls.pop();
            if let Some(&(parent, _)) = calls.last() {
                low[parent as usize] = low[parent as usize].min(low[xs]);
            }
            if low[xs] == index[xs] {
                while let Some(y) = stack.pop() {
                    on_stack[y as usize] = false;
                    component[y as usize] = components;
                    if y == x {
                        break;
                    }
                }
                components += 1;
            }
        }
    }
    component
}

/// Connected components of the relation "the label of the pair is not
/// `label`" (`label` nonzero), by a search over the unvisited vertices:
/// each step skips only the vertices whose label from the current vertex
/// is `label`, so the total is linear in vertices and arcs.
fn components_avoiding(labels: &Labels, label: u32) -> Vec<Vec<u32>> {
    let n = labels.n();
    let mut unvisited: Vec<u32> = (0..n as u32).collect();
    let mut blocked = vec![false; n];
    let mut parts = Vec::new();
    let mut queue = Vec::new();
    let mut kept = Vec::new();
    while let Some(start) = unvisited.pop() {
        let mut part = vec![start];
        queue.push(start);
        while let Some(x) = queue.pop() {
            let (row, keys) = labels.row(x as usize);
            for (&w, &k) in row.iter().zip(keys) {
                if k == label {
                    blocked[w as usize] = true;
                }
            }
            kept.clear();
            for &u in &unvisited {
                if blocked[u as usize] {
                    kept.push(u);
                } else {
                    part.push(u);
                    queue.push(u);
                }
            }
            for (&w, &k) in row.iter().zip(keys) {
                if k == label {
                    blocked[w as usize] = false;
                }
            }
            std::mem::swap(&mut unvisited, &mut kept);
        }
        part.sort_unstable();
        parts.push(part);
    }
    parts
}

/// The children of a linear root with label `label`, in order.
fn linear_children(labels: &Labels, label: u32) -> Vec<Vec<u32>> {
    let n = labels.n();
    let reverse = labels.inverse[label as usize];
    let count = |v: usize| labels.row(v).1.iter().filter(|&&k| k == label).count();
    let mut sorted: Vec<(std::cmp::Reverse<usize>, u32)> = (0..n)
        .map(|v| (std::cmp::Reverse(count(v)), v as u32))
        .collect();
    sorted.sort_unstable();
    let mut pos = vec![0u32; n];
    for (i, &(_, v)) in sorted.iter().enumerate() {
        pos[v as usize] = i as u32;
    }
    // `cross` counts the pairs (x in prefix, y after it) with label `label`.
    let mut cross: u64 = 0;
    let mut parts = Vec::new();
    let mut current = Vec::new();
    for (i, &(_, z)) in sorted.iter().enumerate() {
        let (row, keys) = labels.row(z as usize);
        let here = pos[z as usize];
        for (&w, &k) in row.iter().zip(keys) {
            if k == label && pos[w as usize] > here {
                cross += 1;
            } else if k == reverse && pos[w as usize] < here {
                cross -= 1;
            }
        }
        current.push(z);
        let p = (i + 1) as u64;
        if cross == p * (n as u64 - p) {
            current.sort_unstable();
            parts.push(std::mem::take(&mut current));
        }
    }
    parts
}

/// What one peeling step removes (see [`universal_levels`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LevelKind {
    /// Isolated vertices (the empty label).
    Union,
    /// Vertices with one symmetric label towards all others.
    Complete,
    /// Vertices with one label `r`, or its reverse, towards all others
    /// (at most one of each).
    Linear,
}

/// One peeling step: the vertices of the current piece whose label towards
/// every other vertex of the piece is one and the same.
pub(super) struct Level {
    pub(super) kind: LevelKind,
    /// The removed vertices with their label towards the rest.
    pub(super) removed: Vec<(u32, u32)>,
    /// Size of the piece they were removed from.
    pub(super) size: usize,
}

/// The labels of a piece, its peeling steps, and which vertices remain.
pub(super) type Peeling = (Labels, Vec<Level>, Vec<bool>);

/// Repeatedly remove every vertex whose label towards all other remaining
/// vertices is one label, while there is one and two or more vertices
/// remain. Two such vertices with labels `L` and `L'` have `L' = reverse(L)`
/// (look at the pair between them), so a step removes isolated vertices
/// (taken first), or vertices of one symmetric label, or at most one vertex
/// of a label `r != reverse(r)` and one of its reverse.
///
/// Each vertex keeps the counts of its labels towards the remaining
/// vertices, so a step costs the size of the piece plus the arcs of the
/// removed vertices: `O(n^2 + m log n)` in all. Returns `None` (after
/// `O(n)` work when no vertex can qualify) if the first step removes
/// nothing; otherwise the labels, the steps, and which vertices remain.
pub(super) fn universal_levels(adj: &Adjacency) -> Result<Option<Peeling>> {
    let n = adj.out.len();
    if n < 2 {
        return Ok(None);
    }
    let possible = (0..n).any(|v| {
        let (out, inn) = (adj.out[v].len(), adj.inn[v].len());
        out + inn == 0 || out >= n - 1 || inn >= n - 1
    });
    if !possible {
        return Ok(None);
    }
    let labels = Labels::new(adj);
    // Per vertex, its distinct labels with their counts (sorted by label).
    let mut offsets = Vec::with_capacity(n + 1);
    offsets.push(0);
    let mut table: Vec<(u32, u32)> = Vec::new();
    let mut scratch: Vec<u32> = Vec::new();
    let mut degree: Vec<u32> = Vec::with_capacity(n);
    let mut distinct: Vec<u32> = Vec::with_capacity(n);
    for x in 0..n {
        let keys = labels.row(x).1;
        scratch.clear();
        scratch.extend_from_slice(keys);
        scratch.sort_unstable();
        let before = table.len();
        for &k in &scratch {
            if table.len() > before && table[table.len() - 1].0 == k {
                table.last_mut().expect("nonempty").1 += 1;
            } else {
                table.push((k, 1));
            }
        }
        offsets.push(table.len());
        degree.push(keys.len() as u32);
        distinct.push((table.len() - before) as u32);
    }
    let mut alive = vec![true; n];
    let mut members: Vec<u32> = (0..n as u32).collect();
    let mut levels: Vec<Level> = Vec::new();
    while members.len() >= 2 {
        checkpoint()?;
        let size = members.len();
        let mut removed: Vec<(u32, u32)> = members
            .iter()
            .filter(|&&v| degree[v as usize] == 0)
            .map(|&v| (v, 0))
            .collect();
        let kind = if !removed.is_empty() {
            LevelKind::Union
        } else {
            for &v in &members {
                let x = v as usize;
                if degree[x] as usize == size - 1 && distinct[x] == 1 {
                    let label = table[offsets[x]..offsets[x + 1]]
                        .iter()
                        .find(|&&(_, c)| c > 0)
                        .expect("one label left")
                        .0;
                    removed.push((v, label));
                }
            }
            let Some(&(_, label)) = removed.first() else {
                break;
            };
            if labels.reverse(label) == label {
                LevelKind::Complete
            } else {
                LevelKind::Linear
            }
        };
        for &(v, _) in &removed {
            alive[v as usize] = false;
        }
        for &(y, _) in &removed {
            let (row, keys) = labels.row(y as usize);
            for (&w, &k) in row.iter().zip(keys) {
                let w = w as usize;
                if !alive[w] {
                    continue;
                }
                let back = labels.reverse(k);
                let entries = &mut table[offsets[w]..offsets[w + 1]];
                let i = entries
                    .binary_search_by_key(&back, |&(key, _)| key)
                    .expect("label counted");
                entries[i].1 -= 1;
                if entries[i].1 == 0 {
                    distinct[w] -= 1;
                }
                degree[w] -= 1;
            }
        }
        members.retain(|&v| alive[v as usize]);
        levels.push(Level {
            kind,
            removed,
            size,
        });
    }
    if levels.is_empty() {
        return Ok(None);
    }
    Ok(Some((labels, levels, alive)))
}

/// Whether the vertices marked `alive` form at most one child of a node
/// of `kind` whose removed vertices have the label `label`: one weakly
/// connected part (union), one part connected by the pairs whose label is
/// not `label` (complete), or no split into an earlier and a later part with
/// `label` or its reverse on every pair between them (linear).
pub(super) fn single_child(labels: &Labels, alive: &[bool], kind: LevelKind, label: u32) -> bool {
    let members: Vec<u32> = (0..alive.len() as u32)
        .filter(|&v| alive[v as usize])
        .collect();
    let m = members.len();
    if m <= 1 {
        return true;
    }
    match kind {
        LevelKind::Union => {
            let mut seen = vec![false; alive.len()];
            let mut stack = vec![members[0]];
            seen[members[0] as usize] = true;
            let mut reached = 1;
            while let Some(x) = stack.pop() {
                for &w in labels.row(x as usize).0 {
                    if alive[w as usize] && !seen[w as usize] {
                        seen[w as usize] = true;
                        reached += 1;
                        stack.push(w);
                    }
                }
            }
            reached == m
        }
        LevelKind::Complete => {
            // As `components_avoiding`, on the alive vertices only.
            let mut unvisited: Vec<u32> = members[1..].to_vec();
            let mut blocked = vec![false; alive.len()];
            let mut queue = vec![members[0]];
            let mut kept = Vec::new();
            while let Some(x) = queue.pop() {
                let (row, keys) = labels.row(x as usize);
                for (&w, &k) in row.iter().zip(keys) {
                    if k == label {
                        blocked[w as usize] = true;
                    }
                }
                kept.clear();
                for &u in &unvisited {
                    if blocked[u as usize] {
                        kept.push(u);
                    } else {
                        queue.push(u);
                    }
                }
                for (&w, &k) in row.iter().zip(keys) {
                    if k == label {
                        blocked[w as usize] = false;
                    }
                }
                std::mem::swap(&mut unvisited, &mut kept);
            }
            unvisited.is_empty()
        }
        LevelKind::Linear => {
            // As `linear_children`, on the alive vertices only: a split
            // exists iff some proper prefix of the order by the number of
            // `label` pairs has `label` on all pairs towards the rest.
            let reverse = labels.reverse(label);
            let count = |v: u32| {
                let (row, keys) = labels.row(v as usize);
                row.iter()
                    .zip(keys)
                    .filter(|&(&w, &k)| alive[w as usize] && k == label)
                    .count()
            };
            let mut sorted: Vec<(std::cmp::Reverse<usize>, u32)> = members
                .iter()
                .map(|&v| (std::cmp::Reverse(count(v)), v))
                .collect();
            sorted.sort_unstable();
            let mut pos = vec![u32::MAX; alive.len()];
            for (i, &(_, v)) in sorted.iter().enumerate() {
                pos[v as usize] = i as u32;
            }
            let mut cross: u64 = 0;
            for (i, &(_, z)) in sorted[..m - 1].iter().enumerate() {
                let (row, keys) = labels.row(z as usize);
                let here = pos[z as usize];
                for (&w, &k) in row.iter().zip(keys) {
                    let there = pos[w as usize];
                    if there == u32::MAX {
                        continue;
                    }
                    if k == label && there > here {
                        cross += 1;
                    } else if k == reverse && there < here {
                        cross -= 1;
                    }
                }
                let p = (i + 1) as u64;
                if cross == p * (m as u64 - p) {
                    return false;
                }
            }
            true
        }
    }
}

/// The decomposition of a weakly connected, twin-free digraph's root, or
/// `None` when the root is prime with only single-vertex modules, colour
/// refinement is already discrete, or the analysis meets an unexpected
/// shape (the generic search then runs, which is always correct).
pub(super) fn decompose(adj: &Adjacency, colors: &[u32]) -> Result<Option<(Labels, Root)>> {
    if adj.out.len() < 2 || refinement_is_discrete(adj, colors)? {
        return Ok(None);
    }
    if underlying_is_prime(adj) {
        return Ok(None);
    }
    let labels = Labels::new(adj);
    Ok(decompose_from(&labels)?.map(|root| (labels, root)))
}

/// Whether the digraph is prime because its underlying undirected graph
/// (adjacent when some arc joins the pair) is a cycle on at least five
/// vertices or a tree in which no vertex has two leaf neighbours with the
/// same label. A module of the digraph is a module of the underlying graph,
/// so the shortcuts of the undirected `modules::maximal_strong_modules`
/// apply: a cycle of length five or more is prime, and the nontrivial
/// modules of a tree are sets of leaves with one common neighbour (here
/// also with one label from it). Both tests are isomorphism invariant.
fn underlying_is_prime(adj: &Adjacency) -> bool {
    let n = adj.out.len();
    // Neighbours w of v with the arcs v -> w and w -> v, in order of w.
    let neighbours = |v: usize| {
        let (out, inn) = (&adj.out[v], &adj.inn[v]);
        let (mut i, mut j) = (0, 0);
        std::iter::from_fn(move || {
            let w = match (out.get(i), inn.get(j)) {
                (Some(&(a, _)), Some(&(b, _))) => a.min(b),
                (Some(&(a, _)), None) => a,
                (None, Some(&(b, _))) => b,
                (None, None) => return None,
            };
            let (i0, j0) = (i, j);
            while i < out.len() && out[i].0 == w {
                i += 1;
            }
            while j < inn.len() && inn[j].0 == w {
                j += 1;
            }
            Some((w, &out[i0..i], &inn[j0..j]))
        })
    };
    // A tree or a cycle has at most `n` edges: stop counting past that.
    let mut degree: Vec<u32> = Vec::with_capacity(n);
    let mut total = 0;
    for v in 0..n {
        let d = neighbours(v).count();
        total += d;
        if total > 2 * n {
            return false;
        }
        degree.push(d as u32);
    }
    let edges = total / 2;
    if edges + 1 == n {
        let mut leaves = Vec::new();
        return (0..n).all(|v| {
            leaves.clear();
            leaves.extend(neighbours(v).filter(|&(w, _, _)| degree[w as usize] == 1));
            if leaves.len() < 2 {
                return true;
            }
            let mut labels: Vec<(Vec<u32>, Vec<u32>)> = leaves
                .iter()
                .map(|&(_, out, inn)| {
                    (
                        out.iter().map(|&(_, c)| c).collect(),
                        inn.iter().map(|&(_, c)| c).collect(),
                    )
                })
                .collect();
            labels.sort_unstable();
            labels.windows(2).all(|pair| pair[0] != pair[1])
        });
    }
    n >= 5 && edges == n && degree.iter().all(|&d| d == 2)
}

/// [`decompose`] without the refinement gate.
fn decompose_from(labels: &Labels) -> Result<Option<Root>> {
    let n = labels.n();
    if n < 2 {
        return Ok(None);
    }
    // Any start vertex gives the same answer; a vertex of least degree keeps
    // the forcing tests cheap.
    let v = (0..n).min_by_key(|&x| labels.degree(x)).expect("n >= 2") as u32;
    let mut refinement = Refinement::new(labels);
    refinement.refine_by(&[v]);
    refinement.run()?;
    let class_of = &refinement.class_of;
    // Classes of P(v) other than {v}, numbered densely, each with its first
    // member and a member of least degree as representative.
    let own = class_of[v as usize];
    let mut index = vec![u32::MAX; refinement.start.len()];
    let mut first: Vec<u32> = Vec::new();
    let mut representative: Vec<u32> = Vec::new();
    for x in 0..n as u32 {
        let c = class_of[x as usize];
        if c == own {
            continue;
        }
        let i = index[c as usize];
        if i == u32::MAX {
            index[c as usize] = first.len() as u32;
            first.push(x);
            representative.push(x);
        } else if labels.degree(x as usize) < labels.degree(representative[i as usize] as usize) {
            representative[i as usize] = x;
        }
    }
    let m = first.len();
    let class = |x: u32| index[class_of[x as usize] as usize];
    // Forcing graph: an edge X -> Y when a vertex y of Y has different
    // labels towards X and towards v. Found by merging the rows of a
    // representative of X and of v.
    let (v_row, v_keys) = labels.row(v as usize);
    let mut offsets = Vec::with_capacity(m + 1);
    offsets.push(0);
    let mut targets: Vec<u32> = Vec::new();
    let mut seen = vec![u32::MAX; m];
    for (c, &x) in representative.iter().enumerate() {
        checkpoint()?;
        let (x_row, x_keys) = labels.row(x as usize);
        let (mut i, mut j) = (0, 0);
        let mut differ = |y: u32| {
            if y != v {
                let d = class(y);
                if d as usize != c && seen[d as usize] != c as u32 {
                    seen[d as usize] = c as u32;
                    targets.push(d);
                }
            }
        };
        while i < x_row.len() || j < v_row.len() {
            match (x_row.get(i), v_row.get(j)) {
                (Some(&a), Some(&b)) if a == b => {
                    if x_keys[i] != v_keys[j] {
                        differ(a);
                    }
                    i += 1;
                    j += 1;
                }
                (Some(&a), Some(&b)) if a < b => {
                    differ(a);
                    i += 1;
                }
                (Some(&a), None) => {
                    differ(a);
                    i += 1;
                }
                (_, Some(&b)) => {
                    differ(b);
                    j += 1;
                }
                (None, None) => unreachable!(),
            }
        }
        offsets.push(targets.len());
    }
    drop(seen);
    let component = strong_components(&offsets, &targets);
    let components = component.iter().max().map_or(0, |&c| c as usize + 1);
    let mut entered = vec![false; components];
    for c in 0..m {
        for &d in &targets[offsets[c]..offsets[c + 1]] {
            if component[d as usize] != component[c] {
                entered[component[d as usize] as usize] = true;
            }
        }
    }
    drop(targets);
    let level0: Vec<usize> = (0..m)
        .filter(|&c| !entered[component[c] as usize])
        .collect();
    let sources = {
        let mut s: Vec<u32> = level0.iter().map(|&c| component[c]).collect();
        s.sort_unstable();
        s.dedup();
        s.len()
    };
    if sources == 1 && level0.len() >= 2 {
        // Modules: N_1 (everything outside the level-0 classes) first, then
        // the level-0 classes.
        let mut slot = vec![0u32; m];
        for (i, &c) in level0.iter().enumerate() {
            slot[c] = 1 + i as u32;
        }
        let mut modules: Vec<Vec<u32>> = vec![vec![]; 1 + level0.len()];
        for x in 0..n as u32 {
            let s = if x == v { 0 } else { slot[class(x) as usize] };
            modules[s as usize].push(x);
        }
        if modules.len() == n {
            return Ok(None);
        }
        return Ok(Some(Root::Prime(modules)));
    }
    if !(1..=2).contains(&level0.len()) || sources != level0.len() {
        return Ok(None);
    }
    let label = labels.label(v as usize, first[level0[0]]);
    if label == 0 {
        return Ok(None);
    }
    let reverse = labels.inverse[label as usize];
    if label == reverse {
        if level0.len() != 1 {
            return Ok(None);
        }
        let parts = components_avoiding(labels, label);
        if parts.len() < 2 {
            return Ok(None);
        }
        return Ok(Some(Root::Complete { label, parts }));
    }
    // The orientation with the smaller encoding comes first.
    let label = if labels.encoding(label) <= labels.encoding(reverse) {
        label
    } else {
        reverse
    };
    let parts = linear_children(labels, label);
    if parts.len() < 2 {
        return Ok(None);
    }
    Ok(Some(Root::Linear { label, parts }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ColoredDigraph;

    /// All proper modules with at least two vertices, by enumeration.
    fn brute_force_modules(labels: &Labels) -> Vec<u64> {
        let n = labels.n();
        let label = |x: usize, y: usize| labels.label(x, y as u32);
        let mut found = vec![];
        for set in 1u64..(1u64 << n) - 1 {
            if set.count_ones() < 2 {
                continue;
            }
            let members: Vec<usize> = (0..n).filter(|&x| set >> x & 1 == 1).collect();
            let ok = (0..n)
                .filter(|&z| set >> z & 1 == 0)
                .all(|z| members.iter().all(|&x| label(z, x) == label(z, members[0])));
            if ok {
                found.push(set);
            }
        }
        found
    }

    /// Maximal strong modules from the module family: strong modules are
    /// those overlapping no module; take the maximal proper ones (with the
    /// singletons, they partition the vertices).
    fn brute_force_strong(n: usize, modules: &[u64]) -> Vec<u64> {
        let all = (1u64 << n) - 1;
        let mut family: Vec<u64> = modules.to_vec();
        family.extend((0..n).map(|x| 1u64 << x));
        let overlaps = |a: u64, b: u64| a & b != 0 && a & !b != 0 && b & !a != 0;
        let strong: Vec<u64> = family
            .iter()
            .copied()
            .filter(|&s| !modules.iter().any(|&t| overlaps(s, t)))
            .collect();
        let mut maximal: Vec<u64> = strong
            .iter()
            .copied()
            .filter(|&s| s != all && !strong.iter().any(|&t| t != s && t != all && t & s == s))
            .collect();
        maximal.sort_unstable();
        maximal
    }

    fn mask(set: &[u32]) -> u64 {
        set.iter().fold(0, |m, &x| m | 1 << x)
    }

    fn weakly_connected(adj: &Adjacency) -> bool {
        super::super::weak_components(adj).0 == 1
    }

    #[test]
    fn roots_match_brute_force_on_small_digraphs() {
        let mut state = 0x5EED_D16Au64;
        let mut next = || {
            state = super::super::mix64(state);
            state
        };
        let (mut prime, mut complete, mut linear) = (0, 0, 0);
        for trial in 0..6000 {
            let n = 2 + (next() % 6) as usize;
            let mut arcs = vec![];
            let dense = next() % 4;
            for a in 0..n as u32 {
                for b in 0..n as u32 {
                    if a != b {
                        let r = next() % 8;
                        if r < 2 + dense {
                            arcs.push((a, b, (next() % 2) as u32));
                        }
                        if r == 7 {
                            arcs.push((a, b, 5));
                        }
                    }
                }
            }
            // Some substitutions, to make nontrivial modules common.
            if trial % 2 == 0 && n >= 3 {
                let (a, b) = (0u32, 1u32);
                arcs.retain(|&(x, y, _)| !((x == b && y != a) || (y == b && x != a)));
                let copied: Vec<_> = arcs
                    .iter()
                    .filter(|&&(x, y, _)| (x == a) != (y == a) && x != b && y != b)
                    .map(|&(x, y, c)| (if x == a { b } else { x }, if y == a { b } else { y }, c))
                    .collect();
                arcs.extend(copied);
            }
            arcs.sort_unstable();
            arcs.dedup();
            let colors: Vec<u32> = (0..n).map(|_| (next() % 2) as u32).collect();
            let g = ColoredDigraph::new(colors.clone(), &arcs).unwrap();
            let adj = Adjacency::of(&g);
            if !weakly_connected(&adj) {
                continue;
            }
            let labels = Labels::new(&adj);
            let modules = brute_force_modules(&labels);
            let expected = brute_force_strong(n, &modules);
            // The refinement gate is skipped here: test the decomposition.
            let root = decompose_from(&labels).unwrap();
            let got: Vec<u64> = match &root {
                Some(Root::Prime(m)) => {
                    prime += 1;
                    m.iter().map(|s| mask(s)).collect()
                }
                Some(Root::Complete { label, parts }) => {
                    complete += 1;
                    assert_eq!(labels.inverse[*label as usize], *label);
                    parts.iter().map(|s| mask(s)).collect()
                }
                Some(Root::Linear { label, parts }) => {
                    linear += 1;
                    for (i, a) in parts.iter().enumerate() {
                        for b in &parts[i + 1..] {
                            for &x in a {
                                for &y in b {
                                    assert_eq!(labels.label(x as usize, y), *label);
                                }
                            }
                        }
                    }
                    parts.iter().map(|s| mask(s)).collect()
                }
                None => (0..n).map(|x| 1u64 << x).collect(),
            };
            let mut got = got;
            got.sort_unstable();
            assert_eq!(got, expected, "trial {trial}: n={n} arcs={arcs:?}");
            if root.is_none() {
                // None only for a prime root without nontrivial modules.
                assert!(
                    expected.iter().all(|s| s.count_ones() == 1),
                    "trial {trial}"
                );
            }
        }
        assert!(prime >= 100 && complete >= 100 && linear >= 100);
    }

    #[test]
    fn underlying_cycles_and_trees_are_prime_exactly_when_claimed() {
        let mut state = 0x7EE5_C7C1u64;
        let mut next = || {
            state = super::super::mix64(state);
            state
        };
        let mut claimed = 0;
        for trial in 0..4000 {
            let n = 2 + (next() % 7) as usize;
            // A random tree (each vertex joins an earlier one) or a cycle,
            // with random arc directions and colours on each edge.
            let cycle = trial % 3 == 0;
            let pairs: Vec<(u32, u32)> = if cycle {
                (0..n as u32).map(|v| (v, (v + 1) % n as u32)).collect()
            } else {
                (1..n as u32)
                    .map(|v| (v, (next() % u64::from(v)) as u32))
                    .collect()
            };
            let mut arcs = vec![];
            for &(a, b) in &pairs {
                match next() % 4 {
                    0 => arcs.push((a, b, 0)),
                    1 => arcs.push((b, a, 0)),
                    2 => arcs.extend([(a, b, 0), (b, a, 0)]),
                    _ => arcs.push((a, b, 1)),
                }
            }
            arcs.sort_unstable();
            arcs.dedup();
            let colors: Vec<u32> = (0..n).map(|_| (next() % 2) as u32).collect();
            let g = ColoredDigraph::new(colors, &arcs).unwrap();
            let adj = Adjacency::of(&g);
            if !weakly_connected(&adj) || !underlying_is_prime(&adj) {
                continue;
            }
            claimed += 1;
            let labels = Labels::new(&adj);
            assert!(
                brute_force_modules(&labels).is_empty(),
                "trial {trial}: n={n} arcs={arcs:?}"
            );
        }
        assert!(claimed >= 500, "{claimed}");
    }
}
