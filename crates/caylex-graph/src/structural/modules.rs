//! Maximal strong modules of a graph whose root decomposition node is prime.
//!
//! A *module* is a vertex set that every outside vertex sees uniformly (all
//! adjacent or all non-adjacent). If a graph `H` with at least two vertices
//! and its complement are both connected, its maximal strong modules
//! `M_1, …, M_k` partition the vertices, every proper module lies inside one
//! of them, and the quotient on them is prime (Gallai). Automorphisms permute
//! the `M_i` and map each to an isomorphic one, so `Aut(H)` is assembled from
//! the module groups and the automorphism group of the quotient coloured by
//! the isomorphism classes of the modules.
//!
//! Twins are the modules of size two; this module finds every other kind.
//! The result is the canonical set of maximal strong modules, independent of
//! the vertices the procedure starts from; only its running time depends on
//! them, so structural codes stay isomorphism invariant.
//!
//! **`P(v)`, the maximal modules not containing `v`.** They are disjoint (two
//! overlapping modules avoiding `v` have a union avoiding `v`) and cover the
//! other vertices, so they form the coarsest partition in which `{v}` is a
//! class and every other class is a module. It is reached by refinement:
//! split a class `C` by any vertex `x ∉ C` into `C ∩ N(x)` and `C \ N(x)`. A
//! module inside `C` avoiding `x` lies on one side, so no maximal module is
//! ever cut. To make every final class uniform for every outside vertex, each
//! split of `C` into parts `A` (the smaller) and `B` schedules `A`: each
//! `y ∈ A` refines every class not containing it, and each outside vertex
//! `x` refines the classes inside `A` by `N(x) ∩ A`, enumerated from `A`'s
//! adjacency. Every pair (vertex, final class not containing it) was
//! separated by some split, and that split's task makes the class uniform
//! for the vertex, whichever side it fell on. A vertex is in the smaller part
//! `O(log n)` times, so the total is `O(m log^2 n)` with the sorting.
//!
//! **`M_v`, the maximal strong module containing `v`.** For `u ∉ M_v`, `M_v`
//! is a maximal module avoiding `u` (any larger proper module would contain
//! two maximal strong modules), so it is the class of `P(u)` containing `v`.
//! The minimal module containing that class and `u` is the whole vertex set
//! exactly when `u ∉ M_v`; otherwise it is a module inside `M_v`, which
//! excludes more candidates for the next `u`. The other maximal strong
//! modules are the classes of `P(v)` outside `M_v`.
use super::View;
use caylex_core::{Result, resources::checkpoint};

/// Partition refinement over the vertices of a view.
struct Refinement<'a> {
    view: View<'a>,
    order: Vec<u32>,
    pos: Vec<u32>,
    class_of: Vec<u32>,
    start: Vec<u32>,
    end: Vec<u32>,
    moved: Vec<u32>,
    touched: Vec<u32>,
    // Order ranges of parts to process. A part stays inside the range it
    // occupied when it was split off: refinement only permutes within classes.
    tasks: Vec<(u32, u32)>,
    stamp: Vec<u32>,
    epoch: u32,
    pairs: Vec<(u32, u32)>,
    scratch: Vec<u32>,
    part: Vec<u32>,
}
impl<'a> Refinement<'a> {
    fn new(view: View<'a>) -> Self {
        let n = view.n();
        Self {
            view,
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
            pairs: vec![],
            scratch: vec![],
            part: vec![],
        }
    }
    /// Split every class by membership in `marked` (distinct vertices, none
    /// in a class that the caller's pivot belongs to). The smaller part of
    /// each split gets the new class id and is scheduled.
    fn refine_by(&mut self, marked: &[u32]) {
        for &t in marked {
            let c = self.class_of[t as usize] as usize;
            if self.end[c] - self.start[c] == 1 {
                // A single vertex cannot be split.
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
            // The smaller part becomes the new class; only it is relabelled.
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
    /// Refine every class not containing `x` by `N(x)`.
    fn split_by(&mut self, x: u32) {
        let own = self.class_of[x as usize];
        let mut marked = std::mem::take(&mut self.scratch);
        marked.clear();
        marked.extend(
            self.view
                .row(x as usize)
                .iter()
                .copied()
                .filter(|&w| self.class_of[w as usize] != own),
        );
        self.refine_by(&marked);
        self.scratch = marked;
    }
    fn run(&mut self) -> Result<()> {
        let n = self.order.len();
        while let Some((lo, hi)) = self.tasks.pop() {
            checkpoint()?;
            if self.start.len() == n {
                // Every class is a single vertex: nothing left to split.
                break;
            }
            self.epoch += 1;
            let epoch = self.epoch;
            for i in lo..hi {
                let y = self.order[i as usize];
                self.stamp[y as usize] = epoch;
            }
            // The part's vertices refine every class not containing them.
            // Splitting inside the range only permutes it, so the snapshot
            // is read from a copy of the range.
            let mut part = std::mem::take(&mut self.part);
            part.clear();
            part.extend_from_slice(&self.order[lo as usize..hi as usize]);
            for &y in &part {
                self.split_by(y);
            }
            // Every outside vertex refines the classes inside the part.
            let mut pairs = std::mem::take(&mut self.pairs);
            pairs.clear();
            for &y in &part {
                for &x in self.view.row(y as usize) {
                    if self.stamp[x as usize] != epoch {
                        pairs.push((x, y));
                    }
                }
            }
            pairs.sort_unstable();
            let mut marked = Vec::new();
            let mut i = 0;
            while i < pairs.len() {
                let x = pairs[i].0;
                marked.clear();
                while i < pairs.len() && pairs[i].0 == x {
                    marked.push(pairs[i].1);
                    i += 1;
                }
                self.refine_by(&marked);
            }
            self.pairs = pairs;
            self.part = part;
        }
        Ok(())
    }
    fn classes(&self) -> Vec<Vec<u32>> {
        (0..self.start.len())
            .filter(|&c| self.end[c] > self.start[c])
            .map(|c| self.order[self.start[c] as usize..self.end[c] as usize].to_vec())
            .collect()
    }
}

/// Whether colour refinement (1-dimensional Weisfeiler–Leman, starting from
/// the vertex colours) ends with every vertex in its own cell.
///
/// Then the automorphism group is trivial, and decomposing into modules
/// cannot shorten the generic search, whose root refinement already makes
/// the partition discrete; the caller skips the module search. Colours are
/// ranks of (previous colour, hash of the neighbours' colour multiset)
/// after sorting, so the outcome depends only on the graph up to
/// isomorphism (and the structural code stays invariant). A hash collision
/// can only merge cells, so "discrete" is never claimed wrongly.
fn refinement_is_discrete(view: View<'_>) -> Result<bool> {
    let n = view.n();
    let mut colors: Vec<u32> = {
        let mut values: Vec<u32> = view.colors.to_vec();
        values.sort_unstable();
        values.dedup();
        view.colors
            .iter()
            .map(|c| values.binary_search(c).expect("present") as u32)
            .collect()
    };
    let mut count = colors.iter().max().map_or(0, |&c| c as usize + 1);
    let mut keys: Vec<(u32, u64, u32)> = Vec::with_capacity(n);
    loop {
        checkpoint()?;
        if count == n {
            return Ok(true);
        }
        keys.clear();
        for v in 0..n {
            let hash = view
                .row(v)
                .iter()
                .map(|&w| super::mix(colors[w as usize]))
                .fold(0u64, u64::wrapping_add);
            keys.push((colors[v], hash, v as u32));
        }
        keys.sort_unstable();
        let mut next = 0u32;
        for i in 0..n {
            if i > 0 && (keys[i].0, keys[i].1) != (keys[i - 1].0, keys[i - 1].1) {
                next += 1;
            }
            colors[keys[i].2 as usize] = next;
        }
        let refined = next as usize + 1;
        if refined == count {
            return Ok(false);
        }
        count = refined;
    }
}

/// Adjacency rows as bit masks, for views with at most 64 vertices.
fn masks(view: View<'_>) -> Option<[u64; 64]> {
    (view.n() <= 64).then(|| {
        let mut rows = [0; 64];
        for (v, row) in rows[..view.n()].iter_mut().enumerate() {
            *row = view.row(v).iter().fold(0, |mask, &w| mask | 1 << w);
        }
        rows
    })
}

struct WordPartition {
    parts: [u64; 64],
    len: usize,
}

impl WordPartition {
    fn classes(&self) -> &[u64] {
        &self.parts[..self.len]
    }
}

/// [`avoiding`] on bit masks. Split any class `C` by any `x ∉ C` with
/// `0 < |C ∩ N(x)| < |C|` until no split applies. Every split is forced (as
/// in [`Refinement`]), so the fixed point is the same coarsest partition.
fn avoiding_small(adj: &[u64], all: u64, pivot: u64) -> WordPartition {
    let mut partition = WordPartition {
        parts: [0; 64],
        len: 2,
    };
    partition.parts[0] = pivot;
    partition.parts[1] = all & !pivot;
    // A class that no outside vertex splits stays final: its outside set
    // never changes. So each class is checked until stable, once, and the
    // parts split off are appended and checked in turn: O(n^2) word steps.
    let mut i = 0;
    while i < partition.len {
        let mut c = partition.parts[i];
        let mut split = true;
        while split && c.count_ones() > 1 {
            split = false;
            for (x, &row) in adj.iter().enumerate() {
                if c >> x & 1 == 1 {
                    continue;
                }
                let inside = c & row;
                if inside != 0 && inside != c {
                    // Splitting nonempty classes keeps their total at most n.
                    partition.parts[partition.len] = c & !inside;
                    partition.len += 1;
                    c = inside;
                    split = true;
                }
            }
        }
        partition.parts[i] = c;
        i += 1;
    }
    partition
}

/// [`closure`] on bit masks.
fn closure_small(adj: &[u64], mut m: u64) -> u64 {
    loop {
        let mut add = 0u64;
        for (x, &row) in adj.iter().enumerate() {
            if m >> x & 1 == 0 {
                let inside = row & m;
                if inside != 0 && inside != m {
                    add |= 1 << x;
                }
            }
        }
        if add == 0 {
            return m;
        }
        m |= add;
    }
}

/// Find M_v by the same pivots as the CSR path. Keep adjacency, classes
/// and closures in words. Only a successful split needs vertex vectors.
fn maximal_strong_modules_small(adj: &[u64]) -> Result<Option<Vec<Vec<u32>>>> {
    let n = adj.len();
    let all = u64::MAX >> (64 - n);
    let mut v = 1;
    let mut known = v;
    let mut partition = avoiding_small(adj, all, v);
    if partition.len == n {
        let u = 2;
        let other = avoiding_small(adj, all, u);
        if other.len == n {
            known = closure_small(adj, u | v);
            if known == all {
                return Ok(None);
            }
        } else {
            v = u;
            known = v;
            partition = other;
        }
    }
    let module = loop {
        checkpoint()?;
        let Some(&candidate) = partition
            .classes()
            .iter()
            .find(|&&part| part & v == 0 && known & (1 << part.trailing_zeros()) == 0)
        else {
            return Ok(None);
        };
        let u = 1 << candidate.trailing_zeros();
        let other = avoiding_small(adj, all, u);
        let y = *other
            .classes()
            .iter()
            .find(|&&c| c & v != 0)
            .expect("pivot has a class");
        let joint = closure_small(adj, y | u);
        if joint == all {
            break y;
        }
        known = closure_small(adj, joint | known);
    };
    if module.is_power_of_two() && partition.len == n {
        return Ok(None);
    }
    let module_vertices = |mut mask: u64| {
        let mut vertices = Vec::with_capacity(mask.count_ones() as usize);
        while mask != 0 {
            vertices.push(mask.trailing_zeros());
            mask &= mask - 1;
        }
        vertices
    };
    let modules: Vec<_> = std::iter::once(module)
        .chain(
            partition
                .classes()
                .iter()
                .copied()
                .filter(|&c| c & module == 0),
        )
        .map(module_vertices)
        .collect();
    debug_assert!(modules.len() >= 4);
    debug_assert_eq!(modules.iter().map(Vec::len).sum::<usize>(), n);
    Ok(Some(modules))
}

/// A vertex set of at most `64 * W` vertices as `W` words, for views with
/// 65 to 256 vertices (one word is the path above).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Words<const W: usize>([u64; W]);
impl<const W: usize> Words<W> {
    const EMPTY: Self = Self([0; W]);
    fn single(x: usize) -> Self {
        let mut set = Self::EMPTY;
        set.0[x / 64] = 1 << (x % 64);
        set
    }
    fn full(n: usize) -> Self {
        let mut set = Self::EMPTY;
        for x in 0..n {
            set.0[x / 64] |= 1 << (x % 64);
        }
        set
    }
    fn and(mut self, other: Self) -> Self {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a &= b;
        }
        self
    }
    fn and_not(mut self, other: Self) -> Self {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a &= !b;
        }
        self
    }
    fn or(mut self, other: Self) -> Self {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a |= b;
        }
        self
    }
    fn has(&self, x: usize) -> bool {
        self.0[x / 64] >> (x % 64) & 1 == 1
    }
    fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }
    fn len(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
    fn min(&self) -> usize {
        let i = self.0.iter().position(|&w| w != 0).expect("nonempty set");
        64 * i + self.0[i].trailing_zeros() as usize
    }
    fn vertices(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len() as usize);
        for (i, &word) in self.0.iter().enumerate() {
            let mut rest = word;
            while rest != 0 {
                out.push(64 * i as u32 + rest.trailing_zeros());
                rest &= rest - 1;
            }
        }
        out
    }
}

/// [`avoiding_small`] on multi-word sets.
fn avoiding_words<const W: usize>(
    adj: &[Words<W>],
    all: Words<W>,
    pivot: Words<W>,
) -> Vec<Words<W>> {
    let mut parts = Vec::with_capacity(adj.len());
    parts.push(pivot);
    parts.push(all.and_not(pivot));
    let mut i = 0;
    while i < parts.len() {
        let mut c = parts[i];
        let mut split = true;
        while split && c.len() > 1 {
            split = false;
            for (x, row) in adj.iter().enumerate() {
                if c.has(x) {
                    continue;
                }
                let inside = c.and(*row);
                if !inside.is_empty() && inside != c {
                    parts.push(c.and_not(inside));
                    c = inside;
                    split = true;
                }
            }
        }
        parts[i] = c;
        i += 1;
    }
    parts
}

/// [`closure_small`] on multi-word sets.
fn closure_words<const W: usize>(adj: &[Words<W>], mut m: Words<W>) -> Words<W> {
    loop {
        let mut add = Words::EMPTY;
        for (x, row) in adj.iter().enumerate() {
            if !m.has(x) {
                let inside = row.and(m);
                if !inside.is_empty() && inside != m {
                    add = add.or(Words::single(x));
                }
            }
        }
        if add.is_empty() {
            return m;
        }
        m = m.or(add);
    }
}

/// The word path for 65 to 256 vertices. `M_v` is found as in
/// [`maximal_strong_modules_csr`]: classes of `P(v)` are tested largest
/// first by one closure each, and one more `P(u)` gives `M_v`.
fn maximal_strong_modules_words<const W: usize>(view: View<'_>) -> Result<Option<Vec<Vec<u32>>>> {
    let n = view.n();
    let adj: Vec<Words<W>> = (0..n)
        .map(|v| {
            let mut row = Words::EMPTY;
            for &w in view.row(v) {
                row.0[w as usize / 64] |= 1 << (w % 64);
            }
            row
        })
        .collect();
    let all = Words::<W>::full(n);
    let mut v = Words::single(0);
    let mut known = v;
    let mut partition = avoiding_words(&adj, all, v);
    if partition.len() == n {
        let u = Words::single(1);
        let other = avoiding_words(&adj, all, u);
        if other.len() == n {
            known = closure_words(&adj, u.or(v));
            if known == all {
                return Ok(None);
            }
        } else {
            v = u;
            known = v;
            partition = other;
        }
    }
    let mut order: Vec<usize> = (0..partition.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(partition[i].len()));
    let mut outer = None;
    for &i in &order {
        let class = partition[i];
        if !class.and(v).is_empty() || class.and_not(known).is_empty() {
            continue;
        }
        checkpoint()?;
        let joint = closure_words(&adj, class.or(known));
        if joint == all {
            outer = Some(class.min());
            break;
        }
        known = joint;
    }
    let Some(u) = outer else {
        // Unreachable for a connected, co-connected view.
        return Ok(None);
    };
    let module = *avoiding_words(&adj, all, Words::single(u))
        .iter()
        .find(|c| !c.and(v).is_empty())
        .expect("pivot has a class");
    if module.len() == 1 && partition.len() == n {
        return Ok(None);
    }
    let modules: Vec<_> = std::iter::once(module)
        .chain(
            partition
                .iter()
                .copied()
                .filter(|c| c.and(module).is_empty()),
        )
        .map(|c| c.vertices())
        .collect();
    debug_assert!(modules.len() >= 4);
    debug_assert_eq!(modules.iter().map(Vec::len).sum::<usize>(), n);
    Ok(Some(modules))
}

/// The maximal modules not containing `v`, and `{v}`, as a partition.
fn avoiding(view: View<'_>, v: u32) -> Result<(Vec<u32>, Vec<Vec<u32>>)> {
    let mut refinement = Refinement::new(view);
    refinement.refine_by(&[v]);
    refinement.run()?;
    Ok((refinement.class_of.clone(), refinement.classes()))
}

/// The minimal module containing `seed`.
fn closure(view: View<'_>, seed: &[u32]) -> Result<Vec<bool>> {
    let n = view.n();
    let mut inside = vec![false; n];
    let mut count = vec![0u32; n];
    let mut size = 0u32;
    let mut queue: Vec<u32> = Vec::new();
    for &x in seed {
        if !inside[x as usize] {
            inside[x as usize] = true;
            queue.push(x);
        }
    }
    loop {
        while let Some(y) = queue.pop() {
            size += 1;
            for &w in view.row(y as usize) {
                count[w as usize] += 1;
            }
        }
        checkpoint()?;
        // An outside vertex with some but not all of the set as neighbours
        // splits it and must join. Repeat until none is left.
        for x in 0..n {
            if !inside[x] && count[x] > 0 && count[x] < size {
                inside[x] = true;
                queue.push(x as u32);
            }
        }
        if queue.is_empty() {
            return Ok(inside);
        }
    }
}

/// The maximal strong modules of `view` (local names), assuming the view and
/// its complement are connected. `None` selects the generic search when
/// there is no nontrivial module or colour refinement is already discrete.
pub(super) fn maximal_strong_modules(view: View<'_>) -> Result<Option<Vec<Vec<u32>>>> {
    let n = view.n();
    if n < 4 {
        // A connected and co-connected graph on two or three vertices does
        // not exist; on fewer it is trivial.
        return Ok(None);
    }
    let edges = view.neighbors.len() / 2;
    if edges == n - 1 {
        // In a tree, an outside neighbour of a proper nontrivial module
        // meets every member. An internal edge would give a triangle, and
        // two outside neighbours would give a 4-cycle. Thus the module
        // must consist of leaves with the same parent, regardless of colour.
        if (0..n).all(|v| {
            view.row(v)
                .iter()
                .filter(|&&w| view.row(w as usize).len() == 1)
                .nth(1)
                .is_none()
        }) {
            return Ok(None);
        }
    } else if n >= 5 && edges == n && view.offsets.windows(2).all(|row| row[1] - row[0] == 2) {
        // A connected 2-regular graph is a cycle. A nontrivial proper
        // module could only contain two vertices, since an outside vertex
        // meets all of it. Such twins would force a triangle or a 4-cycle.
        return Ok(None);
    }
    if refinement_is_discrete(view)? {
        return Ok(None);
    }
    if let Some(adj) = masks(view) {
        return maximal_strong_modules_small(&adj[..n]);
    }
    // Word sets cost about n^2 * W word operations per refinement and the
    // CSR refinement about m log^2 n. Up to 128 vertices words are always
    // cheap; up to 1024 they are used when the piece is dense (average
    // degree at least n / 32). Every path returns the same modules.
    let dense = 64 * view.neighbors.len() / 2 >= n * n;
    match n {
        ..=128 => maximal_strong_modules_words::<2>(view),
        ..=256 if dense => maximal_strong_modules_words::<4>(view),
        ..=512 if dense => maximal_strong_modules_words::<8>(view),
        ..=1024 if dense => maximal_strong_modules_words::<16>(view),
        _ => maximal_strong_modules_csr(view),
    }
}

fn maximal_strong_modules_csr(view: View<'_>) -> Result<Option<Vec<Vec<u32>>>> {
    let n = view.n();
    let all = |set: &[bool]| set.iter().all(|&b| b);
    let mut v = 0u32;
    let (mut class_of, mut classes) = avoiding(view, v)?;
    // Vertices known to lie in M_v.
    let mut known: Vec<bool> = vec![false; n];
    known[v as usize] = true;
    if classes.len() == n {
        // Every module avoiding v is trivial. Try a second vertex u.
        let u = 1u32;
        let (other_class_of, other) = avoiding(view, u)?;
        if other.len() == n {
            // Any nontrivial module contains both u and v.
            let joint = closure(view, &[u, v])?;
            if all(&joint) {
                return Ok(None);
            }
            known = joint;
        } else {
            // A nontrivial module avoids u: continue from u.
            v = u;
            class_of = other_class_of;
            classes = other;
            known = vec![false; n];
            known[v as usize] = true;
        }
    }
    // Find a class outside M_v. A class of P(v) lies inside M_v or is
    // another maximal strong module. With `known` a module inside M_v
    // containing v, the minimal module containing a class and `known` is
    // the whole vertex set exactly for an outside class (it meets two
    // maximal strong modules of a prime node); for an inside class it is a
    // larger module inside M_v. So one closure decides each class, a failed
    // test grows `known`, and classes are tried largest first, since inside
    // classes only partition M_v minus v.
    let mut order: Vec<usize> = (0..classes.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(classes[i].len()));
    let mut outer = None;
    for &i in &order {
        let class = &classes[i];
        if class.contains(&v) || class.iter().all(|&x| known[x as usize]) {
            continue;
        }
        checkpoint()?;
        let mut seed = class.clone();
        seed.extend((0..n as u32).filter(|&x| known[x as usize]));
        let joint = closure(view, &seed)?;
        if all(&joint) {
            outer = Some(class[0]);
            break;
        }
        known = joint;
    }
    let Some(u) = outer else {
        // Unreachable for a connected, co-connected view: at least three
        // maximal strong modules lie outside M_v.
        return Ok(None);
    };
    // For u outside M_v, M_v is the class of P(u) containing v.
    let (u_class_of, _) = avoiding(view, u)?;
    let target = u_class_of[v as usize];
    let module_v: Vec<u32> = (0..n as u32)
        .filter(|&x| u_class_of[x as usize] == target)
        .collect();
    let mut in_v = vec![false; n];
    for &x in &module_v {
        in_v[x as usize] = true;
    }
    let mut modules = vec![module_v];
    let v_class = class_of[v as usize];
    for class in classes {
        let c = class_of[class[0] as usize];
        if c != v_class && !in_v[class[0] as usize] {
            modules.push(class);
        }
    }
    if modules.len() == n {
        return Ok(None);
    }
    debug_assert!(modules.len() >= 4);
    debug_assert_eq!(modules.iter().map(Vec::len).sum::<usize>(), n);
    Ok(Some(modules))
}

#[cfg(test)]
mod tests {
    use super::super::{complement_components, connected_components};
    use super::*;
    use crate::Graph;

    #[test]
    fn word_modules_match_all_proper_modules_through_six_vertices() {
        for n in 4..=6 {
            let ids: Vec<_> = (0..n as u32).collect();
            let pairs: Vec<_> = (0..n as u32)
                .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
                .collect();
            for edges in 0..(1u32 << pairs.len()) {
                let edges_list: Vec<_> = pairs
                    .iter()
                    .copied()
                    .enumerate()
                    .filter_map(|(i, e)| (edges & (1 << i) != 0).then_some(e))
                    .collect();
                let graph = Graph::new(vec![0; n], &edges_list).unwrap();
                let view = View {
                    colors: &graph.colors,
                    offsets: &graph.adjacency.offsets,
                    neighbors: &graph.adjacency.neighbors,
                    ids: &ids,
                };
                if connected_components(view).0 != 1 || complement_components(view).0 != 1 {
                    continue;
                }
                let rows = masks(view).unwrap();
                let all = (1 << n) - 1;
                let mut proper = Vec::new();
                for set in 1..all {
                    if rows[..n]
                        .iter()
                        .enumerate()
                        .all(|(v, &row)| set & (1 << v) != 0 || row & set == 0 || row & set == set)
                    {
                        proper.push(set);
                    }
                }
                let expected: Vec<_> = proper
                    .iter()
                    .copied()
                    .filter(|&a| !proper.iter().any(|&b| a != b && a & b == a))
                    .collect();
                let masks_of = |found: Option<Vec<Vec<u32>>>| {
                    found.map(|modules| {
                        let mut sets: Vec<u64> = modules
                            .iter()
                            .map(|vertices| vertices.iter().fold(0, |mask, &v| mask | 1 << v))
                            .collect();
                        sets.sort_unstable();
                        sets
                    })
                };
                let wanted = (expected.len() != n).then_some(expected);
                let small = masks_of(maximal_strong_modules_small(&rows[..n]).unwrap());
                assert_eq!(small, wanted, "n={n}, edges={edges}");
                // The multi-word and CSR paths return the same modules.
                let words = masks_of(maximal_strong_modules_words::<2>(view).unwrap());
                assert_eq!(words, wanted, "words n={n}, edges={edges}");
                let csr = masks_of(maximal_strong_modules_csr(view).unwrap());
                assert_eq!(csr, wanted, "csr n={n}, edges={edges}");
            }
        }
    }

    #[test]
    fn all_module_paths_agree_on_substitutions_and_random_graphs() {
        let mut state = 0x5EED_u64;
        let mut below = |k: u64| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            (z ^ (z >> 31)) % k
        };
        let (mut large, mut decomposed) = (0, 0);
        for trial in 0..300 {
            // A random prime-ish quotient on k vertices with random modules
            // substituted (sometimes single vertices), relabelled at random.
            let k = 4 + below(5) as usize;
            let quotient: Vec<(u32, u32)> = (0..k as u32)
                .flat_map(|a| (a + 1..k as u32).map(move |b| (a, b)))
                .filter(|_| below(2) == 0)
                .collect();
            // Single vertices, small modules (one-word path), or modules
            // up to 24 vertices so that graphs reach the multi-word sizes.
            let sizes: Vec<usize> = (0..k)
                .map(|_| match trial % 3 {
                    0 => 1,
                    1 => 1 + below(6) as usize,
                    _ => 1 + below(24) as usize,
                })
                .collect();
            let mut start = vec![0usize];
            for &s in &sizes {
                start.push(start.last().unwrap() + s);
            }
            let n = start[k];
            if n > 128 {
                continue;
            }
            let mut edges = vec![];
            for (i, &s) in sizes.iter().enumerate() {
                for a in 0..s {
                    for b in a + 1..s {
                        if below(2) == 0 {
                            edges.push(((start[i] + a) as u32, (start[i] + b) as u32));
                        }
                    }
                }
            }
            for &(a, b) in &quotient {
                for x in start[a as usize]..start[a as usize + 1] {
                    for y in start[b as usize]..start[b as usize + 1] {
                        edges.push((x as u32, y as u32));
                    }
                }
            }
            let mut label: Vec<u32> = (0..n as u32).collect();
            for i in (1..n).rev() {
                label.swap(i, below(i as u64 + 1) as usize);
            }
            let edges: Vec<_> = edges
                .iter()
                .map(|&(a, b)| (label[a as usize], label[b as usize]))
                .collect();
            let graph = Graph::new(vec![0; n], &edges).unwrap();
            let ids: Vec<_> = (0..n as u32).collect();
            let view = View {
                colors: &graph.colors,
                offsets: &graph.adjacency.offsets,
                neighbors: &graph.adjacency.neighbors,
                ids: &ids,
            };
            if n < 4 || connected_components(view).0 != 1 || complement_components(view).0 != 1 {
                continue;
            }
            let sorted = |found: Option<Vec<Vec<u32>>>| {
                found.map(|mut modules| {
                    for m in &mut modules {
                        m.sort_unstable();
                    }
                    modules.sort_unstable();
                    modules
                })
            };
            let reference = sorted(maximal_strong_modules_csr(view).unwrap());
            if let Some(rows) = masks(view) {
                let small = sorted(maximal_strong_modules_small(&rows[..n]).unwrap());
                assert_eq!(small, reference, "small, trial {trial}");
            }
            assert_eq!(
                sorted(maximal_strong_modules_words::<2>(view).unwrap()),
                reference,
                "two words, trial {trial}"
            );
            assert_eq!(
                sorted(maximal_strong_modules_words::<4>(view).unwrap()),
                reference,
                "four words, trial {trial}"
            );
            if trial % 4 == 0 {
                assert_eq!(
                    sorted(maximal_strong_modules_words::<8>(view).unwrap()),
                    reference,
                    "eight words, trial {trial}"
                );
                assert_eq!(
                    sorted(maximal_strong_modules_words::<16>(view).unwrap()),
                    reference,
                    "sixteen words, trial {trial}"
                );
            }
            if n > 64 {
                large += 1;
                decomposed += usize::from(reference.is_some());
            }
        }
        // The large trials really exercise the multi-word sizes.
        assert!(
            large >= 20 && decomposed >= 10,
            "{large} large, {decomposed} decomposed"
        );
    }
}
