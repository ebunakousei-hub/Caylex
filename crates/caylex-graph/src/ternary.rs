//! Finite structures with ternary relations (partial binary operations),
//! their automorphism groups, canonical forms and isomorphisms, by partition
//! backtrack with a refiner that reads the operations directly.
//!
//! A [`TernaryStructure`] on the points `0..n` has a colour per point,
//! coloured arcs, and partial binary operations `(x, y) ↦ x ∘ y`, each with
//! a kind (an invariant label). The composition of a finite category
//! (on its non-identity morphisms) and the conjugation and product of a
//! group restricted to a union of conjugacy classes are such operations.
//! Encoding a ternary relation as a digraph needs a vertex per triple, and
//! the colour refinement of that digraph cannot see equal entries of a
//! triple; this refiner needs neither.
//!
//! **Refinement.** Every cell carries a label. Each point `v` carries the
//! sum of `H(kind, position, pattern, labels of the other two entries)` over
//! the triples it occurs in (one term per position it occupies; `pattern`
//! records which entries are equal), plus `H(kind, direction, label of the
//! other end)` over its arcs. `H` is a fixed 64-bit mixing function. Cells
//! are split by this sum until it is constant on every cell: the fixpoint
//! is the colour refinement of the ternary hypergraph. A collision of `H`
//! can only make it coarser, never wrong.
//!
//! **Labels and equivariance.** At the root, labels are cell numbers. When
//! a cell splits in two, the larger part (the first of equal sizes) keeps
//! the label and the other part gets the next fresh label (Hopcroft's rule:
//! a point is relabelled `O(log n)` times along a path); a split into more
//! parts relabels all but the largest. When a point is relabelled, only the
//! terms of the triples and arcs containing it change. A node resumes from
//! the state of the deepest kept call on its search path and replays the
//! splits made since (by individualization or other refiners) with the
//! same rule; the replay is checked exactly against the partition, and a
//! mismatch is an error rather than a silent non-equivariant refinement.
//! Labels, sums, split order and trace are thus functions of the structure
//! and of the split history, computed by the same rule on both sides of a
//! relabelling: the refinement is equivariant.
//!
//! **Cost.** The root computes the sums once, `O(n + A + T)` for `A` arcs
//! and `T` triples. Afterwards a relabelled point costs its degree, and a
//! node costs `O(n)` to restore and check its starting state, within a
//! memory budget for the kept states ([`SNAPSHOT_BUDGET_BYTES`]).
//!
//! **Target cell.** [`TargetCell::Largest`] branches on the largest
//! non-singleton cell instead of the engine's smallest. For groups this
//! individualizes generic elements (which often generate) instead of rare
//! ones: `Aut(BC1024)` takes 0.91 s with the smallest cell and 0.31 s with
//! the largest (see `docs/autgroup-2026-11-27.md`).
use crate::GraphResult;
use caylex_backtrack::{Partition, RefinementContext, Refiner, SearchConfig, Side, TraceEvent};
use caylex_core::{Error, Result, validate_degree};
use caylex_permutation::Permutation;
use std::sync::Mutex;

/// Version of the codes of [`TernaryStructure::analyze`]: equal codes under
/// one version mean isomorphic structures.
pub const TERNARY_CODE_VERSION: u32 = 1;
/// Memory for the kept states of the current search path.
pub const SNAPSHOT_BUDGET_BYTES: usize = 64 << 20;
const CODE_TAG: u64 = 0x7E2A_2A00_0000_0001;

/// A partial binary operation on `0..n`, stored by rows (sorted by the
/// second argument) with column and result indices. Each defined product
/// `x ∘ y = z` is a triple `(x, y, z)`; storage is 24 bytes per triple.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operation {
    kind: u32,
    row_start: Vec<usize>,
    /// `(y, x ∘ y)` for the row of `x`.
    row: Vec<(u32, u32)>,
    col_start: Vec<usize>,
    /// `(x, x ∘ y)` for the column of `y`.
    col: Vec<(u32, u32)>,
    res_start: Vec<usize>,
    /// `(x, y)` with `x ∘ y = z`, for `z`.
    res: Vec<(u32, u32)>,
}
impl Operation {
    /// The operation whose row of `x` is what `row(x, buffer)` pushes into
    /// the (cleared) buffer: pairs `(y, x ∘ y)` in any order, each `y` at
    /// most once.
    pub fn from_rows(
        n: usize,
        kind: u32,
        mut row: impl FnMut(u32, &mut Vec<(u32, u32)>),
    ) -> Result<Self> {
        validate_degree(n)?;
        let mut row_start = Vec::with_capacity(n + 1);
        let mut entries: Vec<(u32, u32)> = Vec::new();
        let mut buffer = Vec::new();
        for x in 0..n as u32 {
            row_start.push(entries.len());
            buffer.clear();
            row(x, &mut buffer);
            buffer.sort_unstable();
            if buffer.windows(2).any(|w| w[0].0 == w[1].0) {
                return Err(Error::InvalidConstraint(format!(
                    "operation row {x} defines a product twice"
                )));
            }
            if buffer
                .iter()
                .any(|&(y, z)| y as usize >= n || z as usize >= n)
            {
                return Err(Error::InvalidConstraint(format!(
                    "operation row {x} leaves 0..{n}"
                )));
            }
            entries.extend_from_slice(&buffer);
        }
        row_start.push(entries.len());
        let index = |key: &dyn Fn(u32, u32, u32) -> (u32, (u32, u32))| {
            let mut start = vec![0usize; n + 1];
            for x in 0..n {
                for &(y, z) in &entries[row_start[x]..row_start[x + 1]] {
                    start[key(x as u32, y, z).0 as usize + 1] += 1;
                }
            }
            for i in 0..n {
                start[i + 1] += start[i];
            }
            let mut cursor = start[..n].to_vec();
            let mut list = vec![(0, 0); entries.len()];
            for x in 0..n {
                for &(y, z) in &entries[row_start[x]..row_start[x + 1]] {
                    let (at, value) = key(x as u32, y, z);
                    list[cursor[at as usize]] = value;
                    cursor[at as usize] += 1;
                }
            }
            (start, list)
        };
        let (col_start, col) = index(&|x, y, z| (y, (x, z)));
        let (res_start, res) = index(&|x, y, z| (z, (x, y)));
        Ok(Self {
            kind,
            row_start,
            row: entries,
            col_start,
            col,
            res_start,
            res,
        })
    }
    pub fn kind(&self) -> u32 {
        self.kind
    }
    /// The number of defined products.
    pub fn len(&self) -> usize {
        self.row.len()
    }
    pub fn is_empty(&self) -> bool {
        self.row.is_empty()
    }
    /// `x ∘ y`, if defined.
    pub fn get(&self, x: u32, y: u32) -> Option<u32> {
        let row = self.row_of(x);
        row.binary_search_by_key(&y, |&(y, _)| y)
            .ok()
            .map(|i| row[i].1)
    }
    /// The pairs `(y, x ∘ y)`, sorted by `y`.
    pub fn row_of(&self, x: u32) -> &[(u32, u32)] {
        &self.row[self.row_start[x as usize]..self.row_start[x as usize + 1]]
    }
    fn col_of(&self, y: u32) -> &[(u32, u32)] {
        &self.col[self.col_start[y as usize]..self.col_start[y as usize + 1]]
    }
    fn res_of(&self, z: u32) -> &[(u32, u32)] {
        &self.res[self.res_start[z as usize]..self.res_start[z as usize + 1]]
    }
    fn bytes(&self) -> usize {
        3 * self.row.len() * size_of::<(u32, u32)>() + 3 * self.row_start.len() * size_of::<usize>()
    }
}

/// A partial binary operation `(x, y) ↦ x ∘ y` on `0..n`, seen through
/// its triples `(x, y, x ∘ y)`. [`Operation`] stores them; other sources
/// can read them from tables they already have, or compute them.
pub trait TripleSource: Send + Sync + std::fmt::Debug {
    /// `n`.
    fn points(&self) -> usize;
    /// An invariant label of the operation (operations of one kind must
    /// correspond under isomorphisms).
    fn kind(&self) -> u32;
    /// The number of triples.
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// Calls `f(y, x ∘ y)` for every product defined in the row of `x`.
    fn row(&self, x: u32, f: &mut dyn FnMut(u32, u32));
    /// Calls `f(x, x ∘ y)` for every product defined in the column of `y`.
    fn column(&self, y: u32, f: &mut dyn FnMut(u32, u32));
    /// Calls `f(x, y)` for every pair with `x ∘ y = z`.
    fn factors(&self, z: u32, f: &mut dyn FnMut(u32, u32));
    /// `x ∘ y`, if defined.
    fn get(&self, x: u32, y: u32) -> Option<u32>;
    /// Heap memory owned by the source.
    fn memory_bytes(&self) -> usize {
        0
    }
}

impl TripleSource for Operation {
    fn points(&self) -> usize {
        self.row_start.len() - 1
    }
    fn kind(&self) -> u32 {
        self.kind
    }
    fn len(&self) -> usize {
        self.row.len()
    }
    fn row(&self, x: u32, f: &mut dyn FnMut(u32, u32)) {
        for &(y, z) in self.row_of(x) {
            f(y, z);
        }
    }
    fn column(&self, y: u32, f: &mut dyn FnMut(u32, u32)) {
        for &(x, z) in self.col_of(y) {
            f(x, z);
        }
    }
    fn factors(&self, z: u32, f: &mut dyn FnMut(u32, u32)) {
        for &(x, y) in self.res_of(z) {
            f(x, y);
        }
    }
    fn get(&self, x: u32, y: u32) -> Option<u32> {
        Operation::get(self, x, y)
    }
    fn memory_bytes(&self) -> usize {
        self.bytes()
    }
}

/// A total operation on `0..n` whose every row `y ↦ x ∘ y` is a bijection
/// (conjugation in a group, the action of a quasigroup), stored as its rows
/// and their inverses: 8 bytes per triple, against 24 for an [`Operation`].
/// Columns and factorizations are read off the two tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BijectiveRows {
    kind: u32,
    n: usize,
    /// `table[x * n + y] = x ∘ y`.
    table: Vec<u32>,
    /// `inverse[x * n + z] = y` with `x ∘ y = z`.
    inverse: Vec<u32>,
}
impl BijectiveRows {
    /// From `table[x * n + y] = x ∘ y`; fails unless every row is a
    /// bijection of `0..n`.
    pub fn new(n: usize, kind: u32, table: Vec<u32>) -> Result<Self> {
        validate_degree(n)?;
        if table.len() != n * n {
            return Err(Error::InvalidConstraint("table of the wrong size".into()));
        }
        let mut inverse = vec![u32::MAX; n * n];
        for x in 0..n {
            for y in 0..n {
                let z = table[x * n + y] as usize;
                if z >= n || inverse[x * n + z] != u32::MAX {
                    return Err(Error::InvalidConstraint(format!(
                        "row {x} of the operation is not a bijection"
                    )));
                }
                inverse[x * n + z] = y as u32;
            }
        }
        Ok(Self {
            kind,
            n,
            table,
            inverse,
        })
    }
}
impl TripleSource for BijectiveRows {
    fn points(&self) -> usize {
        self.n
    }
    fn kind(&self) -> u32 {
        self.kind
    }
    fn len(&self) -> usize {
        self.table.len()
    }
    fn row(&self, x: u32, f: &mut dyn FnMut(u32, u32)) {
        let start = x as usize * self.n;
        for (y, &z) in self.table[start..start + self.n].iter().enumerate() {
            f(y as u32, z);
        }
    }
    fn column(&self, y: u32, f: &mut dyn FnMut(u32, u32)) {
        for x in 0..self.n {
            f(x as u32, self.table[x * self.n + y as usize]);
        }
    }
    fn factors(&self, z: u32, f: &mut dyn FnMut(u32, u32)) {
        for x in 0..self.n {
            f(x as u32, self.inverse[x * self.n + z as usize]);
        }
    }
    fn get(&self, x: u32, y: u32) -> Option<u32> {
        self.table.get(x as usize * self.n + y as usize).copied()
    }
    fn memory_bytes(&self) -> usize {
        (self.table.len() + self.inverse.len()) * size_of::<u32>()
    }
}

/// Coloured points, coloured arcs and partial binary operations on `0..n`
/// (see the module documentation).
#[derive(Debug)]
pub struct TernaryStructure<'a> {
    colors: Vec<u32>,
    /// Arcs sorted by `(source, target, colour)`, and their CSR in both
    /// directions as `(other end, colour)`.
    arcs: Vec<(u32, u32, u32)>,
    out_start: Vec<usize>,
    out: Vec<(u32, u32)>,
    in_start: Vec<usize>,
    inc: Vec<(u32, u32)>,
    operations: Vec<Box<dyn TripleSource + 'a>>,
}
impl<'a> TernaryStructure<'a> {
    pub fn new(
        colors: Vec<u32>,
        arcs: &[(u32, u32, u32)],
        operations: Vec<Box<dyn TripleSource + 'a>>,
    ) -> Result<Self> {
        let n = colors.len();
        validate_degree(n)?;
        // Labels stay below `n` plus the number of splits on a path.
        if 2 * n > u32::MAX as usize {
            return Err(Error::InvalidConstraint(format!("{n} points are too many")));
        }
        if arcs
            .iter()
            .any(|&(a, b, _)| a as usize >= n || b as usize >= n)
        {
            return Err(Error::InvalidGraph("arc endpoint outside domain".into()));
        }
        if operations.iter().any(|op| op.points() != n) {
            return Err(Error::InvalidConstraint(
                "operation on a different number of points".into(),
            ));
        }
        let mut arcs = arcs.to_vec();
        arcs.sort_unstable();
        if arcs.windows(2).any(|w| w[0] == w[1]) {
            return Err(Error::InvalidGraph("duplicate colored arc".into()));
        }
        let csr = |key: ArcKey<'_>| {
            let mut start = vec![0usize; n + 1];
            for arc in &arcs {
                start[key(arc).0 as usize + 1] += 1;
            }
            for i in 0..n {
                start[i + 1] += start[i];
            }
            let mut cursor = start[..n].to_vec();
            let mut list = vec![(0, 0); arcs.len()];
            for arc in &arcs {
                let (at, value) = key(arc);
                list[cursor[at as usize]] = value;
                cursor[at as usize] += 1;
            }
            (start, list)
        };
        let (out_start, out) = csr(&|&(a, b, c)| (a, (b, c)));
        let (in_start, inc) = csr(&|&(a, b, c)| (b, (a, c)));
        Ok(Self {
            colors,
            arcs,
            out_start,
            out,
            in_start,
            inc,
            operations,
        })
    }
    pub fn degree(&self) -> usize {
        self.colors.len()
    }
    pub fn colors(&self) -> &[u32] {
        &self.colors
    }
    pub fn operations(&self) -> &[Box<dyn TripleSource + 'a>] {
        &self.operations
    }
    fn out_of(&self, v: u32) -> &[(u32, u32)] {
        &self.out[self.out_start[v as usize]..self.out_start[v as usize + 1]]
    }
    fn in_of(&self, v: u32) -> &[(u32, u32)] {
        &self.inc[self.in_start[v as usize]..self.in_start[v as usize + 1]]
    }
    /// Whether `p` (point `v` to `p[v]`) is an isomorphism onto `target`:
    /// a bijection preserving colours, arcs and every operation. Images of
    /// arcs and products are looked up in `target`; equal counts make the
    /// injective maps onto.
    pub fn maps_onto(&self, target: &Self, p: &[u32]) -> bool {
        let n = self.degree();
        if p.len() != n || target.degree() != n || self.arcs.len() != target.arcs.len() {
            return false;
        }
        let mut hit = vec![false; n];
        if !p
            .iter()
            .all(|&x| (x as usize) < n && !std::mem::replace(&mut hit[x as usize], true))
        {
            return false;
        }
        if (0..n).any(|v| self.colors[v] != target.colors[p[v] as usize]) {
            return false;
        }
        if !self.arcs.iter().all(|&(a, b, c)| {
            target
                .arcs
                .binary_search(&(p[a as usize], p[b as usize], c))
                .is_ok()
        }) {
            return false;
        }
        self.operations.len() == target.operations.len()
            && self
                .operations
                .iter()
                .zip(&target.operations)
                .all(|(left, right)| {
                    left.kind() == right.kind()
                        && left.len() == right.len()
                        && (0..n as u32).all(|x| {
                            let mut ok = true;
                            left.row(x, &mut |y, z| {
                                ok = ok
                                    && right.get(p[x as usize], p[y as usize])
                                        == Some(p[z as usize]);
                            });
                            ok
                        })
                })
    }
    /// `Aut`, a canonical labelling and the canonical code
    /// ([`TERNARY_CODE_VERSION`]) by one canonical search.
    pub fn analyze(&self, config: SearchConfig, target: TargetCell) -> Result<GraphResult> {
        let refiner = TernaryRefiner::new(self).with_target(target);
        crate::analyze(self.degree(), &refiner, config)
    }
    /// An isomorphism `self -> other` (checked by [`Self::maps_onto`] at the
    /// leaf of a transporter search), or `None`.
    pub fn isomorphism_to(
        &self,
        other: &Self,
        config: SearchConfig,
        target: TargetCell,
    ) -> Result<Option<Permutation>> {
        if self.degree() != other.degree() {
            return Ok(None);
        }
        let refiner = TernaryRefiner::transporter(self, other)?.with_target(target);
        Ok(
            caylex_backtrack::transporter_search(self.degree(), &[&refiner], config)?
                .representative,
        )
    }
    fn bytes(&self) -> usize {
        self.colors.len() * size_of::<u32>()
            + self.arcs.len() * (size_of::<(u32, u32, u32)>() + 2 * size_of::<(u32, u32)>())
            + self
                .operations
                .iter()
                .map(|op| op.memory_bytes())
                .sum::<usize>()
    }
}

/// Which cell the search branches on (see the module documentation).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum TargetCell {
    /// The engine's rule: the smallest non-singleton cell.
    #[default]
    Smallest,
    /// The largest non-singleton cell, the first of equal sizes.
    Largest,
}

const FIRST: usize = 0;
const SECOND: usize = 1;
const RESULT: usize = 2;
/// Kinds of terms: operation kinds and positions are mixed into the salt.
fn salt(parts: [u64; 3]) -> u64 {
    mix(mix(parts[0].wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ parts[1]) ^ (parts[2] << 17))
}
/// SplitMix64's finalizer, a bijection of `u64`.
const fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
/// `H(salt, x, y)`: injective in `(x, y)` for a fixed salt.
fn term(salt: u64, x: u32, y: u32) -> u64 {
    mix((u64::from(x) << 32 | u64::from(y)) ^ salt)
}
/// Which entries of a triple `(x, y, z)` are equal.
fn pattern(x: u32, y: u32, z: u32) -> usize {
    usize::from(x == y) | (usize::from(z == x) << 1) | (usize::from(z == y) << 2)
}

/// The refiner of a ternary structure, or of a transport between two (see
/// the module documentation).
pub struct TernaryRefiner<'a> {
    left: &'a TernaryStructure<'a>,
    right: &'a TernaryStructure<'a>,
    stabilizer: bool,
    target: TargetCell,
    /// Salts of triple terms, by operation, position and pattern.
    triple_salts: Vec<[[u64; 8]; 3]>,
    /// Salts of arc terms, by colour index and direction.
    arc_salts: Vec<[u64; 2]>,
    arc_colors: Vec<u32>,
    max_depth: usize,
    path: Mutex<Vec<Snapshot>>,
}

/// The state a call ended with, kept for the calls below it.
struct Snapshot {
    checkpoint: usize,
    cells: Vec<u32>,
    labels: Vec<u32>,
    hash: Vec<u64>,
    next_label: u32,
}

/// Points to relabel, with their new labels.
type Relabels = Vec<(u32, u32)>;
/// Where an arc is filed in a CSR, and what is stored there.
type ArcKey<'a> = &'a dyn Fn(&(u32, u32, u32)) -> (u32, (u32, u32));

/// Scratch of one refinement call.
struct State {
    /// The label of each point's cell, as the sums currently assume.
    /// Distinct cells have distinct labels.
    labels: Vec<u32>,
    next_label: u32,
    hash: Vec<u64>,
    keys: Vec<u32>,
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

impl<'a> TernaryRefiner<'a> {
    pub fn new(structure: &'a TernaryStructure<'a>) -> Self {
        Self::build(structure, structure, true)
    }
    /// Maps from `left` to `right` (a transporter search).
    pub fn transporter(
        left: &'a TernaryStructure<'a>,
        right: &'a TernaryStructure<'a>,
    ) -> Result<Self> {
        if left.degree() != right.degree() {
            return Err(Error::DegreeMismatch {
                expected: left.degree(),
                actual: right.degree(),
            });
        }
        Ok(Self::build(left, right, std::ptr::eq(left, right)))
    }
    fn build(
        left: &'a TernaryStructure<'a>,
        right: &'a TernaryStructure<'a>,
        stabilizer: bool,
    ) -> Self {
        let n = left.degree();
        // Operation kinds are labels; salts must not depend on positions in
        // the list, so they are drawn from the kinds themselves.
        let triple_salts = left
            .operations
            .iter()
            .map(|op| {
                let mut s = [[0; 8]; 3];
                for (i, row) in s.iter_mut().enumerate() {
                    for (p, value) in row.iter_mut().enumerate() {
                        *value = salt([u64::from(op.kind()), 1 + i as u64, p as u64]);
                    }
                }
                s
            })
            .collect();
        let mut arc_colors: Vec<u32> = left
            .arcs
            .iter()
            .chain(&right.arcs)
            .map(|&(_, _, c)| c)
            .collect();
        arc_colors.sort_unstable();
        arc_colors.dedup();
        let arc_salts = arc_colors
            .iter()
            .map(|&c| [salt([u64::from(c), 8, 0]), salt([u64::from(c), 9, 0])])
            .collect();
        let snapshot_bytes = n * (2 * size_of::<u32>() + size_of::<u64>()) + 64;
        Self {
            left,
            right,
            stabilizer,
            target: TargetCell::Smallest,
            triple_salts,
            arc_salts,
            arc_colors,
            max_depth: (SNAPSHOT_BUDGET_BYTES / snapshot_bytes).max(1),
            path: Mutex::new(Vec::new()),
        }
    }
    pub fn with_target(mut self, target: TargetCell) -> Self {
        self.target = target;
        self
    }
    /// Keeps at most `depth` (at least one) states on the search path.
    /// Results are comparable only under the same setting.
    pub fn keep_depth(mut self, depth: usize) -> Self {
        self.max_depth = depth.max(1);
        self
    }
    fn structure(&self, side: Side) -> &TernaryStructure<'a> {
        match side {
            Side::Left => self.left,
            Side::Right => self.right,
        }
    }
    fn arc_salt(&self, color: u32, direction: usize) -> u64 {
        let i = self
            .arc_colors
            .binary_search(&color)
            .expect("a colour of an arc");
        self.arc_salts[i][direction]
    }

    fn state_from_scratch(&self, s: &TernaryStructure<'_>, labels: Vec<u32>) -> State {
        let n = labels.len();
        let mut hash = vec![0u64; n];
        for &(a, b, c) in &s.arcs {
            hash[a as usize] =
                hash[a as usize].wrapping_add(term(self.arc_salt(c, 0), labels[b as usize], 0));
            hash[b as usize] =
                hash[b as usize].wrapping_add(term(self.arc_salt(c, 1), labels[a as usize], 0));
        }
        for (op, salts) in s.operations.iter().zip(&self.triple_salts) {
            for x in 0..n as u32 {
                op.row(x, &mut |y, z| {
                    let points = [x, y, z];
                    let l = points.map(|w| labels[w as usize]);
                    let p = pattern(x, y, z);
                    for (i, &w) in points.iter().enumerate() {
                        let (u, v) = others(i, l);
                        hash[w as usize] = hash[w as usize].wrapping_add(term(salts[i][p], u, v));
                    }
                });
            }
        }
        State {
            labels,
            next_label: n as u32,
            hash,
            keys: vec![0; n],
            changed: Vec::new(),
            is_changed: vec![false; n],
        }
    }

    /// Relabels point `v` from `labels[v]` to `new`, updating every term
    /// that depends on it and marking the points whose sums change.
    fn relabel(&self, s: &TernaryStructure<'_>, v: u32, new: u32, state: &mut State) {
        let old = state.labels[v as usize];
        for &(w, c) in s.out_of(v) {
            let salt = self.arc_salt(c, 1);
            state.add(w, term(salt, new, 0), term(salt, old, 0));
        }
        for &(w, c) in s.in_of(v) {
            let salt = self.arc_salt(c, 0);
            state.add(w, term(salt, new, 0), term(salt, old, 0));
        }
        for (op, salts) in s.operations.iter().zip(&self.triple_salts) {
            // Each triple containing `v` once, whatever positions it
            // occupies. With three distinct entries (pattern 0, most
            // triples) only the two other entries' terms change, each
            // through `v`'s label, and that is written out; other patterns
            // go through `general_triple`.
            let [f, sd, r] = [salts[FIRST][0], salts[SECOND][0], salts[RESULT][0]];
            let change = (v, old, new);
            op.row(v, &mut |y, z| {
                if y != v && z != v && y != z {
                    let (ly, lz) = (state.labels[y as usize], state.labels[z as usize]);
                    state.add(y, term(sd, new, lz), term(sd, old, lz));
                    state.add(z, term(r, new, ly), term(r, old, ly));
                } else {
                    general_triple([v, y, z], change, salts, state);
                }
            });
            op.column(v, &mut |x, z| {
                if x == v {
                    return;
                }
                if z != v && x != z {
                    let (lx, lz) = (state.labels[x as usize], state.labels[z as usize]);
                    state.add(x, term(f, new, lz), term(f, old, lz));
                    state.add(z, term(r, lx, new), term(r, lx, old));
                } else {
                    general_triple([x, v, z], change, salts, state);
                }
            });
            op.factors(v, &mut |x, y| {
                if x == v || y == v {
                    return;
                }
                if x != y {
                    let (lx, ly) = (state.labels[x as usize], state.labels[y as usize]);
                    state.add(x, term(f, ly, new), term(f, ly, old));
                    state.add(y, term(sd, lx, new), term(sd, lx, old));
                } else {
                    general_triple([x, y, v], change, salts, state);
                }
            });
        }
        state.labels[v as usize] = new;
    }

    /// Splits the cells of `dirty` (sorted, distinct, non-singleton) by
    /// their sums, tracing each split; returns `false` if the trace rejects
    /// it. The points of every part but the largest go to `moved` with
    /// fresh labels.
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
            // `Partition` splits by `u32` keys; ranks order the parts as the
            // sums would.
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
                    tag: 1,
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

    /// The starting state of a call: from scratch at the root, otherwise the
    /// deepest kept state on the path with the splits made since replayed.
    /// Returns the relabellings to apply and whether the state is fresh.
    fn start(
        &self,
        s: &TernaryStructure<'_>,
        partition: &Partition,
        root: bool,
        path: &mut Vec<Snapshot>,
    ) -> Result<(State, Relabels, bool)> {
        let n = s.degree();
        if root {
            path.clear();
            let cells = (0..n as u32).map(|v| partition.cell_of(v) as u32).collect();
            return Ok((self.state_from_scratch(s, cells), Vec::new(), true));
        }
        let checkpoint = partition.checkpoint();
        while path.last().is_some_and(|k| k.checkpoint > checkpoint) {
            path.pop();
        }
        // A kept state at the current checkpoint may belong to a sibling
        // (one whose refinement made no split); its replay fails below and
        // it is dropped. States of ancestors always replay exactly.
        while let Some(kept) = path.last() {
            if let Some(resumed) = Self::replay(kept, partition) {
                return Ok((resumed.0, resumed.1, false));
            }
            path.pop();
        }
        Err(Error::Verification(
            "ternary refiner lost its path state".into(),
        ))
    }

    /// `kept` with the splits made since replayed: the smaller part of each
    /// (the second of equal sizes) is relabelled. `None` unless the replay
    /// arrives exactly at the current partition.
    fn replay(kept: &Snapshot, partition: &Partition) -> Option<(State, Relabels)> {
        let n = kept.cells.len();
        let mut state = State {
            labels: kept.labels.clone(),
            next_label: kept.next_label,
            hash: kept.hash.clone(),
            keys: vec![0; n],
            changed: Vec::new(),
            is_changed: vec![false; n],
        };
        let mut cells = kept.cells.clone();
        let mut moved = Vec::new();
        for (start, new_start, length) in partition.splits_since(kept.checkpoint) {
            let second = &partition.vertices()[new_start..start + length];
            if second.iter().any(|&w| cells[w as usize] as usize != start) {
                return None;
            }
            let first = &partition.vertices()[start..new_start];
            let relabelled = if second.len() > first.len() {
                first
            } else {
                second
            };
            let label = state.fresh_label();
            moved.extend(relabelled.iter().map(|&w| (w, label)));
            for &w in second {
                cells[w as usize] = new_start as u32;
            }
        }
        (0..n as u32)
            .all(|v| cells[v as usize] as usize == partition.cell_of(v))
            .then_some((state, moved))
    }
}

/// The term updates of a triple `points` containing `v` when `v` is
/// relabelled from `old` to `new` (`change = (v, old, new)`): the term of a
/// position changes iff `v` occupies another one.
fn general_triple(
    points: [u32; 3],
    (v, old, new): (u32, u32, u32),
    salts: &[[u64; 8]; 3],
    state: &mut State,
) {
    let p = pattern(points[0], points[1], points[2]);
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
            let (a, b) = others(i, after);
            let (c, d) = others(i, before);
            state.add(points[i], term(salts[i][p], a, b), term(salts[i][p], c, d));
        }
    }
}

/// The labels of the two positions other than `i`, in position order.
fn others(i: usize, l: [u32; 3]) -> (u32, u32) {
    match i {
        FIRST => (l[SECOND], l[RESULT]),
        SECOND => (l[FIRST], l[RESULT]),
        _ => (l[FIRST], l[SECOND]),
    }
}

impl Refiner for TernaryRefiner<'_> {
    fn degree(&self) -> usize {
        self.left.degree()
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn is_stabilizer(&self) -> bool {
        self.stabilizer
    }
    fn supports_canonicalization(&self) -> bool {
        true
    }
    fn memory_bytes(&self) -> usize {
        let path = self.path.lock().map_or(0, |path| path.len());
        self.left.bytes()
            + if self.stabilizer {
                0
            } else {
                self.right.bytes()
            }
            + path * self.degree() * (2 * size_of::<u32>() + size_of::<u64>())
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
        side: Side,
        context: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        let s = self.structure(side);
        let root = context.is_root();
        if root && !context.split_by_labels(partition, &s.colors, 0) {
            return Ok(false);
        }
        let mut path = self.path.lock().unwrap_or_else(|e| e.into_inner());
        let (mut state, mut moved, fresh) = self.start(s, partition, root, &mut path)?;
        let mut dirty: Vec<usize> = if fresh {
            partition.cells().collect()
        } else {
            Vec::new()
        };
        loop {
            for &(v, label) in &moved {
                self.relabel(s, v, label, &mut state);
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
        // A state at a discrete partition has no use below it.
        let checkpoint = partition.checkpoint();
        if !partition.is_discrete() {
            if path.last().is_some_and(|k| k.checkpoint == checkpoint) {
                path.pop();
            }
            if path.len() < self.max_depth {
                path.push(Snapshot {
                    checkpoint,
                    cells: (0..s.degree() as u32)
                        .map(|v| partition.cell_of(v) as u32)
                        .collect(),
                    labels: state.labels,
                    hash: state.hash,
                    next_label: state.next_label,
                });
            }
        }
        Ok(true)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.left.maps_onto(self.right, p.images())
    }
    fn target_cell(&self, partition: &Partition, _side: Side) -> Option<usize> {
        match self.target {
            TargetCell::Smallest => None,
            TargetCell::Largest => partition
                .cells()
                .filter(|&c| partition.cell(c).len() > 1)
                .max_by_key(|&c| (partition.cell(c).len(), std::cmp::Reverse(c))),
        }
    }
    /// The structure in the order `order` (position `i` holds point
    /// `order[i]`): the colours in order, the arcs as a sorted list of
    /// positions, then each operation (kind, size, and its rows in the
    /// order of positions, each as its length and its sorted entries). The
    /// code determines the structure up to the order of its points.
    fn append_code(&self, order: &[u32], side: Side, out: &mut Vec<u64>) {
        let s = self.structure(side);
        let mut position = vec![0u32; order.len()];
        for (i, &v) in order.iter().enumerate() {
            position[v as usize] = i as u32;
        }
        let pos = |v: u32| u64::from(position[v as usize]);
        out.extend([CODE_TAG, order.len() as u64]);
        out.extend(order.iter().map(|&v| u64::from(s.colors[v as usize])));
        let mut arcs: Vec<(u64, u64)> = s
            .arcs
            .iter()
            .map(|&(a, b, c)| (pos(a) << 32 | pos(b), u64::from(c)))
            .collect();
        arcs.sort_unstable();
        out.push(arcs.len() as u64);
        for (ab, c) in arcs {
            out.extend([ab, c]);
        }
        // Each operation row by row in the order of positions; a row is its
        // length and the sorted `(position of y, position of x ∘ y)` words.
        let mut row = Vec::new();
        for op in &s.operations {
            out.extend([u64::from(op.kind()), op.len() as u64]);
            for &x in order {
                row.clear();
                op.row(x, &mut |y, z| row.push(pos(y) << 32 | pos(z)));
                row.sort_unstable();
                out.push(row.len() as u64);
                out.extend_from_slice(&row);
            }
        }
    }
}
