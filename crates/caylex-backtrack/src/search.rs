use crate::{
    Partition, SparseSet,
    generators::GeneratorList,
    orbits::OrbitPartition,
    prefix_table::{Entry, PrefixTable},
    trace::{RBase, TraceEvent, TraceMark, Tracer},
};
use caylex_core::{Error, GroupOrder, Result, validate_degree};
use caylex_permutation::Permutation;
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::mem::size_of;
use std::time::Instant;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

/// A refiner may only split cells in ways preserved by ALL permitted maps from
/// Left to Right. `is_satisfied` is the exact leaf condition; refinement may be
/// incomplete. `append_code` is required for structural canonicalization only.
pub trait Refiner: Send + Sync {
    fn degree(&self) -> usize;
    fn refine(
        &self,
        partition: &mut Partition,
        side: Side,
        context: &mut RefinementContext<'_>,
    ) -> bool;
    fn is_satisfied(&self, p: &Permutation) -> bool;
    /// Override when testing the leaf can fail, for example due to a nested
    /// search reaching a resource limit.
    fn try_is_satisfied(&self, p: &Permutation) -> Result<bool> {
        Ok(self.is_satisfied(p))
    }
    fn try_refine(
        &self,
        partition: &mut Partition,
        side: Side,
        context: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        Ok(self.refine(partition, side, context))
    }
    /// False for a transporter between distinct objects.
    fn is_stabilizer(&self) -> bool {
        true
    }
    /// Opt in only when append_code fully describes the structure being
    /// canonized, rather than an ambient-group constraint on possible maps.
    fn supports_canonicalization(&self) -> bool {
        false
    }
    fn append_code(&self, _order: &[u32], _side: Side, _code: &mut Vec<u64>) {}
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(StaticSession { refiner: self })
    }
    /// Optional ambient action for relative canonicalization. Exactly one
    /// refiner may provide it; structural refiners still provide exact codes.
    fn canonical_action(&self) -> Option<Box<dyn CanonicalAction + '_>> {
        None
    }
    /// True if one call reaches this refiner's own fixed point.
    fn reaches_fixpoint(&self) -> bool {
        false
    }
    /// True if cell splits by other refiners at the same search node can enable
    /// additional splits by this refiner. Unary/prefix-only refiners return false.
    fn depends_on_partition(&self) -> bool {
        true
    }
    /// Lower bound on heap memory owned by this refiner.
    fn memory_bytes(&self) -> usize {
        0
    }
    /// Whether this refiner's equivariance is established independently of
    /// any input: true for the engine's built-in refiners, which are audited
    /// and differentially tested. An order counted by a search whose refiners
    /// are all certified is trusted as a completeness certificate; otherwise
    /// the resulting chain is sampled (`caylex_bsgs::OrderCertificate`), so
    /// a refiner that breaks equivariance yields an error, not a wrong group.
    /// Return true only for a refiner whose equivariance is proved: a wrong
    /// claim lets such a refiner return a proper subgroup silently.
    fn certified_equivariant(&self) -> bool {
        false
    }
    /// The cell to branch on at a node whose partition is not discrete, or
    /// `None` to leave the choice to the engine (the smallest non-singleton
    /// cell, the first of equal sizes). The first refiner, in order, that
    /// answers decides. The answer must be the start of a non-singleton
    /// cell and, like refinement, equivariant: a function of the cells and
    /// of the structure this refiner describes, so that corresponding
    /// partitions (left and right, or two relabellings) get corresponding
    /// cells. A cell that is not a non-singleton cell is an error. The
    /// choice changes the search tree, so canonical labels and codes depend
    /// on it; the engine's own refiners never answer.
    fn target_cell(&self, _partition: &Partition, _side: Side) -> Option<usize> {
        None
    }
}
pub struct BranchContext<'a> {
    pub left_prefix: &'a [u32],
    pub right_prefix: &'a [u32],
    pub left_cells: &'a [usize],
    pub right_partition: &'a Partition,
    pub next_left: u32,
}
/// Mutable state belongs to one invocation, never to the shared refiner.
pub trait RefinerSession: Send {
    /// Stateful refinement on the reference path and on its corresponding image.
    /// Keys on the right must correspond to the fixed left reference keys.
    fn refine(
        &mut self,
        _partition: &mut Partition,
        _side: Side,
        _prefix: &[u32],
        _context: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        Ok(true)
    }
    fn prepare(&mut self, _rbase: &RBase) -> Result<u64> {
        Ok(0)
    }
    /// Clears `allowed[v]` for candidates `v` that cannot be the image of
    /// `next_left`. On entry `allowed[v]` is true exactly for the points of
    /// the branching cell that no earlier session excluded (before this
    /// release it was also true for every point off the cell); entries off
    /// the cell are never read, so a session may skip the false ones.
    fn filter_candidates(&mut self, _ctx: &BranchContext<'_>, _allowed: &mut [bool]) -> Result<()> {
        Ok(())
    }
    fn check(&mut self, p: &Permutation) -> bool;
    fn try_check(&mut self, p: &Permutation) -> Result<bool> {
        Ok(self.check(p))
    }
    /// Lower bound on heap memory owned by this session.
    fn memory_bytes(&self) -> usize {
        0
    }
}

/// A group action adapter, implemented outside the BSGS-independent engine.
/// Refinement must be equivariant under the ambient group, including the
/// ordering of its orbit colors. normalize_order returns an allowed labeling's
/// inverse, consistently across objects transported by the ambient group.
pub trait CanonicalAction: Send {
    fn refine(
        &mut self,
        partition: &mut Partition,
        prefix: &[u32],
        context: &mut RefinementContext<'_>,
    ) -> Result<bool>;
    fn normalize_order(&self, order: &[u32]) -> Result<Vec<u32>>;
    fn memory_bytes(&self) -> usize {
        0
    }
}
struct StaticSession<'a, T: Refiner + ?Sized> {
    refiner: &'a T,
}
impl<T: Refiner + ?Sized> RefinerSession for StaticSession<'_, T> {
    fn check(&mut self, p: &Permutation) -> bool {
        self.refiner.is_satisfied(p)
    }
    fn try_check(&mut self, p: &Permutation) -> Result<bool> {
        self.refiner.try_is_satisfied(p)
    }
}

fn check_sessions(sessions: &mut [Box<dyn RefinerSession + '_>], p: &Permutation) -> Result<bool> {
    for session in sessions {
        if !session.try_check(p)? {
            return Ok(false);
        }
    }
    Ok(true)
}
#[derive(Clone, Copy, Debug)]
pub struct SearchConfig {
    pub node_limit: u64,
    /// Largest number of branch points on a path. A search never branches
    /// deeper than the degree (each level individualises a point of a
    /// non-singleton cell), so the default `usize::MAX` imposes nothing;
    /// memory grows with the depth by about one orbit partition of the
    /// degree per level. Until 0.6.6 the default was 256, which rejected
    /// ordinary inputs of larger degree (the edgeless graph on 300 vertices,
    /// set stabilizers in `Sym(260)`).
    pub depth_limit: usize,
    pub time_limit_ms: Option<u64>,
    pub memory_limit_bytes: Option<usize>,
    pub orbit_pruning: bool,
    pub trace_pruning: bool,
    pub coset_pruning: bool,
    pub dynamic_constraints: bool,
}
impl SearchConfig {
    pub fn resource_limits(self) -> caylex_core::ResourceLimits {
        caylex_core::ResourceLimits {
            time_limit_ms: self.time_limit_ms,
            memory_limit_bytes: self.memory_limit_bytes,
        }
    }
}
impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            node_limit: 1_000_000,
            depth_limit: usize::MAX,
            time_limit_ms: None,
            memory_limit_bytes: None,
            orbit_pruning: true,
            trace_pruning: true,
            coset_pruning: true,
            dynamic_constraints: true,
        }
    }
}
#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    pub nodes: u64,
    pub leaves: u64,
    pub refinement_splits: u64,
    pub orbit_pruned: u64,
    /// Set by the caller after constructing the output BSGS, outside search.
    pub group_rebuilds: u64,
    pub trace_pruned: u64,
    pub orbit_updates: u64,
    pub prefix_closure_products: u64,
    pub rejected_leaves: u64,
    pub refinement_calls: u64,
    pub touched_cells: u64,
    pub constraint_pruned: u64,
    pub group_preparations: u64,
    pub coset_returns: u64,
    pub splitter_visits: u64,
    /// Results established by an exact algebraic criterion, with no search.
    pub early_exits: u64,
    pub peak_memory_bytes: usize,
    pub elapsed_ns: u64,
}
struct Scratch {
    counts: Vec<u32>,
    vertices: SparseSet,
    cells: SparseSet,
    parts: Vec<usize>,
    queue: VecDeque<usize>,
    queued: Vec<u64>,
    epoch: u64,
    signatures: Vec<Vec<(u64, u32)>>,
}
impl Scratch {
    fn new(n: usize) -> Self {
        Self {
            counts: vec![0; n],
            vertices: SparseSet::new(n),
            cells: SparseSet::new(n),
            parts: Vec::with_capacity(n),
            queue: VecDeque::with_capacity(n),
            queued: vec![0; n],
            epoch: 0,
            signatures: Vec::new(),
        }
    }
    fn clear_counts(&mut self) {
        for &v in &self.vertices.dense {
            self.counts[v] = 0;
            if !self.signatures.is_empty() {
                self.signatures[v].clear();
            }
        }
        self.vertices.clear();
        self.cells.clear();
    }
    fn enqueue(&mut self, cell: usize) {
        if self.queued[cell] != self.epoch {
            self.queued[cell] = self.epoch;
            self.queue.push_back(cell);
        }
    }
    fn is_queued(&self, cell: usize) -> bool {
        self.queued[cell] == self.epoch
    }
    /// Hopcroft's rule for the cell that just split into `parts` (cell
    /// starts, in order). Refinement keeps every cell either *covered* (the
    /// partition is, or once the queue is processed will be, equitable with
    /// respect to it) or queued. A covered cell `X` splitting into parts
    /// needs all but one of them queued: once the partition is equitable
    /// with respect to `X` and to every part but `Y`, the count to `Y` is the
    /// count to `X` minus the others, so it is equitable with respect to `Y`
    /// too. The part left out is the largest, the first of equal sizes. A
    /// queued `X` keeps its start, so its first part is still queued, and
    /// the others are added. The choice depends only on cell positions and
    /// sizes, so refinement stays equivariant.
    fn enqueue_parts(&mut self, p: &Partition, was_queued: bool) {
        let skip = if was_queued {
            None
        } else {
            let mut largest = 0;
            for (i, &part) in self.parts.iter().enumerate() {
                if p.cell(part).len() > p.cell(self.parts[largest]).len() {
                    largest = i;
                }
            }
            Some(largest)
        };
        for i in 0..self.parts.len() {
            if Some(i) != skip {
                self.enqueue(self.parts[i]);
            }
        }
    }
}
pub struct RefinementContext<'a> {
    scratch: &'a mut Scratch,
    tracer: &'a mut Tracer,
    stats: &'a mut SearchStats,
    frontier: Option<usize>,
}
#[derive(Clone, Copy)]
pub struct ColoredCsrView<'a> {
    pub offsets: &'a [usize],
    pub neighbors: &'a [u32],
    pub colors: &'a [u32],
}
impl RefinementContext<'_> {
    /// Static labels need only be applied at the root; cells never merge on descent.
    pub fn is_root(&self) -> bool {
        self.frontier.is_none()
    }
    fn seed_queue(&mut self, p: &Partition) {
        self.scratch.queue.clear();
        self.scratch.epoch = self.scratch.epoch.wrapping_add(1);
        if self.scratch.epoch == 0 {
            self.scratch.queued.fill(0);
            self.scratch.epoch = 1;
        }
        if let Some(mark) = self.frontier {
            // At `mark` the partition was equitable for this relation (the
            // parent node refined to a fixpoint), so every cell was covered.
            // Replaying the splits since then with Hopcroft's rule (see
            // `Scratch::enqueue_parts`) queues all a fixpoint needs.
            for (start, new_start, length) in p.splits_since(mark) {
                if self.scratch.is_queued(start) {
                    self.scratch.enqueue(new_start);
                } else if new_start - start <= length - (new_start - start) {
                    self.scratch.enqueue(start);
                } else {
                    self.scratch.enqueue(new_start);
                }
            }
        } else {
            for cell in p.cells() {
                self.scratch.enqueue(cell);
            }
        }
    }
    #[inline(always)]
    pub fn emit(&mut self, event: TraceEvent) -> bool {
        self.tracer.emit(event)
    }
    fn record_parts(&mut self, p: &Partition, tag: u32, cell: usize) -> bool {
        if self.scratch.parts.is_empty() {
            return self.emit(TraceEvent::Cell {
                tag,
                cell,
                key: self.scratch.counts[p.cell(cell)[0] as usize],
                size: p.cell(cell).len(),
            });
        }
        self.stats.refinement_splits += (self.scratch.parts.len() - 1) as u64;
        for i in 0..self.scratch.parts.len() {
            let c = self.scratch.parts[i];
            if !self.emit(TraceEvent::Cell {
                tag,
                cell: c,
                key: self.scratch.counts[p.cell(c)[0] as usize],
                size: p.cell(c).len(),
            }) {
                return false;
            }
        }
        true
    }
    pub fn split_by_labels(&mut self, p: &mut Partition, keys: &[u32], tag: u32) -> bool {
        self.labels(p, keys, tag, false)
    }
    /// Dynamic group keys must also agree on cells that are already uniform.
    /// Otherwise a previous refiner can make the partition discrete before
    /// another group has checked its induced singleton correspondence.
    pub fn split_by_labels_and_trace(&mut self, p: &mut Partition, keys: &[u32], tag: u32) -> bool {
        self.labels(p, keys, tag, true)
    }
    fn labels(&mut self, p: &mut Partition, keys: &[u32], tag: u32, trace_uniform: bool) -> bool {
        let mut cell = 0;
        while cell < p.degree() {
            let next = p.next_cell(cell);
            // Cells are consecutive runs of positions, so `next - cell` is
            // the length. A singleton cannot split: `split_by_key_into`
            // would leave `parts` empty, so only its uniform event remains.
            if next - cell == 1 {
                if trace_uniform {
                    let (accepted, after) = self.tracer.emit_singleton_cells(p, keys, tag, cell);
                    if !accepted {
                        return false;
                    }
                    cell = after;
                } else {
                    cell = next;
                }
                continue;
            }
            p.split_by_key_into(cell, keys, &mut self.scratch.parts);
            if !self.scratch.parts.is_empty() {
                self.stats.refinement_splits += (self.scratch.parts.len() - 1) as u64;
                for i in 0..self.scratch.parts.len() {
                    let c = self.scratch.parts[i];
                    if !self.emit(TraceEvent::Cell {
                        tag,
                        cell: c,
                        key: keys[p.cell(c)[0] as usize],
                        size: p.cell(c).len(),
                    }) {
                        return false;
                    }
                }
            } else if trace_uniform
                && !self.emit(TraceEvent::Cell {
                    tag,
                    cell,
                    key: keys[p.cell(cell)[0] as usize],
                    size: p.cell(cell).len(),
                })
            {
                return false;
            }
            cell = next;
        }
        true
    }
    /// Refine one directed CSR relation. Only vertices reached from a splitter
    /// and their cells are visited. Scratch arrays/queue/output are reused.
    pub fn refine_csr(
        &mut self,
        p: &mut Partition,
        offsets: &[usize],
        neighbors: &[u32],
        tag: u32,
    ) -> bool {
        self.seed_queue(p);
        while let Some(splitter) = self.scratch.queue.pop_front() {
            // No further split is possible. Exact structure is checked/encoded
            // at the leaf; this stopping rule is relabelling invariant.
            if p.is_discrete() {
                break;
            }
            self.scratch.queued[splitter] = 0;
            self.stats.splitter_visits += 1;
            self.scratch.clear_counts();
            if !self.emit(TraceEvent::Splitter {
                tag,
                cell: splitter,
                size: p.cell(splitter).len(),
            }) {
                return false;
            }
            // `counts` is zero exactly off `vertices` (cleared above), so a
            // vertex and its cell are recorded when it is first counted.
            for &v in p.cell(splitter) {
                for &w in &neighbors[offsets[v as usize]..offsets[v as usize + 1]] {
                    let w = w as usize;
                    if self.scratch.counts[w] == 0 {
                        self.scratch.vertices.insert_absent(w);
                        self.scratch.cells.insert(p.cell_of(w as u32));
                    }
                    self.scratch.counts[w] += 1;
                }
            }
            self.scratch.cells.dense.sort_unstable();
            for i in 0..self.scratch.cells.dense.len() {
                let cell = self.scratch.cells.dense[i];
                self.stats.touched_cells += 1;
                let was_queued = self.scratch.is_queued(cell);
                p.split_by_key_into(cell, &self.scratch.counts, &mut self.scratch.parts);
                if !self.record_parts(p, tag, cell) {
                    return false;
                }
                self.scratch.enqueue_parts(p, was_queued);
            }
        }
        self.scratch.clear_counts();
        true
    }
    /// Aggregate every edge color in one CSR pass per splitter. Signatures are
    /// exact sparse (color,count) vectors, never collision-prone hashes.
    pub fn refine_colored_csr(
        &mut self,
        p: &mut Partition,
        outgoing: ColoredCsrView<'_>,
        incoming: ColoredCsrView<'_>,
        tag: u32,
    ) -> bool {
        if self.scratch.signatures.is_empty() {
            self.scratch.signatures.resize_with(p.degree(), Vec::new);
        }
        self.seed_queue(p);
        while let Some(splitter) = self.scratch.queue.pop_front() {
            if p.is_discrete() {
                break;
            }
            self.scratch.queued[splitter] = 0;
            self.scratch.clear_counts();
            self.stats.splitter_visits += 1;
            if !self.emit(TraceEvent::Splitter {
                tag,
                cell: splitter,
                size: p.cell(splitter).len(),
            }) {
                return false;
            }
            for &v in p.cell(splitter) {
                for (direction, view) in [(0u64, outgoing), (1u64, incoming)] {
                    for index in view.offsets[v as usize]..view.offsets[v as usize + 1] {
                        let w = view.neighbors[index];
                        let color = (direction << 32) | u64::from(view.colors[index]);
                        // Signatures are empty exactly off `vertices`. Runs
                        // of one colour are counted in place; the sort and
                        // merge below give the same signature either way.
                        let signature = &mut self.scratch.signatures[w as usize];
                        match signature.last_mut() {
                            Some((last, count)) if *last == color => *count += 1,
                            last => {
                                if last.is_none() {
                                    self.scratch.vertices.insert_absent(w as usize);
                                    self.scratch.cells.insert(p.cell_of(w));
                                }
                                signature.push((color, 1));
                            }
                        }
                    }
                }
            }
            for &v in &self.scratch.vertices.dense {
                let signature = &mut self.scratch.signatures[v];
                signature.sort_unstable();
                let mut written = 0;
                for read in 0..signature.len() {
                    let (color, count) = signature[read];
                    if written > 0 && signature[written - 1].0 == color {
                        signature[written - 1].1 += count;
                    } else {
                        signature[written] = (color, count);
                        written += 1;
                    }
                }
                signature.truncate(written);
            }
            self.scratch.cells.dense.sort_unstable();
            for i in 0..self.scratch.cells.dense.len() {
                let cell = self.scratch.cells.dense[i];
                self.stats.touched_cells += 1;
                let was_queued = self.scratch.is_queued(cell);
                p.split_by_signature_into(cell, &self.scratch.signatures, &mut self.scratch.parts);
                if !self.scratch.parts.is_empty() {
                    self.stats.refinement_splits += (self.scratch.parts.len() - 1) as u64;
                }
                let parts = self.scratch.parts.len().max(1);
                for j in 0..parts {
                    let part = if self.scratch.parts.is_empty() {
                        cell
                    } else {
                        self.scratch.parts[j]
                    };
                    if !self.emit(TraceEvent::Cell {
                        tag,
                        cell: part,
                        key: 0,
                        size: p.cell(part).len(),
                    }) {
                        return false;
                    }
                    let vertex = p.cell(part)[0] as usize;
                    for k in 0..self.scratch.signatures[vertex].len() {
                        let (color, count) = self.scratch.signatures[vertex][k];
                        if !self.emit(TraceEvent::ColorCount {
                            tag,
                            cell: part,
                            color,
                            count,
                        }) {
                            return false;
                        }
                    }
                }
                self.scratch.enqueue_parts(p, was_queued);
                if p.is_discrete() {
                    self.scratch.clear_counts();
                    return true;
                }
            }
        }
        self.scratch.clear_counts();
        true
    }
}

#[derive(Debug)]
pub struct RawSearchResult {
    pub generators: Vec<Permutation>,
    pub representative: Option<Permutation>,
    pub canonical_order: Vec<u32>,
    pub canonical_code: Vec<u64>,
    pub rbase: RBase,
    pub stats: SearchStats,
    /// Exact order of the group generated by `generators`, established by the
    /// search itself (see `Search::order`). `None` for a transporter search,
    /// which stops at the first solution.
    pub order: Option<GroupOrder>,
}
struct Frame {
    candidates: Vec<u32>,
    orbits: Option<OrbitPartition>,
    sifter: PrefixTable,
    allowed: Vec<bool>,
}
impl Frame {
    fn memory_bytes(&self, degree: usize) -> usize {
        self.candidates.capacity() * size_of::<u32>()
            + self.allowed.capacity() * size_of::<bool>()
            + self
                .orbits
                .as_ref()
                .map_or(0, |_| degree * (4 * size_of::<usize>() + size_of::<u32>()))
            + self.sifter.memory_bytes(degree)
    }
}
/// A node of the depth-first search whose candidates are being explored:
/// what a recursive call kept in its frame.
struct Node {
    depth: usize,
    cell: usize,
    frame: Frame,
    /// Index into `frame.candidates` of the next candidate to consider.
    next: usize,
    use_orbits: bool,
    on_rbase: bool,
    orbits_active: bool,
    found: bool,
    /// Candidates proven equivalent to the reference point (see `Search::order`).
    equivalent: u32,
    /// The child currently searched below this node, if any.
    descent: Option<Descent>,
}
/// How to undo the individualization of a node's current candidate.
struct Descent {
    candidate: u32,
    partition_mark: usize,
    frontier: Option<usize>,
    trace_mark: TraceMark,
}
struct Search<'a> {
    degree: usize,
    refiners: &'a [&'a dyn Refiner],
    config: SearchConfig,
    canonical: bool,
    single: bool,
    started_at: Instant,
    refiner_memory_bytes: usize,
    partition: Partition,
    scratch: Scratch,
    tracer: Tracer,
    stats: SearchStats,
    prefix: Vec<u32>,
    rbase: Option<RBase>,
    generators: GeneratorList,
    representative: Option<Permutation>,
    best: Option<(Vec<u64>, Vec<u32>)>,
    frames: Vec<Option<Frame>>,
    sessions: Vec<Box<dyn RefinerSession + 'a>>,
    canonical_action: Option<(usize, Box<dyn CanonicalAction + 'a>)>,
    reference_partitions: Vec<Vec<usize>>,
    reference_positions: Vec<usize>,
    frontier: Option<usize>,
    refiner_queue: VecDeque<usize>,
    refiner_dirty: Vec<bool>,
    /// Product over the reference path of the number of candidates proven
    /// equivalent to the reference point under the solution group.
    ///
    /// Let `G` be the solution group and `b_0..b_{k-1}` the reference path.
    /// Refinement is `G`-equivariant, so an element fixing every `b_i` fixes
    /// the reference leaf and is the identity: the path is a base, and
    /// `|G| = prod_d |b_d^{G_d}|` with `G_d` the stabilizer of `b_0..b_{d-1}`.
    /// At the reference node of depth `d` the branching cell is `G_d`-invariant
    /// and every candidate `c` in it is decided exactly: a subtree returns
    /// `found` iff it contains the image of the reference leaf under some
    /// `g` in `G_d` with `b_d^g = c` (pruned siblings below are images of
    /// searched ones under prefix-stabilizing elements), and an orbit-pruned
    /// `c` shares the answer of the searched point in its orbit.
    order: GroupOrder,
}
impl<'a> Search<'a> {
    fn new(
        degree: usize,
        refiners: &'a [&'a dyn Refiner],
        config: SearchConfig,
        canonical: bool,
        single: bool,
    ) -> Result<Self> {
        validate_degree(degree)?;
        for r in refiners {
            if r.degree() != degree {
                return Err(Error::DegreeMismatch {
                    expected: degree,
                    actual: r.degree(),
                });
            }
        }
        let refiner_memory_bytes = refiners.iter().map(|r| r.memory_bytes()).sum();
        Ok(Self {
            degree,
            refiners,
            config,
            canonical,
            single,
            started_at: Instant::now(),
            refiner_memory_bytes,
            partition: Partition::new(&vec![0; degree])?,
            scratch: Scratch::new(degree),
            tracer: Tracer::new(config.trace_pruning, canonical),
            stats: SearchStats::default(),
            prefix: vec![],
            rbase: None,
            generators: GeneratorList::default(),
            representative: None,
            best: None,
            frames: vec![],
            sessions: refiners.iter().map(|r| (*r).session()).collect(),
            canonical_action: if canonical {
                refiners
                    .iter()
                    .enumerate()
                    .find_map(|(i, r)| r.canonical_action().map(|action| (i, action)))
            } else {
                None
            },
            reference_partitions: vec![],
            reference_positions: Vec::new(),
            frontier: None,
            refiner_queue: VecDeque::with_capacity(refiners.len()),
            refiner_dirty: vec![false; refiners.len()],
            order: GroupOrder::one(),
        })
    }
    fn current_memory_bytes(&self) -> usize {
        let session_bytes: usize = self
            .sessions
            .iter()
            .map(|s| s.memory_bytes())
            .sum::<usize>()
            + self.reference_positions.capacity() * size_of::<usize>();
        let partition_bytes = self.degree * 7 * size_of::<usize>()
            + self.partition.sort_buf.capacity() * size_of::<u64>();
        let scratch_bytes = self.scratch.counts.capacity() * size_of::<u32>()
            + self.scratch.queued.capacity() * size_of::<u64>()
            + self.scratch.parts.capacity() * size_of::<usize>()
            + self.scratch.queue.capacity() * size_of::<usize>()
            + self
                .scratch
                .signatures
                .iter()
                .map(|s| s.capacity() * size_of::<(u64, u32)>())
                .sum::<usize>();
        let shared_trace = match (&self.tracer.symmetry, &self.tracer.best) {
            (Some(s), Some(b)) if std::sync::Arc::ptr_eq(s, b) => s.capacity(),
            (s, b) => {
                s.as_ref().map_or(0, |v| v.capacity()) + b.as_ref().map_or(0, |v| v.capacity())
            }
        };
        let trace_bytes = (self.tracer.current.capacity() + shared_trace) * size_of::<TraceEvent>();
        let gen_bytes = self.generators.memory_bytes(self.degree);
        let ref_part_bytes: usize = self
            .reference_partitions
            .iter()
            .map(|p| p.capacity() * size_of::<usize>())
            .sum();
        let rbase_bytes = self.rbase.as_ref().map_or(0, |r| {
            (r.points.capacity() + r.order.capacity()) * size_of::<u32>()
                + r.trace.capacity() * size_of::<TraceEvent>()
                + r.partitions
                    .iter()
                    .map(|p| p.capacity() * size_of::<usize>())
                    .sum::<usize>()
        });
        let frame_bytes: usize = self
            .frames
            .iter()
            .flatten()
            .map(|f| f.memory_bytes(self.degree))
            .sum();
        let best_bytes = self.best.as_ref().map_or(0, |(code, ord)| {
            code.capacity() * size_of::<u64>() + ord.capacity() * size_of::<u32>()
        });
        self.refiner_memory_bytes
            + self
                .canonical_action
                .as_ref()
                .map_or(0, |(_, action)| action.memory_bytes())
            + session_bytes
            + partition_bytes
            + scratch_bytes
            + trace_bytes
            + gen_bytes
            + ref_part_bytes
            + rbase_bytes
            + frame_bytes
            + best_bytes
    }
    fn check_resource_limits(&mut self) -> Result<()> {
        caylex_core::resources::checkpoint()?;
        if let Some(limit_ms) = self.config.time_limit_ms {
            let elapsed = self.started_at.elapsed();
            self.stats.elapsed_ns = elapsed.as_nanos().min(u128::from(u64::MAX)) as u64;
            let elapsed_ms = elapsed.as_millis().min(u128::from(u64::MAX)) as u64;
            if elapsed_ms >= limit_ms {
                return Err(Error::TimeLimit {
                    elapsed_ms,
                    limit_ms,
                });
            }
        }
        if self.config.memory_limit_bytes.is_some() {
            self.stats.peak_memory_bytes = self
                .stats
                .peak_memory_bytes
                .max(self.current_memory_bytes());
        }
        Ok(())
    }
    fn refine(&mut self, side: Side) -> Result<bool> {
        self.refiner_queue.clear();
        self.refiner_queue.extend(0..self.refiners.len());
        self.refiner_dirty.fill(true);
        while let Some(i) = self.refiner_queue.pop_front() {
            self.refiner_dirty[i] = false;
            let count = self.partition.cell_count();
            let r = self.refiners[i];
            if !self.tracer.emit(TraceEvent::Refiner(i)) {
                return Ok(false);
            }
            self.stats.refinement_calls += 1;
            let mut context = RefinementContext {
                scratch: &mut self.scratch,
                tracer: &mut self.tracer,
                stats: &mut self.stats,
                frontier: self.frontier,
            };
            if !r.try_refine(&mut self.partition, side, &mut context)? {
                return Ok(false);
            }
            if let Some((action_index, action)) = &mut self.canonical_action {
                if *action_index == i
                    && !action.refine(&mut self.partition, &self.prefix, &mut context)?
                {
                    return Ok(false);
                }
            }
            if !self.canonical
                && self.config.dynamic_constraints
                && !self.sessions[i].refine(
                    &mut self.partition,
                    side,
                    &self.prefix,
                    &mut context,
                )?
            {
                return Ok(false);
            }
            if self.partition.cell_count() != count {
                for j in 0..self.refiners.len() {
                    if (j == i && r.reaches_fixpoint()) || !self.refiners[j].depends_on_partition()
                    {
                        continue;
                    }
                    if !self.refiner_dirty[j] {
                        self.refiner_dirty[j] = true;
                        self.refiner_queue.push_back(j);
                    }
                }
            }
        }
        Ok(self.tracer.emit(TraceEvent::EndRefine))
    }
    /// The cell to branch on (see [`Refiner::target_cell`]), or `None` for a
    /// discrete partition.
    fn target_cell(&self, side: Side) -> Result<Option<usize>> {
        if self.partition.is_discrete() {
            return Ok(None);
        }
        for r in self.refiners {
            if let Some(cell) = r.target_cell(&self.partition, side) {
                let points = if cell < self.degree {
                    self.partition.cell(cell)
                } else {
                    &[]
                };
                if points.len() < 2 || self.partition.cell_of(points[0]) != cell {
                    return Err(Error::InvalidConstraint(format!(
                        "refiner chose {cell}, which is not a non-singleton cell"
                    )));
                }
                return Ok(Some(cell));
            }
        }
        Ok(self.partition.branching_cell())
    }
    fn limit(&mut self, depth: usize) -> Result<()> {
        self.check_resource_limits()?;
        if self.stats.nodes >= self.config.node_limit {
            return Err(Error::SearchLimit {
                nodes: self.stats.nodes,
                limit: self.config.node_limit,
            });
        }
        if depth > self.config.depth_limit {
            return Err(Error::DepthLimit {
                depth,
                limit: self.config.depth_limit,
            });
        }
        self.stats.nodes += 1;
        Ok(())
    }
    fn build_rbase(&mut self) -> Result<()> {
        let trace_start = self.tracer.checkpoint();
        loop {
            self.limit(self.prefix.len())?;
            if !self.refine(Side::Left)? {
                return Err(Error::Verification("left RBase refinement failed".into()));
            }
            self.reference_partitions
                .push(self.partition.cell_assignment());
            let Some(cell) = self.target_cell(Side::Left)? else {
                break;
            };
            let vertex = *self.partition.cell(cell).iter().min().unwrap();
            self.tracer.emit(TraceEvent::Individualize {
                cell,
                size: self.partition.cell(cell).len(),
            });
            let mark = self.partition.checkpoint();
            self.partition.individualize(vertex);
            self.frontier = Some(mark);
            self.prefix.push(vertex);
        }
        self.tracer.emit(TraceEvent::Leaf);
        self.remember_reference_positions();
        self.rbase = Some(RBase {
            points: self.prefix.clone(),
            order: self.partition.vertices().to_vec(),
            trace: Vec::new(),
            partitions: std::mem::take(&mut self.reference_partitions),
        });
        self.tracer.set_symmetry();
        self.tracer.rollback(trace_start);
        // Subgroup and transporter searches (the callers) set no other
        // reference and no best trace: `leaf` sets the reference only while
        // `rbase` is `None`, and the best only in canonical mode.
        self.tracer.stop_recording();
        if self.config.dynamic_constraints {
            // RBase's public Vec remains compatible. Lend it the owned trace
            // only while sessions prepare; the tracer owns it during search.
            self.rbase.as_mut().unwrap().trace = self.tracer.take_symmetry_trace();
            for session in &mut self.sessions {
                self.stats.group_preparations += session.prepare(self.rbase.as_ref().unwrap())?;
            }
            self.tracer.symmetry = Some(std::sync::Arc::new(std::mem::take(
                &mut self.rbase.as_mut().unwrap().trace,
            )));
            self.check_resource_limits()?;
        }
        self.prefix.clear();
        self.partition = Partition::new(&vec![0; self.degree])?;
        self.frontier = None;
        Ok(())
    }
    /// Depth-first search of the whole tree from the root.
    ///
    /// The tree is walked with an explicit stack of [`Node`]s instead of
    /// recursion: a path is as long as the base (up to the degree), and one
    /// call frame per level overflowed the 1 MiB main-thread stack of Windows
    /// at degree 1500, aborting the process instead of returning a result.
    /// Each node does what one recursive call did, in the same order:
    /// [`Self::enter`] refines it and lists its candidates,
    /// [`Self::descend`] picks the next candidate that orbit pruning does not
    /// settle and individualizes it, [`Self::ascend`] undoes that and records
    /// the child's answer, and [`Self::complete`] multiplies the order once
    /// per reference node. The heap stack holds one node per level.
    fn visit(&mut self) -> Result<bool> {
        let mut stack = Vec::new();
        if let Some(found) = self.enter(0, &mut stack)? {
            return Ok(found);
        }
        // The answer of the child below the top node, when it has one.
        let mut answer = None;
        loop {
            let node = stack.last_mut().expect("the stack holds the current path");
            if let Some(hit) = answer.take() {
                self.ascend(node, hit);
            }
            let depth = node.depth;
            match self.descend(node)? {
                // A child answered at once is ascended from next; a child
                // pushed onto the stack is explored first.
                Some(true) => answer = self.enter(depth + 1, &mut stack)?,
                Some(false) => answer = Some(false),
                None => {
                    let node = stack.pop().expect("nonempty stack");
                    let found = self.complete(node);
                    if stack.is_empty() {
                        return Ok(found);
                    }
                    answer = Some(found);
                }
            }
        }
    }
    /// Refine the node at `depth`: a pruned node or a leaf is answered at
    /// once (`Some`), otherwise it is pushed onto `stack` with its branching
    /// cell as the candidate list (`None`).
    fn enter(&mut self, depth: usize, stack: &mut Vec<Node>) -> Result<Option<bool>> {
        self.limit(depth)?;
        if !self.refine(if self.canonical {
            Side::Left
        } else {
            Side::Right
        })? {
            self.stats.trace_pruned += 1;
            return Ok(Some(false));
        }
        let side = if self.canonical {
            Side::Left
        } else {
            Side::Right
        };
        let Some(cell) = self.target_cell(side)? else {
            return self.leaf().map(Some);
        };
        if self.frames.len() <= depth {
            self.frames.resize_with(depth + 1, || None);
        }
        let mut frame = self.frames[depth].take().unwrap_or_else(|| Frame {
            candidates: Vec::with_capacity(self.degree),
            orbits: None,
            sifter: PrefixTable::default(),
            allowed: vec![false; self.degree],
        });
        frame.candidates.clear();
        frame
            .candidates
            .extend_from_slice(self.partition.cell(cell));
        frame.candidates.sort_unstable();
        // Only the candidates (the branching cell) are marked: the search
        // reads no other entry, and sessions need test no other point.
        frame.allowed.fill(false);
        for &v in &frame.candidates {
            frame.allowed[v as usize] = true;
        }
        if !self.canonical && self.config.dynamic_constraints {
            let rbase = self.rbase.as_ref().unwrap();
            let Some(&next_left) = rbase.points.get(depth) else {
                self.stats.constraint_pruned += 1;
                self.frames[depth] = Some(frame);
                return Ok(Some(false));
            };
            let context = BranchContext {
                left_prefix: &rbase.points[..depth],
                right_prefix: &self.prefix,
                left_cells: &rbase.partitions[depth],
                right_partition: &self.partition,
                next_left,
            };
            for session in &mut self.sessions {
                session.filter_candidates(&context, &mut frame.allowed)?;
            }
        }
        // A single allowed candidate has no sibling to prune. Delay both
        // allocation and reset until a frame can actually use orbit pruning.
        let use_orbits = self.config.orbit_pruning
            && frame
                .candidates
                .iter()
                .filter(|&&v| frame.allowed[v as usize])
                .take(2)
                .count()
                > 1;
        let on_rbase = self
            .rbase
            .as_ref()
            .is_none_or(|r| r.points.starts_with(&self.prefix));
        stack.push(Node {
            depth,
            cell,
            frame,
            next: 0,
            use_orbits,
            on_rbase,
            orbits_active: false,
            found: false,
            equivalent: 0,
            descent: None,
        });
        Ok(None)
    }
    /// Individualize the next candidate of `node` that must be searched and
    /// return whether the trace allows its subtree (`None`: no candidate
    /// left). Candidates settled by the constraints or by orbit pruning are
    /// counted on the way.
    fn descend(&mut self, node: &mut Node) -> Result<Option<bool>> {
        let frame = &mut node.frame;
        while node.next < frame.candidates.len() {
            let candidate = frame.candidates[node.next];
            node.next += 1;
            if !frame.allowed[candidate as usize] {
                self.stats.constraint_pruned += 1;
                continue;
            }
            if node.orbits_active {
                let orbits = frame.orbits.as_mut().unwrap();
                // These orbits are a certified subgroup of the prefix
                // stabilizer. Once this candidate joins a searched orbit,
                // further generators cannot change its pruning decision.
                // Leave them pending for a later, still-uncovered candidate.
                while orbits.needs_search(candidate) && orbits.processed < self.generators.len() {
                    let g_idx = orbits.processed;
                    let g = &self.generators[g_idx];
                    orbits.processed += 1;
                    if self.prefix.iter().all(|&v| g.images()[v as usize] == v) {
                        orbits.union_permutation(g);
                        self.stats.orbit_updates += 1;
                    } else {
                        for Entry {
                            element: a,
                            inverse: a_inv,
                            ..
                        } in frame.sifter.entries()
                        {
                            if self.prefix.iter().all(|&pt| {
                                let t = a.images()[pt as usize];
                                g.images()[t as usize] == t
                            }) {
                                orbits.union_conjugated(a, g, a_inv);
                                self.stats.orbit_updates += 1;
                            }
                        }
                        for cand in [g.clone(), g.inverse()] {
                            let old_len = frame.sifter.len();
                            if let Some(stab) = frame.sifter.sift(cand, &self.prefix) {
                                orbits.union_permutation(&stab);
                                self.stats.orbit_updates += 1;
                            } else if frame.sifter.len() > old_len {
                                let Entry {
                                    element: a,
                                    inverse: a_inv,
                                    ..
                                } = &frame.sifter.entries()[frame.sifter.len() - 1];
                                for b in &self.generators[..g_idx] {
                                    if self.prefix.iter().all(|&pt| {
                                        let t = a.images()[pt as usize];
                                        b.images()[t as usize] == t
                                    }) {
                                        orbits.union_conjugated(a, b, a_inv);
                                        self.stats.orbit_updates += 1;
                                    }
                                }
                                let (products, residues) =
                                    frame.sifter.close(&self.prefix, old_len, orbits)?;
                                self.stats.prefix_closure_products += products;
                                self.stats.orbit_updates += residues;
                            }
                        }
                    }
                }
                if !orbits.needs_search(candidate) {
                    self.stats.orbit_pruned += 1;
                    node.equivalent += u32::from(node.on_rbase && orbits.is_found(candidate));
                    continue;
                }
            }
            let partition_mark = self.partition.checkpoint();
            let descent = Descent {
                candidate,
                partition_mark,
                frontier: self.frontier,
                trace_mark: self.tracer.checkpoint(),
            };
            let allowed = self.tracer.emit(TraceEvent::Individualize {
                cell: node.cell,
                size: self.partition.cell(node.cell).len(),
            });
            self.partition.individualize(candidate);
            self.frontier = Some(partition_mark);
            self.prefix.push(candidate);
            node.descent = Some(descent);
            if !allowed {
                self.stats.trace_pruned += 1;
            }
            return Ok(Some(allowed));
        }
        Ok(None)
    }
    /// Undo the descent into the current child of `node` and record whether
    /// its subtree held a solution (`hit`).
    fn ascend(&mut self, node: &mut Node, hit: bool) {
        let descent = node.descent.take().expect("a child was entered");
        self.prefix.pop();
        self.partition.rollback(descent.partition_mark);
        self.frontier = descent.frontier;
        self.tracer.rollback(descent.trace_mark);
        node.found |= hit;
        node.equivalent += u32::from(node.on_rbase && hit);
        if node.found && (self.single || (self.config.coset_pruning && !node.on_rbase)) {
            if !self.single {
                self.stats.coset_returns += 1;
            }
            // No further candidate of this node is searched.
            node.next = node.frame.candidates.len();
            return;
        }
        if node.use_orbits {
            let frame = &mut node.frame;
            if !node.orbits_active {
                frame
                    .orbits
                    .get_or_insert_with(|| OrbitPartition::new(self.degree))
                    .reset();
                frame.sifter.clear();
                node.orbits_active = true;
            }
            let orbits = frame.orbits.as_mut().unwrap();
            orbits.mark_searched(descent.candidate);
            if hit {
                orbits.mark_found(descent.candidate);
            }
        }
    }
    /// Finish a node whose candidates are exhausted; returns its answer.
    fn complete(&mut self, node: Node) -> bool {
        if node.on_rbase {
            // Each reference node is completed exactly once.
            self.order.multiply(node.equivalent);
        }
        self.frames[node.depth] = Some(node.frame);
        node.found
    }
    fn remember_reference_positions(&mut self) {
        self.reference_positions.resize(self.degree, 0);
        for (i, &v) in self.partition.vertices().iter().enumerate() {
            self.reference_positions[v as usize] = i;
        }
    }
    fn leaf(&mut self) -> Result<bool> {
        if !self.tracer.emit(TraceEvent::Leaf) {
            self.stats.trace_pruned += 1;
            return Ok(false);
        }
        self.stats.leaves += 1;
        if self.rbase.is_none() {
            self.remember_reference_positions();
            let rbase = RBase {
                points: self.prefix.clone(),
                order: self.partition.vertices().to_vec(),
                trace: Vec::new(),
                partitions: std::mem::take(&mut self.reference_partitions),
            };
            self.tracer.set_symmetry();
            self.rbase = Some(rbase);
        }
        let reference = self.rbase.as_ref().unwrap();
        let order = self.partition.vertices();
        let symmetry_candidate = self.tracer.symmetry_possible()
            && self.tracer.symmetry.as_ref().unwrap().len() == self.tracer.len()
            && reference.points.len() == self.prefix.len();
        let prefix_aligned = symmetry_candidate
            && reference
                .points
                .iter()
                .zip(&self.prefix)
                .all(|(&from, &to)| order[self.reference_positions[from as usize]] == to);
        let valid = if prefix_aligned {
            let mut images = vec![0; self.degree];
            for (&from, &to) in reference.order.iter().zip(order) {
                images[from as usize] = to;
            }
            let p = Permutation::new(images)?;
            let ok = check_sessions(&mut self.sessions, &p)?;
            if ok {
                if self.representative.is_none() {
                    self.representative = Some(p.clone());
                }
                if !self.single {
                    let g = if self.canonical {
                        p
                    } else {
                        self.representative
                            .as_ref()
                            .unwrap()
                            .inverse()
                            .compose(&p)?
                    };
                    self.generators.insert(g);
                }
            } else {
                self.stats.rejected_leaves += 1;
            }
            ok
        } else {
            false
        };
        if self.canonical {
            let normalized;
            let order = if let Some((_, action)) = &self.canonical_action {
                normalized = action.normalize_order(order)?;
                normalized.as_slice()
            } else {
                order
            };
            // The order is (trace, code): a leaf whose trace already compares
            // greater than the best can change nothing, so its code is not
            // built.
            let trace_cmp = self.best.as_ref().map(|_| self.tracer.canonical_cmp());
            if trace_cmp == Some(Ordering::Greater) {
                return Ok(valid);
            }
            let mut code = Vec::new();
            for r in self.refiners {
                r.append_code(order, Side::Left, &mut code);
            }
            let cmp = trace_cmp
                .zip(self.best.as_ref())
                .map(|(trace, (best, _))| trace.then_with(|| code.cmp(best)));
            match cmp {
                None | Some(Ordering::Less) => {
                    self.tracer.set_best();
                    self.best = Some((code, order.to_vec()));
                }
                Some(Ordering::Equal) if !self.single => {
                    if let Some((_, best_order)) = &self.best {
                        let mut images = vec![0; self.degree];
                        for (&from, &to) in best_order.iter().zip(order) {
                            images[from as usize] = to;
                        }
                        let p = Permutation::new(images)?;
                        if !p.is_identity()
                            && check_sessions(&mut self.sessions, &p)?
                            && !self.generators.contains(&p)
                        {
                            self.generators.insert(p);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(valid)
    }
    fn finish(mut self) -> RawSearchResult {
        let elapsed = self.started_at.elapsed();
        self.stats.elapsed_ns = elapsed.as_nanos().min(u128::from(u64::MAX)) as u64;
        let used = self.current_memory_bytes();
        self.stats.peak_memory_bytes = self.stats.peak_memory_bytes.max(used);
        let (canonical_code, canonical_order) = self.best.unwrap_or_default();
        // Drop the possibly shared best before moving the reference into the
        // public result, avoiding a final trace copy as well.
        self.tracer.best = None;
        self.rbase.as_mut().expect("RBase built").trace = self.tracer.take_symmetry_trace();
        RawSearchResult {
            order: (!self.single).then_some(self.order),
            generators: self.generators.into_vec(),
            representative: self.representative,
            canonical_order,
            canonical_code,
            rbase: self.rbase.expect("RBase built"),
            stats: self.stats,
        }
    }
}
/// Canonical ordering is by (exact refinement trace, structural leaf code).
/// All refiners must describe structures via append_code for this operation.
pub fn canonical_search(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
) -> Result<RawSearchResult> {
    canonical_search_with_generators(degree, refiners, config, &[])
}
pub fn canonical_search_with_generators(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
    generators: &[Permutation],
) -> Result<RawSearchResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let actions = refiners
        .iter()
        .filter(|r| r.canonical_action().is_some())
        .count();
    if actions > 1
        || refiners.iter().any(|r| {
            !r.is_stabilizer() || (!r.supports_canonicalization() && r.canonical_action().is_none())
        })
    {
        return Err(Error::InvalidConstraint(
            "canonical search requires structural stabilizer refiners and at most one ambient action".into(),
        ));
    }
    let mut s = Search::new(degree, refiners, config, true, false)?;
    for generator in generators {
        let mut valid = generator.degree() == degree;
        for refiner in refiners {
            if !valid || !refiner.try_is_satisfied(generator)? {
                valid = false;
                break;
            }
        }
        if !valid {
            return Err(Error::InvalidConstraint(
                "invalid known automorphism generator".into(),
            ));
        }
        s.generators.insert_ref(generator);
    }
    s.visit()?;
    s.check_resource_limits()?;
    Ok(s.finish())
}
pub fn subgroup_search(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
) -> Result<RawSearchResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    if refiners.iter().any(|r| !r.is_stabilizer()) {
        return Err(Error::InvalidConstraint(
            "subgroup search requires identical left/right objects".into(),
        ));
    }
    let mut s = Search::new(degree, refiners, config, false, false)?;
    s.build_rbase()?;
    s.visit()?;
    s.check_resource_limits()?;
    Ok(s.finish())
}
pub fn transporter_search(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
) -> Result<RawSearchResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let mut s = Search::new(degree, refiners, config, false, true)?;
    s.build_rbase()?;
    s.visit()?;
    s.check_resource_limits()?;
    Ok(s.finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reference_trace_is_complete_for_sessions_and_public_results() {
        struct TestRefiner;
        struct TestSession;
        impl Refiner for TestRefiner {
            fn degree(&self) -> usize {
                3
            }
            fn refine(&self, _: &mut Partition, _: Side, _: &mut RefinementContext<'_>) -> bool {
                true
            }
            fn is_satisfied(&self, _: &Permutation) -> bool {
                true
            }
            fn supports_canonicalization(&self) -> bool {
                true
            }
            fn session(&self) -> Box<dyn RefinerSession + '_> {
                Box::new(TestSession)
            }
        }
        impl RefinerSession for TestSession {
            fn prepare(&mut self, rbase: &RBase) -> Result<u64> {
                assert_eq!(rbase.trace.first(), Some(&TraceEvent::Refiner(0)));
                assert_eq!(rbase.trace.last(), Some(&TraceEvent::Leaf));
                Ok(1)
            }
            fn check(&mut self, _: &Permutation) -> bool {
                true
            }
        }
        let refiners: &[&dyn Refiner] = &[&TestRefiner];
        for dynamic_constraints in [false, true] {
            let config = SearchConfig {
                dynamic_constraints,
                ..SearchConfig::default()
            };
            for search in [subgroup_search, transporter_search, canonical_search] {
                let result = search(3, refiners, config).unwrap();
                assert_eq!(result.rbase.trace.first(), Some(&TraceEvent::Refiner(0)));
                assert_eq!(result.rbase.trace.last(), Some(&TraceEvent::Leaf));
            }
            assert_eq!(
                subgroup_search(3, refiners, config)
                    .unwrap()
                    .stats
                    .group_preparations,
                u64::from(dynamic_constraints)
            );
        }
    }
    fn apply(
        p: &mut Partition,
        offsets: &[usize],
        edges: &[u32],
        frontier: Option<usize>,
    ) -> SearchStats {
        let mut scratch = Scratch::new(p.degree());
        let mut tracer = Tracer::new(false, false);
        let mut stats = SearchStats::default();
        let mut context = RefinementContext {
            scratch: &mut scratch,
            tracer: &mut tracer,
            stats: &mut stats,
            frontier,
        };
        assert!(context.refine_csr(p, offsets, edges, 0));
        stats
    }
    #[test]
    fn colored_refinement_stops_tracing_after_discrete_split() {
        let mut partition = Partition::new(&[0, 1, 1, 2]).unwrap();
        let outgoing = ColoredCsrView {
            offsets: &[0, 3, 3, 3, 3],
            neighbors: &[1, 2, 3],
            colors: &[11, 12, 13],
        };
        let incoming = ColoredCsrView {
            offsets: &[0, 0, 0, 0, 0],
            neighbors: &[],
            colors: &[],
        };
        let mut scratch = Scratch::new(partition.degree());
        let mut tracer = Tracer::new(false, false);
        let mut stats = SearchStats::default();
        let mut context = RefinementContext {
            scratch: &mut scratch,
            tracer: &mut tracer,
            stats: &mut stats,
            frontier: None,
        };

        assert!(context.refine_colored_csr(&mut partition, outgoing, incoming, 1));
        assert!(partition.is_discrete());
        assert_eq!(context.stats.touched_cells, 1);
        assert!(context.tracer.current.iter().all(|event| {
            !matches!(event, TraceEvent::Cell { cell: 3, .. })
                && !matches!(event, TraceEvent::ColorCount { cell: 3, .. })
        }));
    }

    #[test]
    fn changed_cell_frontier_matches_full_equitable_refinement() {
        let n = 24;
        let mut rows = vec![vec![]; n];
        for v in 0..n {
            for w in v + 1..n {
                if (v * 7 + w * 11) % 9 < 3 {
                    rows[v].push(w as u32);
                    rows[w].push(v as u32);
                }
            }
        }
        let mut offsets = vec![0];
        let mut edges = vec![];
        for row in rows {
            edges.extend(row);
            offsets.push(edges.len());
        }
        for vertex in 0..n as u32 {
            let mut full = Partition::new(&vec![0; n]).unwrap();
            let mut incremental = Partition::new(&vec![0; n]).unwrap();
            apply(&mut full, &offsets, &edges, None);
            apply(&mut incremental, &offsets, &edges, None);
            let mark = incremental.checkpoint();
            full.individualize(vertex);
            incremental.individualize(vertex);
            apply(&mut full, &offsets, &edges, None);
            apply(&mut incremental, &offsets, &edges, Some(mark));
            for a in 0..n as u32 {
                for b in 0..n as u32 {
                    assert_eq!(
                        full.cell_of(a) == full.cell_of(b),
                        incremental.cell_of(a) == incremental.cell_of(b)
                    );
                }
            }
            // Queue orders can reach discreteness at different times. Neither
            // order universally minimizes work; their partitions must agree.
        }
    }
}
