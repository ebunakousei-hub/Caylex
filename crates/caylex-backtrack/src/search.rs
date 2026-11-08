use crate::{
    Partition, SparseSet,
    orbits::OrbitPartition,
    trace::{RBase, TraceEvent, Tracer},
};
use caylex_core::{Error, Result, validate_degree};
use caylex_permutation::Permutation;
use std::collections::VecDeque;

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
    /// True if one call reaches this refiner's own fixed point.
    fn reaches_fixpoint(&self) -> bool {
        false
    }
    /// True if cell splits by other refiners at the same search node can enable
    /// additional splits by this refiner. Unary/prefix-only refiners return false.
    fn depends_on_partition(&self) -> bool {
        true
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
    fn filter_candidates(&mut self, _ctx: &BranchContext<'_>, _allowed: &mut [bool]) -> Result<()> {
        Ok(())
    }
    fn check(&mut self, p: &Permutation) -> bool;
}
struct StaticSession<'a, T: Refiner + ?Sized> {
    refiner: &'a T,
}
impl<T: Refiner + ?Sized> RefinerSession for StaticSession<'_, T> {
    fn check(&mut self, p: &Permutation) -> bool {
        self.refiner.is_satisfied(p)
    }
}
#[derive(Clone, Copy, Debug)]
pub struct SearchConfig {
    pub node_limit: u64,
    pub depth_limit: usize,
    pub orbit_pruning: bool,
    pub trace_pruning: bool,
    pub coset_pruning: bool,
    pub dynamic_constraints: bool,
}
impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            node_limit: 1_000_000,
            depth_limit: 256,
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
    pub rejected_leaves: u64,
    pub refinement_calls: u64,
    pub touched_cells: u64,
    pub constraint_pruned: u64,
    pub group_preparations: u64,
    pub coset_returns: u64,
    pub splitter_visits: u64,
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
            for (a, b) in p.split_events_since(mark) {
                self.scratch.enqueue(a);
                self.scratch.enqueue(b);
            }
        } else {
            for cell in p.cells() {
                self.scratch.enqueue(cell);
            }
        }
    }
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
            for &v in p.cell(splitter) {
                for &w in &neighbors[offsets[v as usize]..offsets[v as usize + 1]] {
                    let w = w as usize;
                    self.scratch.vertices.insert(w);
                    self.scratch.counts[w] += 1;
                    self.scratch.cells.insert(p.cell_of(w as u32));
                }
            }
            self.scratch.cells.dense.sort_unstable();
            for i in 0..self.scratch.cells.dense.len() {
                let cell = self.scratch.cells.dense[i];
                self.stats.touched_cells += 1;
                p.split_by_key_into(cell, &self.scratch.counts, &mut self.scratch.parts);
                if !self.record_parts(p, tag, cell) {
                    return false;
                }
                for j in 0..self.scratch.parts.len() {
                    self.scratch.enqueue(self.scratch.parts[j]);
                }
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
                        self.scratch.signatures[w as usize].push((color, 1));
                        self.scratch.vertices.insert(w as usize);
                        self.scratch.cells.insert(p.cell_of(w));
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
                for j in 0..self.scratch.parts.len() {
                    self.scratch.enqueue(self.scratch.parts[j]);
                }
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
}
struct Frame {
    candidates: Vec<u32>,
    orbits: OrbitPartition,
    allowed: Vec<bool>,
}
struct Search<'a> {
    degree: usize,
    refiners: &'a [&'a dyn Refiner],
    config: SearchConfig,
    canonical: bool,
    single: bool,
    partition: Partition,
    scratch: Scratch,
    tracer: Tracer,
    stats: SearchStats,
    prefix: Vec<u32>,
    rbase: Option<RBase>,
    generators: Vec<Permutation>,
    representative: Option<Permutation>,
    best: Option<(Vec<TraceEvent>, Vec<u64>, Vec<u32>)>,
    frames: Vec<Option<Frame>>,
    sessions: Vec<Box<dyn RefinerSession + 'a>>,
    reference_partitions: Vec<Vec<usize>>,
    frontier: Option<usize>,
    refiner_queue: VecDeque<usize>,
    refiner_dirty: Vec<bool>,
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
        Ok(Self {
            degree,
            refiners,
            config,
            canonical,
            single,
            partition: Partition::new(&vec![0; degree])?,
            scratch: Scratch::new(degree),
            tracer: Tracer::new(config.trace_pruning, canonical),
            stats: SearchStats::default(),
            prefix: vec![],
            rbase: None,
            generators: vec![],
            representative: None,
            best: None,
            frames: vec![],
            sessions: refiners.iter().map(|r| (*r).session()).collect(),
            reference_partitions: vec![],
            frontier: None,
            refiner_queue: VecDeque::with_capacity(refiners.len()),
            refiner_dirty: vec![false; refiners.len()],
        })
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
            if !r.refine(&mut self.partition, side, &mut context) {
                return Ok(false);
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
    fn limit(&mut self, depth: usize) -> Result<()> {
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
            let Some(cell) = self.partition.branching_cell() else {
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
        self.rbase = Some(RBase {
            points: self.prefix.clone(),
            order: self.partition.vertices().to_vec(),
            trace: self.tracer.current.clone(),
            partitions: std::mem::take(&mut self.reference_partitions),
        });
        self.tracer.set_symmetry();
        self.tracer.rollback(trace_start);
        if self.config.dynamic_constraints {
            for session in &mut self.sessions {
                self.stats.group_preparations += session.prepare(self.rbase.as_ref().unwrap())?;
            }
        }
        self.prefix.clear();
        self.partition = Partition::new(&vec![0; self.degree])?;
        self.frontier = None;
        Ok(())
    }
    fn visit(&mut self, depth: usize) -> Result<bool> {
        self.limit(depth)?;
        if !self.refine(if self.canonical {
            Side::Left
        } else {
            Side::Right
        })? {
            self.stats.trace_pruned += 1;
            return Ok(false);
        }
        let Some(cell) = self.partition.branching_cell() else {
            return self.leaf();
        };
        if self.frames.len() <= depth {
            self.frames.resize_with(depth + 1, || None);
        }
        let mut frame = self.frames[depth].take().unwrap_or_else(|| Frame {
            candidates: Vec::with_capacity(self.degree),
            orbits: OrbitPartition::new(self.degree),
            allowed: vec![true; self.degree],
        });
        frame.candidates.clear();
        frame
            .candidates
            .extend_from_slice(self.partition.cell(cell));
        frame.candidates.sort_unstable();
        frame.orbits.reset();
        frame.allowed.fill(true);
        if !self.canonical && self.config.dynamic_constraints {
            let rbase = self.rbase.as_ref().unwrap();
            let Some(&next_left) = rbase.points.get(depth) else {
                self.stats.constraint_pruned += 1;
                self.frames[depth] = Some(frame);
                return Ok(false);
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
        let on_rbase = self
            .rbase
            .as_ref()
            .is_none_or(|r| r.points.starts_with(&self.prefix));
        let mut found = false;
        for i in 0..frame.candidates.len() {
            let candidate = frame.candidates[i];
            if !frame.allowed[candidate as usize] {
                self.stats.constraint_pruned += 1;
                continue;
            }
            if self.config.orbit_pruning {
                while frame.orbits.processed < self.generators.len() {
                    let g = &self.generators[frame.orbits.processed];
                    frame.orbits.processed += 1;
                    if self.prefix.iter().all(|&v| g.images()[v as usize] == v) {
                        frame.orbits.union_permutation(g);
                        self.stats.orbit_updates += 1;
                    }
                }
                if !frame.orbits.needs_search(candidate) {
                    self.stats.orbit_pruned += 1;
                    continue;
                }
            }
            let partition_mark = self.partition.checkpoint();
            let old_frontier = self.frontier;
            let trace_mark = self.tracer.checkpoint();
            let allowed = self.tracer.emit(TraceEvent::Individualize {
                cell,
                size: self.partition.cell(cell).len(),
            });
            self.partition.individualize(candidate);
            self.frontier = Some(partition_mark);
            self.prefix.push(candidate);
            let result = if allowed {
                self.visit(depth + 1)
            } else {
                self.stats.trace_pruned += 1;
                Ok(false)
            };
            self.prefix.pop();
            self.partition.rollback(partition_mark);
            self.frontier = old_frontier;
            self.tracer.rollback(trace_mark);
            match result {
                Ok(stop) => {
                    found |= stop;
                }
                Err(error) => {
                    self.frames[depth] = Some(frame);
                    return Err(error);
                }
            }
            frame.orbits.mark_searched(candidate);
            if found && (self.single || (self.config.coset_pruning && !on_rbase)) {
                if !self.single {
                    self.stats.coset_returns += 1;
                }
                break;
            }
        }
        self.frames[depth] = Some(frame);
        Ok(found)
    }
    fn leaf(&mut self) -> Result<bool> {
        if !self.tracer.emit(TraceEvent::Leaf) {
            self.stats.trace_pruned += 1;
            return Ok(false);
        }
        self.stats.leaves += 1;
        if self.rbase.is_none() {
            let rbase = RBase {
                points: self.prefix.clone(),
                order: self.partition.vertices().to_vec(),
                trace: self.tracer.current.clone(),
                partitions: std::mem::take(&mut self.reference_partitions),
            };
            self.tracer.set_symmetry();
            self.rbase = Some(rbase);
        }
        let reference = self.rbase.as_ref().unwrap();
        let order = self.partition.vertices();
        let symmetry_candidate = self.single
            || (self.tracer.symmetry_possible()
                && reference.trace.len() == self.tracer.current.len()
                && reference.points.len() == self.prefix.len());
        let valid = if symmetry_candidate {
            let mut images = vec![0; self.degree];
            for (&from, &to) in reference.order.iter().zip(order) {
                images[from as usize] = to;
            }
            let prefix_aligned = self.single
                || reference
                    .points
                    .iter()
                    .zip(&self.prefix)
                    .all(|(&from, &to)| images[from as usize] == to);
            let p = Permutation::new(images)?;
            let ok = prefix_aligned && self.sessions.iter_mut().all(|r| r.check(&p));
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
                    if !g.is_identity() && !self.generators.contains(&g) {
                        self.generators.push(g);
                    }
                }
            } else {
                self.stats.rejected_leaves += 1;
            }
            ok
        } else {
            false
        };
        if self.canonical {
            let mut code = Vec::new();
            for r in self.refiners {
                r.append_code(order, Side::Left, &mut code);
            }
            let better = self.best.as_ref().is_none_or(|(trace, best, _)| {
                (self.tracer.current.as_slice(), code.as_slice())
                    < (trace.as_slice(), best.as_slice())
            });
            if better {
                self.tracer.set_best();
                self.best = Some((self.tracer.current.clone(), code, order.to_vec()));
            }
        }
        Ok(valid)
    }
    fn finish(self) -> RawSearchResult {
        let (_, canonical_code, canonical_order) = self.best.unwrap_or_default();
        RawSearchResult {
            generators: self.generators,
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
    if refiners
        .iter()
        .any(|r| !r.is_stabilizer() || !r.supports_canonicalization())
    {
        return Err(Error::InvalidConstraint(
            "canonical search requires structural stabilizer refiners".into(),
        ));
    }
    let mut s = Search::new(degree, refiners, config, true, false)?;
    s.visit(0)?;
    Ok(s.finish())
}
pub fn subgroup_search(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
) -> Result<RawSearchResult> {
    if refiners.iter().any(|r| !r.is_stabilizer()) {
        return Err(Error::InvalidConstraint(
            "subgroup search requires identical left/right objects".into(),
        ));
    }
    let mut s = Search::new(degree, refiners, config, false, false)?;
    s.build_rbase()?;
    s.visit(0)?;
    Ok(s.finish())
}
pub fn transporter_search(
    degree: usize,
    refiners: &[&dyn Refiner],
    config: SearchConfig,
) -> Result<RawSearchResult> {
    let mut s = Search::new(degree, refiners, config, false, true)?;
    s.build_rbase()?;
    s.visit(0)?;
    Ok(s.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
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
