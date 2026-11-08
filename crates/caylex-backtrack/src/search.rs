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
pub trait Refiner {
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
}
#[derive(Clone, Copy, Debug)]
pub struct SearchConfig {
    pub node_limit: u64,
    pub depth_limit: usize,
    pub orbit_pruning: bool,
    pub trace_pruning: bool,
}
impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            node_limit: 1_000_000,
            depth_limit: 256,
            orbit_pruning: true,
            trace_pruning: true,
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
}
struct Scratch {
    counts: Vec<u32>,
    vertices: SparseSet,
    cells: SparseSet,
    parts: Vec<usize>,
    queue: VecDeque<usize>,
}
impl Scratch {
    fn new(n: usize) -> Self {
        Self {
            counts: vec![0; n],
            vertices: SparseSet::new(n),
            cells: SparseSet::new(n),
            parts: Vec::with_capacity(n),
            queue: VecDeque::with_capacity(n),
        }
    }
    fn clear_counts(&mut self) {
        for &v in &self.vertices.dense {
            self.counts[v] = 0;
        }
        self.vertices.clear();
        self.cells.clear();
    }
}
pub struct RefinementContext<'a> {
    scratch: &'a mut Scratch,
    tracer: &'a mut Tracer,
    stats: &'a mut SearchStats,
}
impl RefinementContext<'_> {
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
        self.scratch.queue.clear();
        self.scratch.queue.extend(p.cells());
        while let Some(splitter) = self.scratch.queue.pop_front() {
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
                self.scratch
                    .queue
                    .extend(self.scratch.parts.iter().copied());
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
        })
    }
    fn refine(&mut self, side: Side) -> bool {
        loop {
            let count = self.partition.cell_count();
            for (i, r) in self.refiners.iter().enumerate() {
                if !self.tracer.emit(TraceEvent::Refiner(i)) {
                    return false;
                }
                self.stats.refinement_calls += 1;
                let mut context = RefinementContext {
                    scratch: &mut self.scratch,
                    tracer: &mut self.tracer,
                    stats: &mut self.stats,
                };
                if !r.refine(&mut self.partition, side, &mut context) {
                    return false;
                }
            }
            if !self.tracer.emit(TraceEvent::EndRefine) {
                return false;
            }
            if self.partition.cell_count() == count {
                return true;
            }
        }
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
        loop {
            self.limit(self.prefix.len())?;
            if !self.refine(Side::Left) {
                return Err(Error::Verification("left RBase refinement failed".into()));
            }
            let Some(cell) = self.partition.branching_cell() else {
                break;
            };
            let vertex = *self.partition.cell(cell).iter().min().unwrap();
            self.tracer.emit(TraceEvent::Individualize {
                cell,
                size: self.partition.cell(cell).len(),
            });
            self.partition.individualize(vertex);
            self.prefix.push(vertex);
        }
        self.tracer.emit(TraceEvent::Leaf);
        self.rbase = Some(RBase {
            points: self.prefix.clone(),
            order: self.partition.vertices().to_vec(),
            trace: self.tracer.current.clone(),
        });
        self.tracer.symmetry = Some(self.tracer.current.clone());
        self.tracer.rollback(0);
        self.prefix.clear();
        self.partition = Partition::new(&vec![0; self.degree])?;
        Ok(())
    }
    fn visit(&mut self, depth: usize) -> Result<bool> {
        self.limit(depth)?;
        if !self.refine(if self.canonical {
            Side::Left
        } else {
            Side::Right
        }) {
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
        });
        frame.candidates.clear();
        frame
            .candidates
            .extend_from_slice(self.partition.cell(cell));
        frame.candidates.sort_unstable();
        frame.orbits.reset();
        let mut found = false;
        for i in 0..frame.candidates.len() {
            let candidate = frame.candidates[i];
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
            let trace_mark = self.tracer.current.len();
            let allowed = self.tracer.emit(TraceEvent::Individualize {
                cell,
                size: self.partition.cell(cell).len(),
            });
            self.partition.individualize(candidate);
            self.prefix.push(candidate);
            let result = if allowed {
                self.visit(depth + 1)
            } else {
                self.stats.trace_pruned += 1;
                Ok(false)
            };
            self.prefix.pop();
            self.partition.rollback(partition_mark);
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
            if found && self.single {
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
            };
            self.tracer.symmetry = Some(rbase.trace.clone());
            self.rbase = Some(rbase);
        }
        let reference = self.rbase.as_ref().unwrap();
        let order = self.partition.vertices();
        let mut images = vec![0; self.degree];
        for (&from, &to) in reference.order.iter().zip(order) {
            images[from as usize] = to;
        }
        let p = Permutation::new(images)?;
        let valid = self.refiners.iter().all(|r| r.is_satisfied(&p));
        if valid {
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
                self.tracer.best = Some(self.tracer.current.clone());
                self.best = Some((self.tracer.current.clone(), code, order.to_vec()));
            }
        }
        Ok(valid && self.single)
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
