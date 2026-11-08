//! Exact individualization/refinement for simple undirected colored graphs.
//! This is a bounded reference engine, not an implementation of all Vole refiners.
use caylex_backtrack::Partition;
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, Result, validate_degree};
use caylex_permutation::Permutation;
use std::collections::VecDeque;

/// Compressed sparse row adjacency; each row is sorted for binary search.
#[derive(Clone, Debug)]
pub struct Graph {
    colors: Vec<u32>,
    offsets: Vec<usize>,
    neighbors: Vec<u32>,
}

impl Graph {
    pub fn new(colors: Vec<u32>, edges: &[(u32, u32)]) -> Result<Self> {
        let n = colors.len();
        validate_degree(n)?;
        let mut sorted = Vec::with_capacity(edges.len());
        for &(a, b) in edges {
            if a as usize >= n || b as usize >= n {
                return Err(Error::InvalidGraph(format!(
                    "edge ({a},{b}) outside 0..{n}"
                )));
            }
            if a == b {
                return Err(Error::InvalidGraph("self loops are not supported".into()));
            }
            sorted.push((a.min(b), a.max(b)));
        }
        sorted.sort_unstable();
        if sorted.windows(2).any(|w| w[0] == w[1]) {
            return Err(Error::InvalidGraph("duplicate undirected edge".into()));
        }
        let mut offsets = vec![0; n + 1];
        for &(a, b) in &sorted {
            offsets[a as usize + 1] += 1;
            offsets[b as usize + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut cursor = offsets[..n].to_vec();
        let mut neighbors = vec![0; sorted.len() * 2];
        for (a, b) in sorted {
            neighbors[cursor[a as usize]] = b;
            cursor[a as usize] += 1;
            neighbors[cursor[b as usize]] = a;
            cursor[b as usize] += 1;
        }
        for i in 0..n {
            neighbors[offsets[i]..offsets[i + 1]].sort_unstable();
        }
        Ok(Self {
            colors,
            offsets,
            neighbors,
        })
    }

    pub fn degree(&self) -> usize {
        self.colors.len()
    }
    pub fn colors(&self) -> &[u32] {
        &self.colors
    }
    pub fn neighbors(&self, vertex: u32) -> Result<&[u32]> {
        if vertex as usize >= self.degree() {
            return Err(Error::PointOutOfRange {
                point: vertex,
                degree: self.degree(),
            });
        }
        Ok(self.row(vertex))
    }
    fn row(&self, vertex: u32) -> &[u32] {
        &self.neighbors[self.offsets[vertex as usize]..self.offsets[vertex as usize + 1]]
    }
    fn adjacent(&self, a: u32, b: u32) -> bool {
        self.row(a).binary_search(&b).is_ok()
    }

    pub fn is_automorphism(&self, p: &Permutation) -> Result<bool> {
        if p.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: p.degree(),
            });
        }
        for v in 0..self.degree() as u32 {
            let image = p.images()[v as usize];
            if self.colors[v as usize] != self.colors[image as usize] {
                return Ok(false);
            }
            for &w in self.row(v) {
                if !self.adjacent(image, p.images()[w as usize]) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn certificate(&self, order: &[u32]) -> Vec<u64> {
        let mut code = Vec::with_capacity(order.len() + 1);
        code.push(order.len() as u64);
        code.extend(order.iter().map(|&v| u64::from(self.colors[v as usize])));
        let mut word = 0u64;
        let mut bits = 0;
        for (i, &v) in order.iter().enumerate() {
            for &w in &order[i + 1..] {
                word = (word << 1) | u64::from(self.adjacent(v, w));
                bits += 1;
                if bits == 64 {
                    code.push(word);
                    word = 0;
                    bits = 0;
                }
            }
        }
        if bits != 0 {
            code.push(word << (64 - bits));
        }
        code
    }

    pub fn analyze(&self, config: SearchConfig) -> Result<GraphResult> {
        let mut search = Search {
            graph: self,
            config,
            partition: Partition::new(&self.colors)?,
            group: PermutationGroup::new(self.degree(), vec![])?,
            stats: SearchStats::default(),
            prefix: vec![],
            reference: None,
            best: None,
        };
        search.visit(0)?;
        let (canonical_code, order) = search.best.expect("completed search has a leaf");
        let mut images = vec![0; self.degree()];
        for (i, &v) in order.iter().enumerate() {
            images[v as usize] = i as u32;
        }
        Ok(GraphResult {
            automorphisms: search.group,
            canonical_label: Permutation::new(images)?,
            canonical_code,
            stats: search.stats,
        })
    }

    /// Return an explicit isomorphism from self to other when canonical codes agree.
    pub fn isomorphism_to(
        &self,
        other: &Self,
        config: SearchConfig,
    ) -> Result<Option<Permutation>> {
        if self.degree() != other.degree() || self.neighbors.len() != other.neighbors.len() {
            return Ok(None);
        }
        let left = self.analyze(config)?;
        let right = other.analyze(config)?;
        if left.canonical_code != right.canonical_code {
            return Ok(None);
        }
        Ok(Some(
            left.canonical_label
                .compose(&right.canonical_label.inverse())?,
        ))
    }
}

#[derive(Clone, Copy, Debug)]
pub struct SearchConfig {
    pub node_limit: u64,
    pub depth_limit: usize,
    pub orbit_pruning: bool,
}
impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            node_limit: 1_000_000,
            depth_limit: 256,
            orbit_pruning: true,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    pub nodes: u64,
    pub leaves: u64,
    pub refinement_splits: u64,
    pub orbit_pruned: u64,
    pub group_rebuilds: u64,
}

#[derive(Clone, Debug)]
pub struct GraphResult {
    pub automorphisms: PermutationGroup,
    /// Maps each original vertex to its canonical position.
    pub canonical_label: Permutation,
    pub canonical_code: Vec<u64>,
    pub stats: SearchStats,
}

struct Search<'a> {
    graph: &'a Graph,
    config: SearchConfig,
    partition: Partition,
    group: PermutationGroup,
    stats: SearchStats,
    prefix: Vec<u32>,
    reference: Option<(Vec<u64>, Vec<u32>)>,
    best: Option<(Vec<u64>, Vec<u32>)>,
}

impl Search<'_> {
    fn refine(&mut self) {
        let mut queue: VecDeque<_> = self.partition.cells().into();
        let mut counts = vec![0u32; self.graph.degree()];
        while let Some(splitter) = queue.pop_front() {
            counts.fill(0);
            for &v in self.partition.cell(splitter) {
                for &w in self.graph.row(v) {
                    counts[w as usize] += 1;
                }
            }
            for cell in self.partition.cells() {
                let parts = self.partition.split_by_key(cell, &counts);
                if !parts.is_empty() {
                    self.stats.refinement_splits += (parts.len() - 1) as u64;
                    queue.extend(parts);
                }
            }
        }
    }

    fn visit(&mut self, depth: usize) -> Result<()> {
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
        self.refine();
        let Some(cell) = self.partition.branching_cell() else {
            return self.leaf();
        };
        let candidates = self.partition.cell(cell).to_vec();
        let mut tried = vec![false; self.graph.degree()];
        for candidate in candidates {
            if self.config.orbit_pruning {
                // Only automorphisms fixing the entire individualized prefix
                // may identify branches. Recompute after each new generator.
                let stabilizer = self.group.pointwise_stabilizer(&self.prefix)?;
                if stabilizer
                    .orbit(candidate)?
                    .iter()
                    .any(|&v| tried[v as usize])
                {
                    self.stats.orbit_pruned += 1;
                    continue;
                }
            }
            let mark = self.partition.checkpoint();
            self.partition.individualize(candidate);
            self.prefix.push(candidate);
            let outcome = self.visit(depth + 1);
            self.prefix.pop();
            self.partition.rollback(mark);
            outcome?;
            tried[candidate as usize] = true;
        }
        Ok(())
    }

    fn leaf(&mut self) -> Result<()> {
        self.stats.leaves += 1;
        let order = self.partition.vertices().to_vec();
        let code = self.graph.certificate(&order);
        if let Some((reference_code, reference_order)) = &self.reference {
            if code == *reference_code {
                let mut images = vec![0; self.graph.degree()];
                for (&from, &to) in reference_order.iter().zip(&order) {
                    images[from as usize] = to;
                }
                let p = Permutation::new(images)?;
                if !self.graph.is_automorphism(&p)? {
                    return Err(Error::Verification(
                        "invalid graph automorphism at leaf".into(),
                    ));
                }
                if !self.group.contains(&p)? {
                    let mut generators: Vec<_> = self.group.generators().cloned().collect();
                    generators.push(p);
                    self.group = PermutationGroup::new(self.graph.degree(), generators)?;
                    self.stats.group_rebuilds += 1;
                }
            }
        } else {
            self.reference = Some((code.clone(), order.clone()));
        }
        if self.best.as_ref().is_none_or(|(best, _)| code < *best) {
            self.best = Some((code, order));
        }
        Ok(())
    }
}
