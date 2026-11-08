//! CSR graph refiners for the common partition/trace/orbit search engine.
mod colored;
pub use colored::ColoredDigraph;
pub const CANONICAL_CODE_VERSION: u32 = 3;
use caylex_backtrack::{Partition, RefinementContext, Refiner, Side, canonical_search};
pub use caylex_backtrack::{RBase, SearchConfig, SearchStats};
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, Result, validate_degree};
use caylex_permutation::Permutation;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Csr {
    offsets: Vec<usize>,
    neighbors: Vec<u32>,
}
impl Csr {
    fn new(n: usize, edges: &[(u32, u32)]) -> Self {
        let mut offsets = vec![0; n + 1];
        for &(a, _) in edges {
            offsets[a as usize + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut cursor = offsets[..n].to_vec();
        let mut neighbors = vec![0; edges.len()];
        for &(a, b) in edges {
            neighbors[cursor[a as usize]] = b;
            cursor[a as usize] += 1;
        }
        for i in 0..n {
            neighbors[offsets[i]..offsets[i + 1]].sort_unstable();
        }
        Self { offsets, neighbors }
    }
    fn row(&self, v: u32) -> &[u32] {
        &self.neighbors[self.offsets[v as usize]..self.offsets[v as usize + 1]]
    }
    fn adjacent(&self, a: u32, b: u32) -> bool {
        self.row(a).binary_search(&b).is_ok()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    colors: Vec<u32>,
    adjacency: Csr,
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
        let mut directed = Vec::with_capacity(2 * sorted.len());
        for (a, b) in sorted {
            directed.push((a, b));
            directed.push((b, a));
        }
        Ok(Self {
            colors,
            adjacency: Csr::new(n, &directed),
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
        Ok(self.adjacency.row(vertex))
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
            for &w in self.adjacency.row(v) {
                if !self.adjacency.adjacent(image, p.images()[w as usize]) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
    fn certificate(&self, order: &[u32], out: &mut Vec<u64>) {
        out.push(order.len() as u64);
        out.extend(order.iter().map(|&v| u64::from(self.colors[v as usize])));
        let mut word = 0;
        let mut bits = 0;
        for (i, &v) in order.iter().enumerate() {
            for &w in &order[i + 1..] {
                word = (word << 1) | u64::from(self.adjacency.adjacent(v, w));
                bits += 1;
                if bits == 64 {
                    out.push(word);
                    word = 0;
                    bits = 0;
                }
            }
        }
        if bits != 0 {
            out.push(word << (64 - bits));
        }
    }
    pub fn analyze(&self, config: SearchConfig) -> Result<GraphResult> {
        analyze(self.degree(), self, config)
    }
    pub fn isomorphism_to(
        &self,
        other: &Self,
        config: SearchConfig,
    ) -> Result<Option<Permutation>> {
        if self.degree() != other.degree()
            || self.adjacency.neighbors.len() != other.adjacency.neighbors.len()
        {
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
impl Refiner for Graph {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn supports_canonicalization(&self) -> bool {
        true
    }
    fn degree(&self) -> usize {
        self.degree()
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        ctx.split_by_labels(p, &self.colors, 0)
            && ctx.refine_csr(p, &self.adjacency.offsets, &self.adjacency.neighbors, 1)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.is_automorphism(p).unwrap_or(false)
    }
    fn append_code(&self, order: &[u32], _side: Side, out: &mut Vec<u64>) {
        self.certificate(order, out);
    }
}

/// A graph transporter constraint, composable with ambient group membership.
pub struct GraphTransporter<'a> {
    left: &'a Graph,
    right: &'a Graph,
}
impl<'a> GraphTransporter<'a> {
    pub fn new(left: &'a Graph, right: &'a Graph) -> Result<Self> {
        if left.degree() != right.degree() {
            return Err(Error::DegreeMismatch {
                expected: left.degree(),
                actual: right.degree(),
            });
        }
        Ok(Self { left, right })
    }
}
impl Refiner for GraphTransporter<'_> {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn degree(&self) -> usize {
        self.left.degree()
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        if side == Side::Left {
            self.left.refine(p, side, ctx)
        } else {
            self.right.refine(p, side, ctx)
        }
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        if p.degree() != self.degree()
            || self.left.adjacency.neighbors.len() != self.right.adjacency.neighbors.len()
        {
            return false;
        }
        for v in 0..self.degree() as u32 {
            let image = p.images()[v as usize];
            if self.left.colors[v as usize] != self.right.colors[image as usize] {
                return false;
            }
            for &w in self.left.adjacency.row(v) {
                if !self.right.adjacency.adjacent(image, p.images()[w as usize]) {
                    return false;
                }
            }
        }
        true
    }
}

#[derive(Clone, Debug)]
pub struct GraphResult {
    pub automorphisms: PermutationGroup,
    pub canonical_label: Permutation,
    pub canonical_code: Vec<u64>,
    pub stats: SearchStats,
    pub rbase: RBase,
}
fn analyze(degree: usize, refiner: &dyn Refiner, config: SearchConfig) -> Result<GraphResult> {
    let raw = canonical_search(degree, &[refiner], config)?;
    // One BSGS construction, after the search. The first branch supplies its base.
    let automorphisms = PermutationGroup::with_base(degree, raw.generators, &raw.rbase.points)?;
    let mut images = vec![0; degree];
    for (i, &v) in raw.canonical_order.iter().enumerate() {
        images[v as usize] = i as u32;
    }
    let mut stats = raw.stats;
    stats.group_rebuilds = 1;
    Ok(GraphResult {
        automorphisms,
        canonical_label: Permutation::new(images)?,
        canonical_code: raw.canonical_code,
        stats,
        rbase: raw.rbase,
    })
}

/// Independent structural canonicalizations, in input order. Each worker owns
/// its search sessions and scratch. Limits apply separately to each instance.
pub fn analyze_parallel(
    refiners: &[&dyn Refiner],
    workers: usize,
    config: SearchConfig,
) -> Result<Vec<GraphResult>> {
    if workers == 0 {
        return Err(Error::InvalidConstraint(
            "worker count must be positive".into(),
        ));
    }
    if refiners.is_empty() {
        return Ok(vec![]);
    }
    let chunk = refiners.len().div_ceil(workers.min(refiners.len()));
    std::thread::scope(|scope| {
        let handles: Vec<_> = refiners
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    part.iter()
                        .map(|r| analyze(r.degree(), *r, config))
                        .collect::<Result<Vec<_>>>()
                })
            })
            .collect();
        let mut results = Vec::with_capacity(refiners.len());
        for handle in handles {
            let part = handle.join().map_err(|_| {
                Error::InvalidConstraint("parallel analysis worker panicked".into())
            })??;
            results.extend(part);
        }
        Ok(results)
    })
}
