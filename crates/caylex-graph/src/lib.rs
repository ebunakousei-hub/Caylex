//! CSR graph refiners for the common partition/trace/orbit search engine.
mod colored;
mod structural;
mod ternary;
pub use colored::{ColoredDigraph, ColoredDigraphTransporter};
pub use structural::{STRUCTURAL_CANONICAL_CODE_VERSION, StructuralGraphResult, StructureStats};
pub use ternary::{
    BijectiveRows, Operation, SNAPSHOT_BUDGET_BYTES, TERNARY_CODE_VERSION, TargetCell,
    TernaryRefiner, TernaryStructure, TripleSource,
};
/// Version of the codes of [`Graph::analyze`] and
/// [`ColoredDigraph::analyze`]: equal codes under one version mean
/// isomorphic inputs, and stored codes must be regenerated when it changes.
///
/// Version 6 (7.0.0) refines with Hopcroft's rule: a cell whose split the
/// partition is already equitable for queues all its parts but the largest
/// (the first of equal sizes). The equitable partitions are the same sets,
/// but the order of their cells, the refinement trace and so the canonical
/// labels and codes differ from version 5.
pub const CANONICAL_CODE_VERSION: u32 = 6;
use caylex_backtrack::{Partition, RefinementContext, Refiner, RefinerSession, Side};
pub use caylex_backtrack::{RBase, SearchConfig, SearchStats};
use caylex_bsgs::{OrderCertificate, PermutationGroup};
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
    /// Whether `p` maps the neighbourhood of every vertex onto the
    /// neighbourhood of its image in `target`: `p(N(v)) = N_target(p(v))`,
    /// which for a bijection `p` says exactly that it is an isomorphism of
    /// the edge sets. Equal degrees and `p(N(v)) ⊆ N_target(p(v))` are
    /// checked with one mark per vertex of `N_target(p(v))`, in `O(n + m)`
    /// instead of a binary search per edge. `marks` has one entry per vertex
    /// and is all `false` on entry and on return.
    fn maps_onto(&self, target: &Csr, p: &[u32], marks: &mut [bool]) -> bool {
        (0..self.offsets.len() - 1).all(|v| {
            let row = self.row(v as u32);
            let image_row = target.row(p[v]);
            if row.len() != image_row.len() {
                return false;
            }
            for &w in image_row {
                marks[w as usize] = true;
            }
            let inside = row.iter().all(|&w| marks[p[w as usize] as usize]);
            for &w in image_row {
                marks[w as usize] = false;
            }
            inside
        })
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
    /// Parse a canonical `graph6` string (with optional `>>graph6<<` prefix).
    pub fn from_graph6(s: &str) -> Result<Self> {
        let trimmed = s.trim();
        let body = trimmed.strip_prefix(">>graph6<<").unwrap_or(trimmed);
        let bytes = body.as_bytes();
        if bytes.is_empty() {
            return Err(Error::InvalidGraph("empty graph6 string".into()));
        }
        if bytes.iter().any(|&b| !(63..=126).contains(&b)) {
            return Err(Error::InvalidGraph("invalid graph6 byte".into()));
        }
        let (n, mut pos) = if bytes[0] < 126 {
            ((bytes[0] - 63) as usize, 1)
        } else if *bytes
            .get(1)
            .ok_or_else(|| Error::InvalidGraph("truncated graph6 header".into()))?
            < 126
        {
            if bytes.len() < 4 {
                return Err(Error::InvalidGraph("truncated 18-bit graph6 header".into()));
            }
            let n = (((bytes[1] - 63) as usize) << 12)
                | (((bytes[2] - 63) as usize) << 6)
                | (bytes[3] - 63) as usize;
            if n < 63 {
                return Err(Error::InvalidGraph(
                    "non-canonical 18-bit graph6 header".into(),
                ));
            }
            (n, 4)
        } else {
            if bytes.len() < 8 {
                return Err(Error::InvalidGraph("truncated 36-bit graph6 header".into()));
            }
            let mut order = 0u64;
            for &b in &bytes[2..8] {
                order = (order << 6) | u64::from(b - 63);
            }
            if order <= 258_047 {
                return Err(Error::InvalidGraph(
                    "non-canonical 36-bit graph6 header".into(),
                ));
            }
            let n = usize::try_from(order)
                .map_err(|_| Error::InvalidGraph("graph6 order overflow".into()))?;
            (n, 8)
        };
        validate_degree(n)?;
        let pairs = n
            .checked_mul(n.saturating_sub(1))
            .ok_or_else(|| Error::InvalidGraph("graph6 pair count overflow".into()))?
            / 2;
        if bytes.len() != pos + pairs.div_ceil(6) {
            return Err(Error::InvalidGraph(
                "graph6 payload length does not match order".into(),
            ));
        }
        if pairs % 6 != 0 {
            let pad_mask = (1u8 << (6 - (pairs % 6))) - 1;
            if (bytes[bytes.len() - 1] - 63) & pad_mask != 0 {
                return Err(Error::InvalidGraph("nonzero graph6 padding bits".into()));
            }
        }
        let mut edges = Vec::new();
        let mut bit = 6u8;
        let mut chunk = 0u8;
        for j in 1..n as u32 {
            for i in 0..j {
                if bit == 6 {
                    chunk = bytes[pos] - 63;
                    pos += 1;
                    bit = 0;
                }
                if (chunk >> (5 - bit)) & 1 == 1 {
                    edges.push((i, j));
                }
                bit += 1;
            }
        }
        Self::new(vec![0; n], &edges)
    }
    /// Encode an uncoloured graph into canonical `graph6` format.
    pub fn to_graph6(&self) -> Result<String> {
        if !self.colors.windows(2).all(|w| w[0] == w[1]) {
            return Err(Error::InvalidGraph(
                "graph6 supports uncoloured graphs only".into(),
            ));
        }
        let n = self.degree();
        let mut out = String::new();
        if n <= 62 {
            out.push(char::from(n as u8 + 63));
        } else if n <= 258_047 {
            out.push('~');
            out.push(char::from(((n >> 12) & 63) as u8 + 63));
            out.push(char::from(((n >> 6) & 63) as u8 + 63));
            out.push(char::from((n & 63) as u8 + 63));
        } else {
            let order = n as u64;
            if order > 68_719_476_735 {
                return Err(Error::InvalidGraph(
                    "graph order exceeds graph6 limit".into(),
                ));
            }
            out.push('~');
            out.push('~');
            for shift in (0..6).rev() {
                out.push(char::from(((order >> (shift * 6)) & 63) as u8 + 63));
            }
        }
        let mut bits = 0u8;
        let mut count = 0u8;
        for j in 1..n as u32 {
            for i in 0..j {
                bits = (bits << 1) | u8::from(self.adjacency.adjacent(i, j));
                count += 1;
                if count == 6 {
                    out.push(char::from(bits + 63));
                    bits = 0;
                    count = 0;
                }
            }
        }
        if count != 0 {
            bits <<= 6 - count;
            out.push(char::from(bits + 63));
        }
        Ok(out)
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
        Ok(self.maps_to(self, p.images(), &mut vec![false; self.degree()]))
    }
    /// Whether the bijection `p` is a colour-preserving isomorphism from
    /// `self` to `target` (graphs of the same degree); see [`Csr::maps_onto`].
    fn maps_to(&self, target: &Graph, p: &[u32], marks: &mut [bool]) -> bool {
        self.colors
            .iter()
            .zip(p)
            .all(|(&c, &image)| c == target.colors[image as usize])
            && self.adjacency.maps_onto(&target.adjacency, p, marks)
    }
    fn certificate(&self, order: &[u32], out: &mut Vec<u64>) {
        out.push(order.len() as u64);
        out.extend(order.iter().map(|&v| u64::from(self.colors[v as usize])));
        let n = order.len();
        let mut positions = vec![0; n];
        for (i, &v) in order.iter().enumerate() {
            positions[v as usize] = i;
        }
        let pairs = n * n.saturating_sub(1) / 2;
        let offset = out.len();
        out.resize(offset + pairs.div_ceil(64), 0);
        let mut row_start = 0;
        for (i, &v) in order.iter().enumerate() {
            for &w in self.adjacency.row(v) {
                let j = positions[w as usize];
                if j > i {
                    // Preserve the row-major upper triangle and MSB-first
                    // packing, including zero padding of the final word.
                    let bit = row_start + j - i - 1;
                    out[offset + bit / 64] |= 1u64 << (63 - bit % 64);
                }
            }
            row_start += n - i - 1;
        }
    }
    pub fn analyze(&self, config: SearchConfig) -> Result<GraphResult> {
        let n = self.degree();
        // For a monochromatic empty/complete graph every permutation is an
        // automorphism. Adjacent transpositions also generate each suffix
        // stabilizer on the first search path, before any leaf is discovered.
        // Bound the extra dense seeds; general graphs keep the usual path.
        if config.orbit_pruning
            && (4..=64).contains(&n)
            && (self.adjacency.neighbors.is_empty()
                || self.adjacency.neighbors.len() == n * (n - 1))
            && self.colors.iter().all(|&c| c == self.colors[0])
        {
            let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
            let mut seeds = Vec::with_capacity(n - 1);
            // Deepest suffix generators first: the lazy orbit update can
            // settle a candidate before sifting generators moving the prefix.
            for point in (0..n as u32 - 1).rev() {
                caylex_core::resources::checkpoint()?;
                seeds.push(Permutation::from_cycles(n, &[&[point, point + 1]])?);
            }
            let mut result = analyze_seeded(n, self, config, &seeds)?;
            result.stats.peak_memory_bytes += seeds.capacity()
                * (std::mem::size_of::<Permutation>() + n * std::mem::size_of::<u32>());
            caylex_core::resources::checkpoint()?;
            result.stats.elapsed_ns = scope.elapsed_ns();
            return Ok(result);
        }

        analyze(self.degree(), self, config)
    }
    /// Seed the common search with a known subgroup of the graph automorphisms.
    /// Every seed is checked; completeness of the supplied subgroup is not assumed.
    pub fn analyze_with_automorphisms(
        &self,
        group: &PermutationGroup,
        config: SearchConfig,
    ) -> Result<GraphResult> {
        if group.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: group.degree(),
            });
        }
        let seeds: Vec<_> = group.generators().cloned().collect();
        analyze_seeded(self.degree(), self, config, &seeds)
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
        let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
        // Deciding isomorphism needs no canonical form. One transporter
        // search either finds an isomorphism (checked exactly at its leaf) or
        // exhausts its tree, which proves there is none. It does not know the
        // automorphisms of either graph, so symmetric non-isomorphic pairs
        // can make it large: it gets a linear node budget, and only an
        // exhausted or successful search is ever used as an answer.
        let n = self.degree();
        let budget = config.node_limit.min(2 * n as u64 + 64);
        let transporter = GraphTransporter {
            left: self,
            right: other,
        };
        let refiners: [&dyn Refiner; 1] = [&transporter];
        match caylex_backtrack::transporter_search(
            n,
            &refiners,
            SearchConfig {
                node_limit: budget,
                ..config
            },
        ) {
            Ok(raw) => return Ok(raw.representative),
            Err(Error::SearchLimit { .. }) if budget < config.node_limit => {}
            Err(error) => return Err(error),
        }
        // Canonical forms use each graph's own symmetry. Both codes come from
        // the same structural rule, and they never leave this function.
        let left = self.analyze_structural(config)?;
        let right = other.analyze_structural(config)?;
        if left.canonical_code != right.canonical_code {
            return Ok(None);
        }
        Ok(Some(
            left.canonical_label
                .compose(&right.canonical_label.inverse())?,
        ))
    }
    pub fn storage_bytes_lower_bound(&self) -> usize {
        self.colors.len() * std::mem::size_of::<u32>()
            + self.adjacency.offsets.len() * std::mem::size_of::<usize>()
            + self.adjacency.neighbors.len() * std::mem::size_of::<u32>()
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
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn memory_bytes(&self) -> usize {
        self.storage_bytes_lower_bound()
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        (!ctx.is_root() || ctx.split_by_labels(p, &self.colors, 0))
            && ctx.refine_csr(p, &self.adjacency.offsets, &self.adjacency.neighbors, 1)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.is_automorphism(p).unwrap_or(false)
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(IsomorphismCheck::new(self, self))
    }
    fn append_code(&self, order: &[u32], _side: Side, out: &mut Vec<u64>) {
        self.certificate(order, out);
    }
}

/// The leaf check of a search over graphs, `left -> right`, with the marks of
/// [`Csr::maps_onto`] kept across leaves.
struct IsomorphismCheck<'a> {
    left: &'a Graph,
    right: &'a Graph,
    marks: Vec<bool>,
}
impl<'a> IsomorphismCheck<'a> {
    fn new(left: &'a Graph, right: &'a Graph) -> Self {
        Self {
            left,
            right,
            marks: vec![false; right.degree()],
        }
    }
}
impl RefinerSession for IsomorphismCheck<'_> {
    fn check(&mut self, p: &Permutation) -> bool {
        p.degree() == self.left.degree()
            && self.left.maps_to(self.right, p.images(), &mut self.marks)
    }
    fn memory_bytes(&self) -> usize {
        self.marks.capacity() * std::mem::size_of::<bool>()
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
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn memory_bytes(&self) -> usize {
        self.left.storage_bytes_lower_bound() + self.right.storage_bytes_lower_bound()
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        if side == Side::Left {
            self.left.refine(p, side, ctx)
        } else {
            self.right.refine(p, side, ctx)
        }
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        IsomorphismCheck::new(self.left, self.right).check(p)
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(IsomorphismCheck::new(self.left, self.right))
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
    analyze_seeded(degree, refiner, config, &[])
}
fn analyze_seeded(
    degree: usize,
    refiner: &dyn Refiner,
    config: SearchConfig,
    seeds: &[Permutation],
) -> Result<GraphResult> {
    let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let raw =
        caylex_backtrack::canonical_search_with_generators(degree, &[refiner], config, seeds)?;
    // One BSGS construction, after the search. The first branch supplies its
    // base, and the search's exact order certifies the chain without
    // examining the remaining Schreier relations.
    let source = if refiner.certified_equivariant() {
        OrderCertificate::Trusted
    } else {
        OrderCertificate::Untrusted
    };
    let automorphisms = PermutationGroup::with_base_and_exact_order_from(
        degree,
        raw.generators,
        &raw.rbase.points,
        raw.order.as_ref(),
        source,
    )?;
    let mut images = vec![0; degree];
    for (i, &v) in raw.canonical_order.iter().enumerate() {
        images[v as usize] = i as u32;
    }
    let mut stats = raw.stats;
    stats.group_rebuilds = 1;
    stats.peak_memory_bytes = stats
        .peak_memory_bytes
        .max(refiner.memory_bytes() + automorphisms.storage_bytes_lower_bound());
    caylex_core::resources::checkpoint()?;
    stats.elapsed_ns = scope.elapsed_ns();
    Ok(GraphResult {
        automorphisms,
        canonical_label: Permutation::new(images)?,
        canonical_code: raw.canonical_code,
        stats,
        rbase: raw.rbase,
    })
}

/// Independent structural canonicalizations, in input order. Each worker owns
/// its search sessions and scratch. Config limits apply to each instance;
/// active outer resource scopes propagate with their original absolute deadlines.
pub fn analyze_parallel(
    refiners: &[&dyn Refiner],
    workers: usize,
    config: SearchConfig,
) -> Result<Vec<GraphResult>> {
    caylex_core::resources::checkpoint()?;
    if workers == 0 {
        return Err(Error::InvalidConstraint(
            "worker count must be positive".into(),
        ));
    }
    if refiners.is_empty() {
        return Ok(vec![]);
    }
    let chunk = refiners.len().div_ceil(workers.min(refiners.len()));
    let inherited = caylex_core::ResourceContext::capture();
    let result = std::thread::scope(|scope| {
        let handles: Vec<_> = refiners
            .chunks(chunk)
            .map(|part| {
                let inherited = &inherited;
                scope.spawn(move || {
                    let _guard = inherited.enter()?;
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
    });
    caylex_core::resources::checkpoint()?;
    result
}

#[cfg(test)]
mod certificate_tests {
    use super::*;

    #[test]
    fn csr_certificate_matches_pairwise_oracle_and_preserves_output_prefix() {
        // n=128 gives exactly 127 words; neighboring sizes exercise padding.
        for n in [0usize, 1, 2, 11, 12, 63, 64, 65, 127, 128, 129] {
            for density in [0, 1, 4, 7] {
                let edges: Vec<_> = (0..n as u32)
                    .flat_map(|v| {
                        (v + 1..n as u32)
                            .filter(move |&w| (v * 17 + w * 13) % 7 < density)
                            .map(move |w| (v, w))
                    })
                    .collect();
                let graph = Graph::new((0..n as u32).map(|v| v % 3).collect(), &edges).unwrap();
                let mut order: Vec<_> = (0..n as u32).rev().collect();
                for _ in 0..3 {
                    let mut expected = vec![0x1234, n as u64];
                    expected.extend(order.iter().map(|&v| u64::from(graph.colors[v as usize])));
                    let bits: Vec<_> = order
                        .iter()
                        .enumerate()
                        .flat_map(|(i, &v)| order[i + 1..].iter().map(move |&w| (v, w)))
                        .map(|(v, w)| graph.adjacency.adjacent(v, w))
                        .collect();
                    for chunk in bits.chunks(64) {
                        let word = chunk
                            .iter()
                            .enumerate()
                            .fold(0u64, |word, (i, &bit)| word | (u64::from(bit) << (63 - i)));
                        expected.push(word);
                    }
                    let mut actual = vec![0x1234];
                    graph.certificate(&order, &mut actual);
                    assert_eq!(actual, expected, "n={n}, density={density}");
                    if n > 0 {
                        order.rotate_left(1);
                    }
                }
            }
        }
    }
}
