use crate::{GraphResult, analyze};
use caylex_backtrack::{ColoredCsrView, Partition, RefinementContext, Refiner, SearchConfig, Side};
use caylex_core::{Error, Result, validate_degree};
use caylex_permutation::Permutation;
use std::mem::size_of;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ColoredCsr {
    offsets: Vec<usize>,
    neighbors: Vec<u32>,
    colors: Vec<u32>,
}
impl ColoredCsr {
    fn new(n: usize, edges: &[(u32, u32, u32)], reverse: bool) -> Self {
        let mut sorted: Vec<_> = edges
            .iter()
            .map(|&(a, b, c)| if reverse { (b, c, a) } else { (a, c, b) })
            .collect();
        sorted.sort_unstable();
        let mut offsets = vec![0; n + 1];
        for &(a, _, _) in &sorted {
            offsets[a as usize + 1] += 1;
        }
        for i in 0..n {
            offsets[i + 1] += offsets[i];
        }
        let mut neighbors = Vec::with_capacity(sorted.len());
        let mut colors = Vec::with_capacity(sorted.len());
        for (_, color, neighbor) in sorted {
            neighbors.push(neighbor);
            colors.push(color);
        }
        Self {
            offsets,
            neighbors,
            colors,
        }
    }
    fn view(&self) -> ColoredCsrView<'_> {
        ColoredCsrView {
            offsets: &self.offsets,
            neighbors: &self.neighbors,
            colors: &self.colors,
        }
    }
    fn contains(&self, a: u32, b: u32, color: u32) -> bool {
        let start = self.offsets[a as usize];
        let len = self.offsets[a as usize + 1] - start;
        let mut low = start;
        let mut high = start + len;
        while low < high {
            let mid = low + (high - low) / 2;
            match (self.colors[mid], self.neighbors[mid]).cmp(&(color, b)) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => return true,
            }
        }
        false
    }
    fn bytes(&self) -> usize {
        self.offsets.len() * size_of::<usize>()
            + (self.neighbors.len() + self.colors.len()) * size_of::<u32>()
    }
}

/// Both directions use one CSR each, independent of the number of edge colors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColoredDigraph {
    colors: Vec<u32>,
    loop_labels: Vec<u32>,
    outgoing: ColoredCsr,
    incoming: ColoredCsr,
}
impl ColoredDigraph {
    pub fn new(colors: Vec<u32>, edges: &[(u32, u32, u32)]) -> Result<Self> {
        let n = colors.len();
        validate_degree(n)?;
        if edges
            .iter()
            .any(|&(a, b, _)| a as usize >= n || b as usize >= n)
        {
            return Err(Error::InvalidGraph("arc endpoint outside domain".into()));
        }
        let mut sorted = edges.to_vec();
        sorted.sort_unstable();
        if sorted.windows(2).any(|w| w[0] == w[1]) {
            return Err(Error::InvalidGraph("duplicate colored arc".into()));
        }
        let loop_labels = if sorted.iter().any(|&(a, b, _)| a == b) {
            let mut signatures = vec![vec![]; n];
            for &(a, b, color) in &sorted {
                if a == b {
                    signatures[a as usize].push(color);
                }
            }
            let mut unique = signatures.clone();
            unique.sort_unstable();
            unique.dedup();
            signatures
                .iter()
                .map(|s| unique.binary_search(s).expect("present") as u32)
                .collect()
        } else {
            vec![]
        };
        Ok(Self {
            colors,
            loop_labels,
            outgoing: ColoredCsr::new(n, &sorted, false),
            incoming: ColoredCsr::new(n, &sorted, true),
        })
    }
    pub fn degree(&self) -> usize {
        self.colors.len()
    }
    /// Vertex colours.
    pub fn colors(&self) -> &[u32] {
        &self.colors
    }
    /// Arcs leaving `v` as parallel slices `(targets, colours)`, sorted by
    /// `(colour, target)`; loops included.
    pub(crate) fn out_row(&self, v: usize) -> (&[u32], &[u32]) {
        let range = self.outgoing.offsets[v]..self.outgoing.offsets[v + 1];
        (
            &self.outgoing.neighbors[range.clone()],
            &self.outgoing.colors[range],
        )
    }
    /// Arcs entering `v` as `(sources, colours)`, sorted by `(colour, source)`.
    pub(crate) fn in_row(&self, v: usize) -> (&[u32], &[u32]) {
        let range = self.incoming.offsets[v]..self.incoming.offsets[v + 1];
        (
            &self.incoming.neighbors[range.clone()],
            &self.incoming.colors[range],
        )
    }
    /// Number of arcs, loops included.
    pub fn arc_count(&self) -> usize {
        self.outgoing.neighbors.len()
    }
    pub fn is_automorphism(&self, p: &Permutation) -> Result<bool> {
        if p.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: p.degree(),
            });
        }
        for v in 0..self.degree() {
            if self.colors[v] != self.colors[p.images()[v] as usize] {
                return Ok(false);
            }
            for index in self.outgoing.offsets[v]..self.outgoing.offsets[v + 1] {
                if !self.outgoing.contains(
                    p.images()[v],
                    p.images()[self.outgoing.neighbors[index] as usize],
                    self.outgoing.colors[index],
                ) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
    pub fn analyze(&self, config: SearchConfig) -> Result<GraphResult> {
        analyze(self.degree(), self, config)
    }
    pub fn isomorphism_to(
        &self,
        other: &Self,
        config: SearchConfig,
    ) -> Result<Option<Permutation>> {
        let refiner = ColoredDigraphTransporter::new(self, other)?;
        if self.outgoing.neighbors.len() != other.outgoing.neighbors.len() {
            return Ok(None);
        }
        Ok(
            caylex_backtrack::transporter_search(self.degree(), &[&refiner], config)?
                .representative,
        )
    }
    pub fn storage_bytes_lower_bound(&self) -> usize {
        (self.colors.len() + self.loop_labels.len()) * size_of::<u32>()
            + self.outgoing.bytes()
            + self.incoming.bytes()
    }
}

pub struct ColoredDigraphTransporter<'a> {
    left: &'a ColoredDigraph,
    right: &'a ColoredDigraph,
}
impl<'a> ColoredDigraphTransporter<'a> {
    pub fn new(left: &'a ColoredDigraph, right: &'a ColoredDigraph) -> Result<Self> {
        if left.degree() != right.degree() {
            return Err(Error::DegreeMismatch {
                expected: left.degree(),
                actual: right.degree(),
            });
        }
        Ok(Self { left, right })
    }
}
impl Refiner for ColoredDigraphTransporter<'_> {
    fn degree(&self) -> usize {
        self.left.degree()
    }
    fn memory_bytes(&self) -> usize {
        self.left.storage_bytes_lower_bound() + self.right.storage_bytes_lower_bound()
    }
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        match side {
            Side::Left => self.left.refine(p, side, ctx),
            Side::Right => self.right.refine(p, side, ctx),
        }
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        if p.degree() != self.degree()
            || self.left.outgoing.neighbors.len() != self.right.outgoing.neighbors.len()
        {
            return false;
        }
        for v in 0..self.degree() {
            let image = p.images()[v];
            if self.left.colors[v] != self.right.colors[image as usize] {
                return false;
            }
            for i in self.left.outgoing.offsets[v]..self.left.outgoing.offsets[v + 1] {
                if !self.right.outgoing.contains(
                    image,
                    p.images()[self.left.outgoing.neighbors[i] as usize],
                    self.left.outgoing.colors[i],
                ) {
                    return false;
                }
            }
        }
        true
    }
}
impl Refiner for ColoredDigraph {
    fn degree(&self) -> usize {
        self.degree()
    }
    fn memory_bytes(&self) -> usize {
        self.storage_bytes_lower_bound()
    }
    fn supports_canonicalization(&self) -> bool {
        true
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        (!ctx.is_root() || ctx.split_by_labels(p, &self.colors, 0))
            && (!ctx.is_root()
                || self.loop_labels.is_empty()
                || ctx.split_by_labels(p, &self.loop_labels, 2))
            && ctx.refine_colored_csr(p, self.outgoing.view(), self.incoming.view(), 1)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.is_automorphism(p).unwrap_or(false)
    }
    fn append_code(&self, order: &[u32], _side: Side, out: &mut Vec<u64>) {
        out.push(order.len() as u64);
        out.extend(order.iter().map(|&v| u64::from(self.colors[v as usize])));
        let mut position = vec![0; self.degree()];
        for (i, &v) in order.iter().enumerate() {
            position[v as usize] = i as u32;
        }
        let mut edges = Vec::with_capacity(self.outgoing.neighbors.len());
        for v in 0..self.degree() {
            for index in self.outgoing.offsets[v]..self.outgoing.offsets[v + 1] {
                edges.push((
                    position[v],
                    position[self.outgoing.neighbors[index] as usize],
                    self.outgoing.colors[index],
                ));
            }
        }
        edges.sort_unstable();
        out.push(edges.len() as u64);
        for (a, b, c) in edges {
            out.extend([u64::from(a), u64::from(b), u64::from(c)]);
        }
    }
}
