use crate::{GraphResult, analyze};
use caylex_backtrack::{
    ColoredCsrView, Partition, RefinementContext, Refiner, RefinerSession, SearchConfig, Side,
};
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
    /// Whether the bijection `p` maps the arcs leaving every vertex onto the
    /// arcs leaving its image in `target`: `{(p(w), c) : v -c-> w}` equals
    /// `{(w', c) : p(v) -c-> w'}`. Arcs are a set (`ColoredDigraph::new`
    /// rejects duplicates) and `p` is injective, so equal out-degrees and
    /// inclusion suffice. The arcs of `p(v)` are marked per head: their
    /// number and the colour of the last one. A head reached by one arc is
    /// checked by its colour; only heads with parallel arcs (of different
    /// colours) fall back to the binary search. `O(n + m)` without parallel
    /// arcs; `marks` is clear on entry and on return.
    fn maps_onto(&self, target: &ColoredCsr, p: &[u32], marks: &mut ArcMarks) -> bool {
        (0..self.offsets.len() - 1).all(|v| {
            let image = p[v];
            let rows = self.offsets[v]..self.offsets[v + 1];
            let image_rows = target.offsets[image as usize]..target.offsets[image as usize + 1];
            if rows.len() != image_rows.len() {
                return false;
            }
            for i in image_rows.clone() {
                let head = target.neighbors[i] as usize;
                marks.count[head] += 1;
                marks.color[head] = target.colors[i];
            }
            let inside = rows.into_iter().all(|i| {
                let head = p[self.neighbors[i] as usize];
                let color = self.colors[i];
                match marks.count[head as usize] {
                    0 => false,
                    1 => marks.color[head as usize] == color,
                    _ => target.contains(image, head, color),
                }
            });
            for i in image_rows {
                marks.count[target.neighbors[i] as usize] = 0;
            }
            inside
        })
    }
    fn bytes(&self) -> usize {
        self.offsets.len() * size_of::<usize>()
            + (self.neighbors.len() + self.colors.len()) * size_of::<u32>()
    }
}

/// Per-vertex marks of [`ColoredCsr::maps_onto`].
struct ArcMarks {
    count: Vec<u32>,
    color: Vec<u32>,
}
impl ArcMarks {
    fn new(degree: usize) -> Self {
        Self {
            count: vec![0; degree],
            color: vec![0; degree],
        }
    }
}

/// The leaf check of a search over coloured digraphs, `left -> right`, with
/// the marks of [`ColoredCsr::maps_onto`] kept across leaves.
struct ArcIsomorphismCheck<'a> {
    left: &'a ColoredDigraph,
    right: &'a ColoredDigraph,
    marks: ArcMarks,
}
impl<'a> ArcIsomorphismCheck<'a> {
    fn new(left: &'a ColoredDigraph, right: &'a ColoredDigraph) -> Self {
        Self {
            left,
            right,
            marks: ArcMarks::new(right.degree()),
        }
    }
}
impl RefinerSession for ArcIsomorphismCheck<'_> {
    fn check(&mut self, p: &Permutation) -> bool {
        p.degree() == self.left.degree()
            && self.left.maps_to(self.right, p.images(), &mut self.marks)
    }
    fn memory_bytes(&self) -> usize {
        (self.marks.count.capacity() + self.marks.color.capacity()) * size_of::<u32>()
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
    /// Whether the permutation `images`, which moves exactly the vertices
    /// `from` of `moves` (to `to`), preserves vertex colours and arcs. Arcs
    /// between fixed vertices are fixed, and every other arc is checked from
    /// a moved end (its tail's outgoing row, or, for a fixed tail, its
    /// head's incoming row), so the image of the arc set lies in it; a
    /// bijection of a finite set into itself is onto. `mark` and `stamp` are
    /// scratch space kept between calls.
    pub(crate) fn preserves_arcs_at(
        &self,
        moves: &[(u32, u32)],
        images: &[u32],
        mark: &mut Vec<u32>,
        stamp: &mut u32,
    ) -> bool {
        if mark.len() != self.degree() {
            mark.clear();
            mark.resize(self.degree(), 0);
            *stamp = 0;
        }
        // Rows are sorted by (colour, neighbour). The image of the row of
        // `from` must equal the row of `to`: walk the colour segments of
        // both, and within a segment mark the neighbours of `to` and look up
        // the images of the neighbours of `from` (equal lengths make the
        // injective map onto). Incoming arcs from a moved tail were already
        // checked from that tail.
        let mut same = |from: (&[u32], &[u32]), to: (&[u32], &[u32]), skip_moved: bool| {
            if from.0.len() != to.0.len() || from.1 != to.1 {
                return false;
            }
            let mut start = 0;
            while start < from.0.len() {
                let color = from.1[start];
                let end = start + from.1[start..].partition_point(|&c| c == color);
                *stamp = stamp.wrapping_add(1);
                if *stamp == 0 {
                    mark.fill(0);
                    *stamp = 1;
                }
                for &w in &to.0[start..end] {
                    mark[w as usize] = *stamp;
                }
                for &w in &from.0[start..end] {
                    let image = images[w as usize];
                    if skip_moved && image != w {
                        continue;
                    }
                    if mark[image as usize] != *stamp {
                        return false;
                    }
                }
                start = end;
            }
            true
        };
        moves.iter().all(|&(from, to)| {
            let (f, t) = (from as usize, to as usize);
            self.colors[f] == self.colors[t]
                && same(self.out_row(f), self.out_row(t), false)
                && same(self.in_row(f), self.in_row(t), true)
        })
    }
    pub fn is_automorphism(&self, p: &Permutation) -> Result<bool> {
        if p.degree() != self.degree() {
            return Err(Error::DegreeMismatch {
                expected: self.degree(),
                actual: p.degree(),
            });
        }
        Ok(self.maps_to(self, p.images(), &mut ArcMarks::new(self.degree())))
    }
    /// Whether the bijection `p` is a colour-preserving isomorphism of
    /// coloured digraphs from `self` to `target` (of the same degree).
    fn maps_to(&self, target: &Self, p: &[u32], marks: &mut ArcMarks) -> bool {
        self.colors
            .iter()
            .zip(p)
            .all(|(&c, &image)| c == target.colors[image as usize])
            && self.outgoing.maps_onto(&target.outgoing, p, marks)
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
    fn certified_equivariant(&self) -> bool {
        true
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
        ArcIsomorphismCheck::new(self.left, self.right).check(p)
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(ArcIsomorphismCheck::new(self.left, self.right))
    }
}
impl Refiner for ColoredDigraph {
    fn degree(&self) -> usize {
        self.degree()
    }
    fn certified_equivariant(&self) -> bool {
        true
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
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(ArcIsomorphismCheck::new(self, self))
    }
    fn append_code(&self, order: &[u32], _side: Side, out: &mut Vec<u64>) {
        out.push(order.len() as u64);
        out.extend(order.iter().map(|&v| u64::from(self.colors[v as usize])));
        let mut position = vec![0; self.degree()];
        for (i, &v) in order.iter().enumerate() {
            position[v as usize] = i as u32;
        }
        if order.len() == self.degree() {
            // The arcs sorted by (tail position, head position, colour): the
            // tails in order, each row sorted on its own.
            out.push(self.outgoing.neighbors.len() as u64);
            out.reserve(3 * self.outgoing.neighbors.len());
            let mut row: Vec<(u32, u32)> = Vec::new();
            for (i, &v) in order.iter().enumerate() {
                let (targets, colors) = self.out_row(v as usize);
                row.clear();
                row.extend(
                    targets
                        .iter()
                        .zip(colors)
                        .map(|(&w, &c)| (position[w as usize], c)),
                );
                row.sort_unstable();
                for &(b, c) in &row {
                    out.extend([i as u64, u64::from(b), u64::from(c)]);
                }
            }
            return;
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

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((self.0 >> 33) % n as u64) as usize
        }
    }

    /// A random digraph with loops and parallel colours; half of them are
    /// closed under the cyclic group of `p`, so `p` is an automorphism.
    fn random(rng: &mut Rng, p: &[u32]) -> ColoredDigraph {
        let n = p.len();
        let closed = rng.below(2) == 0;
        let mut arcs = vec![];
        for _ in 0..rng.below(3 * n + 1) {
            let (mut a, mut b, c) = (
                rng.below(n) as u32,
                rng.below(n) as u32,
                rng.below(3) as u32,
            );
            arcs.push((a, b, c));
            if closed {
                for _ in 0..n {
                    (a, b) = (p[a as usize], p[b as usize]);
                    arcs.push((a, b, c));
                }
            }
        }
        arcs.sort_unstable();
        arcs.dedup();
        let base: Vec<u32> = (0..n).map(|_| rng.below(2) as u32).collect();
        // Closed digraphs colour each cycle of `p` by its least member.
        let colors = (0..n)
            .map(|v| {
                if !closed {
                    return base[v];
                }
                let (mut w, mut least) = (p[v] as usize, v);
                while w != v {
                    least = least.min(w);
                    w = p[w] as usize;
                }
                base[least]
            })
            .collect();
        ColoredDigraph::new(colors, &arcs).unwrap()
    }

    #[test]
    fn checking_moved_vertices_agrees_with_the_full_check() {
        let mut rng = Rng(7);
        let (mut mark, mut stamp) = (Vec::new(), 0u32);
        let mut positive = 0;
        for _ in 0..3000 {
            let n = 1 + rng.below(9);
            let mut images: Vec<u32> = (0..n as u32).collect();
            for _ in 0..rng.below(4) {
                images.swap(rng.below(n), rng.below(n));
            }
            let g = random(&mut rng, &images);
            let moves: Vec<(u32, u32)> = images
                .iter()
                .enumerate()
                .filter(|&(v, &w)| v as u32 != w)
                .map(|(v, &w)| (v as u32, w))
                .collect();
            let p = Permutation::new(images.clone()).unwrap();
            let expected = g.is_automorphism(&p).unwrap();
            positive += usize::from(expected && !moves.is_empty());
            assert_eq!(
                g.preserves_arcs_at(&moves, &images, &mut mark, &mut stamp),
                expected
            );
        }
        assert!(positive > 300, "{positive}");
    }

    #[test]
    fn row_by_row_codes_equal_a_global_sort() {
        let mut rng = Rng(11);
        for _ in 0..500 {
            let n = 1 + rng.below(12);
            let identity: Vec<u32> = (0..n as u32).collect();
            let g = random(&mut rng, &identity);
            let mut order = identity.clone();
            for i in (1..n).rev() {
                order.swap(i, rng.below(i + 1));
            }
            let mut code = vec![];
            g.append_code(&order, Side::Left, &mut code);
            let mut position = vec![0u32; n];
            for (i, &v) in order.iter().enumerate() {
                position[v as usize] = i as u32;
            }
            let mut arcs: Vec<(u32, u32, u32)> = vec![];
            for v in 0..n {
                let (targets, colors) = g.out_row(v);
                for (&w, &c) in targets.iter().zip(colors) {
                    arcs.push((position[v], position[w as usize], c));
                }
            }
            arcs.sort_unstable();
            let mut expected = vec![n as u64];
            expected.extend(order.iter().map(|&v| u64::from(g.colors()[v as usize])));
            expected.push(arcs.len() as u64);
            for (a, b, c) in arcs {
                expected.extend([u64::from(a), u64::from(b), u64::from(c)]);
            }
            assert_eq!(code, expected);
        }
    }

    /// The marked leaf check agrees with the definition (every arc maps to
    /// an arc, by binary search) on every permutation of small random
    /// digraphs with loops, parallel arcs of different colours and the
    /// colour `u32::MAX`, for automorphisms and for isomorphisms between two
    /// digraphs.
    #[test]
    fn marked_arc_check_matches_the_definition() {
        let mut state = 0x00C0_10DE_0000_0001u64;
        let mut next = |bound: u64| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) % bound
        };
        let palette = [0, 1, u32::MAX];
        let digraph = |n: usize, next: &mut dyn FnMut(u64) -> u64| {
            let mut arcs = Vec::new();
            for a in 0..n as u32 {
                for b in 0..n as u32 {
                    for &c in &palette {
                        if next(5) == 0 {
                            arcs.push((a, b, c));
                        }
                    }
                }
            }
            let colors = (0..n).map(|_| next(2) as u32).collect();
            ColoredDigraph::new(colors, &arcs).unwrap()
        };
        let reference = |left: &ColoredDigraph, right: &ColoredDigraph, p: &[u32]| {
            left.outgoing.neighbors.len() == right.outgoing.neighbors.len()
                && (0..left.degree()).all(|v| {
                    left.colors[v] == right.colors[p[v] as usize]
                        && (left.outgoing.offsets[v]..left.outgoing.offsets[v + 1]).all(|i| {
                            right.outgoing.contains(
                                p[v],
                                p[left.outgoing.neighbors[i] as usize],
                                left.outgoing.colors[i],
                            )
                        })
                })
        };
        let (mut agreed, mut accepted) = (0, 0);
        for trial in 0..60 {
            let n = 2 + trial % 4;
            let left = digraph(n, &mut next);
            // Half the trials compare against a relabelled copy.
            let right = if trial % 2 == 0 {
                left.clone()
            } else {
                let shuffle: Vec<u32> = {
                    let mut v: Vec<u32> = (0..n as u32).collect();
                    for i in (1..n).rev() {
                        v.swap(i, next(i as u64 + 1) as usize);
                    }
                    v
                };
                let arcs: Vec<_> = (0..n)
                    .flat_map(|a| {
                        let (heads, colors) = left.out_row(a);
                        heads
                            .iter()
                            .zip(colors)
                            .map(|(&b, &c)| (shuffle[a], shuffle[b as usize], c))
                            .collect::<Vec<_>>()
                    })
                    .collect();
                let mut colors = vec![0; n];
                for v in 0..n {
                    colors[shuffle[v] as usize] = left.colors[v];
                }
                ColoredDigraph::new(colors, &arcs).unwrap()
            };
            let mut marks = ArcMarks::new(n);
            let mut images: Vec<u32> = (0..n as u32).collect();
            // Heap's algorithm over all n! permutations.
            let mut c = vec![0usize; n];
            let mut i = 0;
            loop {
                let marked = left.maps_to(&right, &images, &mut marks);
                assert_eq!(marked, reference(&left, &right, &images), "{images:?}");
                assert!(marks.count.iter().all(|&k| k == 0));
                agreed += 1;
                accepted += usize::from(marked);
                while i < n && c[i] >= i {
                    c[i] = 0;
                    i += 1;
                }
                if i == n {
                    break;
                }
                images.swap(if i % 2 == 0 { 0 } else { c[i] }, i);
                c[i] += 1;
                i = 0;
            }
        }
        assert!(accepted > 60 && agreed > 1000, "{accepted} {agreed}");
    }
}
