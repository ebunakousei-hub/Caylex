//! Graph backtracking with extra vertices, and composite constraints.
//!
//! Jefferson, Pfeiffer, Waldecker and Wilson ("Permutation group algorithms
//! based on directed graphs") represent a constraint by a vertex- and
//! arc-coloured digraph on the points `Ω = {0, …, n-1}` together with
//! *extra vertices*. A permutation `g` of `Ω` satisfies the constraint when it
//! extends to an isomorphism of the digraphs that maps extra vertices to
//! extra vertices. Refinement is colour refinement of the whole digraph,
//! started from the current cells on `Ω`; only `Ω` is ever branched on.
//!
//! This module is an independent implementation of that idea inside the
//! Caylex partition engine: the refiner owns its digraph, colour-refines it
//! at every node from the partition the search hands it, and splits the
//! cells of `Ω` by the stable colours. Colours are ranks of
//! (colour, hash of the out-arcs, hash of the in-arcs) after sorting, so the
//! labels depend only on the digraph and the partition up to isomorphism;
//! that makes the refinement equivariant (a transporter maps left labels to
//! right labels) and keeps canonical traces invariant. Hash collisions can
//! only merge colours, which weakens refinement but never its correctness:
//! the leaf test is exact.
//!
//! [`Structure`] builds such digraphs from *composite constraints*: points,
//! constants, sets and tuples nested to any depth (sets of sets, sets of
//! tuples, tuples of sets of tuples, coloured hypergraphs, …). Each distinct
//! sub-object becomes one extra vertex with arcs to its members (colour 0 for
//! sets, the position for tuples). The leaf test of a structure is exact and
//! cheap: apply the permutation to the object, normalise, and compare.
use crate::{Partition, RefinementContext, Refiner, Side};
use caylex_backtrack::TraceEvent;
use caylex_core::resources::checkpoint;
use caylex_core::{Error, Result, validate_degree};
use caylex_graph::ColoredDigraph;
use caylex_permutation::Permutation;
use std::collections::HashMap;
use std::mem::size_of;
use std::sync::{Mutex, TryLockError};

/// A combinatorial object on the points `0..n`, acted on pointwise.
///
/// `Set` ignores order and repetition, `Tuple` keeps both, `Constant` is
/// fixed by every permutation (use it for labels and colours).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Structure {
    Point(u32),
    Constant(u64),
    Set(Vec<Structure>),
    Tuple(Vec<Structure>),
}
impl Structure {
    /// The canonical representative: sets sorted and deduplicated, recursively.
    pub fn normalized(&self) -> Structure {
        match self {
            Self::Point(_) | Self::Constant(_) => self.clone(),
            Self::Tuple(items) => Self::Tuple(items.iter().map(Self::normalized).collect()),
            Self::Set(items) => {
                let mut items: Vec<_> = items.iter().map(Self::normalized).collect();
                items.sort_unstable();
                items.dedup();
                Self::Set(items)
            }
        }
    }
    /// The image under `p` (right action: point `x` goes to `p[x]`),
    /// normalised.
    pub fn image(&self, p: &Permutation) -> Structure {
        self.map_points(&|x| p.images()[x as usize]).normalized()
    }
    fn map_points(&self, f: &dyn Fn(u32) -> u32) -> Structure {
        match self {
            Self::Point(x) => Self::Point(f(*x)),
            Self::Constant(c) => Self::Constant(*c),
            Self::Set(items) => Self::Set(items.iter().map(|s| s.map_points(f)).collect()),
            Self::Tuple(items) => Self::Tuple(items.iter().map(|s| s.map_points(f)).collect()),
        }
    }
    fn validate(&self, n: usize) -> Result<()> {
        match self {
            Self::Point(x) if *x as usize >= n => Err(Error::PointOutOfRange {
                point: *x,
                degree: n,
            }),
            Self::Point(_) | Self::Constant(_) => Ok(()),
            Self::Set(items) | Self::Tuple(items) => items.iter().try_for_each(|s| s.validate(n)),
        }
    }
    fn encode(&self, out: &mut Vec<u64>) {
        match self {
            Self::Point(x) => out.extend([0, u64::from(*x)]),
            Self::Constant(c) => out.extend([1, *c]),
            Self::Set(items) | Self::Tuple(items) => {
                out.push(if matches!(self, Self::Set(_)) { 2 } else { 3 });
                out.push(items.len() as u64);
                for item in items {
                    item.encode(out);
                }
            }
        }
    }
}

/// A vertex- and arc-coloured digraph on `n` points plus extra vertices.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Auxiliary {
    points: usize,
    /// Vertex colours as (kind, value): points `(0, colour)`, constants
    /// `(1, value)`, sets `(2, 0)`, tuples `(3, 0)`; plain digraphs use
    /// `(0, colour)` for every vertex.
    colors: Vec<(u64, u64)>,
    out_offsets: Vec<usize>,
    out: Vec<(u32, u32)>,
    in_offsets: Vec<usize>,
    inn: Vec<(u32, u32)>,
    /// Rank of each vertex colour among the distinct vertex colours, so
    /// that `static_rank[v] < static_rank[w]` iff `colors[v] < colors[w]`.
    static_rank: Vec<u32>,
    /// Start of each static colour block in `template`, and the total.
    block_start: Vec<usize>,
    /// Vertices grouped by static colour, ascending; inside a block the
    /// points come first (their slots are rewritten per call in cell
    /// order) and the extra vertices last.
    template: Vec<u32>,
}
impl Auxiliary {
    fn new(points: usize, colors: Vec<(u64, u64)>, arcs: &[(u32, u32, u32)]) -> Result<Self> {
        let total = colors.len();
        validate_degree(total)?;
        checkpoint()?;
        if total < points {
            return Err(Error::InvalidConstraint(
                "every point needs a vertex colour".into(),
            ));
        }
        if arcs
            .iter()
            .any(|&(a, b, _)| a as usize >= total || b as usize >= total)
        {
            return Err(Error::InvalidGraph("arc endpoint outside domain".into()));
        }
        let csr = |reverse| {
            let mut sorted: Vec<_> = arcs
                .iter()
                .map(|&(a, b, c)| if reverse { (b, a, c) } else { (a, b, c) })
                .collect();
            sorted.sort_unstable();
            sorted.dedup();
            let mut offsets = vec![0usize; total + 1];
            for &(a, _, _) in &sorted {
                offsets[a as usize + 1] += 1;
            }
            for i in 0..total {
                offsets[i + 1] += offsets[i];
            }
            let rows = sorted.into_iter().map(|(_, b, c)| (b, c)).collect();
            (offsets, rows)
        };
        let (out_offsets, out) = csr(false);
        let (in_offsets, inn) = csr(true);
        let mut palette = colors.clone();
        palette.sort_unstable();
        palette.dedup();
        let static_rank: Vec<u32> = colors
            .iter()
            .map(|c| palette.binary_search(c).expect("present") as u32)
            .collect();
        // Stable counting sort by static rank: points (vertices below
        // `points`) precede the extra vertices inside every block.
        let mut block_start = vec![0usize; palette.len() + 1];
        for &k in &static_rank {
            block_start[k as usize + 1] += 1;
        }
        for k in 0..palette.len() {
            block_start[k + 1] += block_start[k];
        }
        let mut cursor = block_start.clone();
        let mut template = vec![0u32; total];
        for (v, &k) in static_rank.iter().enumerate() {
            template[cursor[k as usize]] = v as u32;
            cursor[k as usize] += 1;
        }
        checkpoint()?;
        Ok(Self {
            points,
            colors,
            out_offsets,
            out,
            in_offsets,
            inn,
            static_rank,
            block_start,
            template,
        })
    }
    fn total(&self) -> usize {
        self.colors.len()
    }
    fn bytes(&self) -> usize {
        self.colors.len() * size_of::<(u64, u64)>()
            + (self.out_offsets.len() + self.in_offsets.len()) * size_of::<usize>()
            + (self.out.len() + self.inn.len()) * size_of::<(u32, u32)>()
    }
    /// The refinement key of `v` under `color`, after its own colour.
    #[inline]
    fn signature(&self, v: usize, color: &[u32]) -> u64 {
        let out = self.out[self.out_offsets[v]..self.out_offsets[v + 1]]
            .iter()
            .map(|&(w, c)| mix(u64::from(color[w as usize]) << 32 | u64::from(c)))
            .fold(0u64, u64::wrapping_add);
        let inn = self.inn[self.in_offsets[v]..self.in_offsets[v + 1]]
            .iter()
            .map(|&(w, c)| mix((u64::from(color[w as usize]) << 32 | u64::from(c)) ^ 0x5555_5555))
            .fold(0u64, u64::wrapping_add);
        mix(out) ^ inn
    }
    /// Stable colours of all vertices, starting from the cells of `p` on the
    /// points and the given colours on every vertex. Leaves the colour ranks
    /// in `scratch.color[..total]` and returns a fingerprint of the colour
    /// classes of the extra vertices and the number of colours.
    ///
    /// Each round ranks the keys `(colour, signature)`; the colour is the
    /// primary key, so the new ranks are the old classes in order, each
    /// split by ascending signature. The classes are kept as contiguous
    /// runs of `scratch.order`, so a round sorts only inside classes, and a
    /// singleton class (which cannot split) needs no signature at all. The
    /// ranks, counts and fingerprints are exactly those of sorting all
    /// `total` keys every round, as [`Self::refine_reference`] does.
    fn refine(&self, p: &Partition, scratch: &mut Scratch) -> Result<(u64, u32)> {
        checkpoint()?;
        let total = self.total();
        let blocks = self.block_start.len() - 1;
        scratch.reserve(total, blocks);
        let Scratch {
            color,
            next_color,
            order,
            starts,
            next_starts,
            cursor,
            keyed,
        } = scratch;
        // `color` and `next_color` stay whole vectors (at least `total`
        // long) so that a round can swap them.
        let order = &mut order[..total];
        // Initial colours: rank of (vertex colour, cell) for points and
        // (vertex colour, after every cell) for extra vertices. Visiting the
        // cells in ascending order fills each block's point slots sorted by
        // cell; the extra vertices stay at the end of their block.
        order.copy_from_slice(&self.template);
        cursor.clear();
        cursor.extend_from_slice(&self.block_start[..blocks]);
        let mut cell = 0;
        while cell < p.degree() {
            for &v in p.cell(cell) {
                let k = self.static_rank[v as usize] as usize;
                order[cursor[k]] = v;
                cursor[k] += 1;
            }
            cell = p.next_cell(cell);
        }
        starts.clear();
        let mut previous = None;
        for (i, &v) in order.iter().enumerate() {
            let cell = if (v as usize) < self.points {
                p.cell_of(v)
            } else {
                usize::MAX
            };
            let key = (self.static_rank[v as usize], cell);
            if previous != Some(key) {
                starts.push(i);
                previous = Some(key);
            }
            color[v as usize] = (starts.len() - 1) as u32;
        }
        starts.push(total);
        let mut count = starts.len() - 1;
        // A discrete colouring is stable: the next round would only confirm it.
        while count < total {
            checkpoint()?;
            next_starts.clear();
            for k in 0..count {
                let (a, b) = (starts[k], starts[k + 1]);
                if b - a == 1 {
                    next_color[order[a] as usize] = next_starts.len() as u32;
                    next_starts.push(a);
                    continue;
                }
                keyed.clear();
                keyed.extend(
                    order[a..b]
                        .iter()
                        .map(|&v| (self.signature(v as usize, color), v)),
                );
                keyed.sort_unstable();
                for (j, &(key, v)) in keyed.iter().enumerate() {
                    if j == 0 || key != keyed[j - 1].0 {
                        next_starts.push(a + j);
                    }
                    order[a + j] = v;
                    next_color[v as usize] = (next_starts.len() - 1) as u32;
                }
            }
            next_starts.push(total);
            let refined = next_starts.len() - 1;
            if refined == count {
                // No class split, so the new ranks equal the old ones.
                break;
            }
            std::mem::swap(color, next_color);
            std::mem::swap(starts, next_starts);
            count = refined;
        }
        // `order` lists the vertices by ascending colour, so the colours of
        // the extra vertices appear sorted.
        let fingerprint = order
            .iter()
            .filter(|&&v| v as usize >= self.points)
            .fold((total - self.points) as u64, |h, &v| {
                mix(h ^ u64::from(color[v as usize]))
            });
        checkpoint()?;
        Ok((fingerprint, count as u32))
    }
    /// The original whole-digraph recolouring: every round sorts the keys
    /// of all vertices. Kept as the specification [`Self::refine`] is
    /// tested against.
    #[cfg(test)]
    fn refine_reference(&self, p: &Partition) -> Result<(Vec<u32>, u64, u32)> {
        checkpoint()?;
        let total = self.total();
        // Initial colours: (vertex colour, cell) for points, (colour, extra).
        let mut initial: Vec<((u64, u64, u64), u32)> = (0..total)
            .map(|v| {
                let cell = if v < self.points {
                    p.cell_of(v as u32) as u64
                } else {
                    u64::MAX
                };
                ((self.colors[v].0, self.colors[v].1, cell), v as u32)
            })
            .collect();
        let mut color = vec![0u32; total];
        let mut count = rank(&mut initial, &mut color);
        let mut keys: Vec<((u64, u64), u32)> = vec![((0, 0), 0); total];
        loop {
            checkpoint()?;
            for v in 0..total {
                let out = self.out[self.out_offsets[v]..self.out_offsets[v + 1]]
                    .iter()
                    .map(|&(w, c)| mix(u64::from(color[w as usize]) << 32 | u64::from(c)))
                    .fold(0u64, u64::wrapping_add);
                let inn = self.inn[self.in_offsets[v]..self.in_offsets[v + 1]]
                    .iter()
                    .map(|&(w, c)| {
                        mix((u64::from(color[w as usize]) << 32 | u64::from(c)) ^ 0x5555_5555)
                    })
                    .fold(0u64, u64::wrapping_add);
                keys[v] = ((u64::from(color[v]), mix(out) ^ inn), v as u32);
            }
            let refined = rank(&mut keys, &mut color);
            if refined == count {
                break;
            }
            count = refined;
        }
        let mut extra: Vec<u32> = color[self.points..].to_vec();
        extra.sort_unstable();
        let fingerprint = extra
            .iter()
            .fold(extra.len() as u64, |h, &c| mix(h ^ u64::from(c)));
        checkpoint()?;
        Ok((color, fingerprint, count))
    }
}

/// The SplitMix64 finaliser.
#[inline]
fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Buffers of [`Auxiliary::refine`], reused across calls; their contents
/// never outlive one call.
#[derive(Debug, Default)]
struct Scratch {
    /// Colour rank of every vertex.
    color: Vec<u32>,
    next_color: Vec<u32>,
    /// The vertices, grouped by colour class in ascending colour.
    order: Vec<u32>,
    /// Start of each class in `order`, then the vertex count.
    starts: Vec<usize>,
    next_starts: Vec<usize>,
    /// Next free point slot of each static colour block.
    cursor: Vec<usize>,
    /// (signature, vertex) of one class being split.
    keyed: Vec<(u64, u32)>,
}
impl Scratch {
    fn reserve(&mut self, total: usize, blocks: usize) {
        for buffer in [&mut self.color, &mut self.next_color, &mut self.order] {
            if buffer.len() < total {
                buffer.resize(total, 0);
            }
        }
        self.starts.reserve(total + 1);
        self.next_starts.reserve(total + 1);
        self.cursor.reserve(blocks);
    }
}

/// Colours are the ranks of the sorted keys (equal keys, equal colour).
#[cfg(test)]
fn rank<K: Ord + Copy>(keys: &mut [(K, u32)], color: &mut [u32]) -> u32 {
    keys.sort_unstable();
    let mut next = 0u32;
    for i in 0..keys.len() {
        if i > 0 && keys[i].0 != keys[i - 1].0 {
            next += 1;
        }
        color[keys[i].1 as usize] = next;
    }
    if keys.is_empty() { 0 } else { next + 1 }
}

#[derive(Clone, Debug)]
enum Leaf {
    /// Exact test by normalised images.
    Structure { left: Structure, right: Structure },
    /// Exact test by a coloured digraph isomorphism that fixes the image of
    /// every point (the extra vertices are free).
    Digraph,
}

/// A constraint given by a coloured digraph on the points and extra
/// vertices: a permutation of the points is accepted when it extends to an
/// isomorphism of the digraphs that maps extra vertices to extra vertices.
#[derive(Debug)]
pub struct ExtraVertexRefiner {
    degree: usize,
    left: Auxiliary,
    right: Option<Auxiliary>,
    leaf: Leaf,
    stabilizer: bool,
    /// Refinement buffers. A call that finds them in use (the refiner is
    /// shared by concurrent searches) works in fresh buffers instead; the
    /// result does not depend on which.
    scratch: Mutex<Scratch>,
}
impl Clone for ExtraVertexRefiner {
    fn clone(&self) -> Self {
        Self {
            degree: self.degree,
            left: self.left.clone(),
            right: self.right.clone(),
            leaf: self.leaf.clone(),
            stabilizer: self.stabilizer,
            scratch: Mutex::default(),
        }
    }
}
impl ExtraVertexRefiner {
    /// A digraph on `degree` points (vertices `0..degree`) and
    /// `colors.len() - degree` extra vertices, with vertex colours `colors`
    /// and coloured arcs `(source, target, colour)`; transported to `right`.
    pub fn digraph_transporter(
        degree: usize,
        left: (&[u32], &[(u32, u32, u32)]),
        right: (&[u32], &[(u32, u32, u32)]),
    ) -> Result<Self> {
        validate_degree(degree)?;
        let to64 = |c: &[u32]| c.iter().map(|&x| (0, u64::from(x))).collect::<Vec<_>>();
        let a = Auxiliary::new(degree, to64(left.0), left.1)?;
        let right = if left == right {
            None
        } else {
            let b = Auxiliary::new(degree, to64(right.0), right.1)?;
            (a != b).then_some(b)
        };
        Ok(Self {
            degree,
            left: a,
            stabilizer: right.is_none(),
            right,
            leaf: Leaf::Digraph,
            scratch: Mutex::default(),
        })
    }
    /// The stabilizer of a digraph with extra vertices.
    pub fn digraph(degree: usize, colors: &[u32], arcs: &[(u32, u32, u32)]) -> Result<Self> {
        Self::digraph_transporter(degree, (colors, arcs), (colors, arcs))
    }
    /// Permutations mapping the composite object `left` to `right`.
    pub fn structure_transporter(
        degree: usize,
        left: &Structure,
        right: &Structure,
    ) -> Result<Self> {
        validate_degree(degree)?;
        left.validate(degree)?;
        right.validate(degree)?;
        let left = left.normalized();
        let right = right.normalized();
        let stabilizer = left == right;
        Ok(Self {
            degree,
            left: encode(degree, &left)?,
            right: if stabilizer {
                None
            } else {
                Some(encode(degree, &right)?)
            },
            stabilizer,
            leaf: Leaf::Structure { left, right },
            scratch: Mutex::default(),
        })
    }
    /// The stabilizer of a composite object.
    pub fn structure(degree: usize, object: &Structure) -> Result<Self> {
        Self::structure_transporter(degree, object, object)
    }
    /// Number of extra vertices of the left digraph.
    pub fn extra_vertices(&self) -> usize {
        self.left.total() - self.degree
    }
    fn side(&self, side: Side) -> &Auxiliary {
        match side {
            Side::Left => &self.left,
            Side::Right => self.right.as_ref().unwrap_or(&self.left),
        }
    }
    /// Point colours fixed by `images` (left point `x` to right `images[x]`)
    /// on the left, and the identity on the right; extra vertices keep
    /// their colours. An isomorphism between the two is an extension.
    fn digraph_extends(&self, p: &Permutation) -> Result<bool> {
        if self.stabilizer && p.is_identity() {
            return Ok(true);
        }
        let n = self.degree;
        let build = |aux: &Auxiliary, relabel: &dyn Fn(usize) -> u64| {
            // Colours as (original colour, point image or extra marker),
            // compressed jointly below so both sides share one palette.
            let colors: Vec<(u64, u64, u64)> = (0..aux.total())
                .map(|v| {
                    let (kind, value) = aux.colors[v];
                    (kind, value, if v < n { relabel(v) } else { u64::MAX })
                })
                .collect();
            let mut arcs = Vec::with_capacity(aux.out.len());
            for v in 0..aux.total() {
                for &(w, c) in &aux.out[aux.out_offsets[v]..aux.out_offsets[v + 1]] {
                    arcs.push((v as u32, w, c));
                }
            }
            (colors, arcs)
        };
        let (lc, la) = build(&self.left, &|v| u64::from(p.images()[v]));
        let (rc, ra) = build(self.side(Side::Right), &|v| v as u64);
        if lc.len() != rc.len() || la.len() != ra.len() {
            return Ok(false);
        }
        let mut palette: Vec<(u64, u64, u64)> = lc.iter().chain(&rc).copied().collect();
        palette.sort_unstable();
        palette.dedup();
        let index = |c: &(u64, u64, u64)| palette.binary_search(c).expect("present") as u32;
        let left = ColoredDigraph::new(lc.iter().map(index).collect(), &la)?;
        let right = ColoredDigraph::new(rc.iter().map(index).collect(), &ra)?;
        let config = caylex_backtrack::SearchConfig::default();
        Ok(left.isomorphism_to(&right, config)?.is_some())
    }
}

/// Extra vertex per distinct non-point sub-object (after normalisation),
/// arcs from a sub-object to its members.
fn encode(n: usize, object: &Structure) -> Result<Auxiliary> {
    // Vertex colours (kind, value): points (0, 0), constants (1, value),
    // sets (2, 0), tuples (3, 0).
    let mut colors: Vec<(u64, u64)> = vec![(0, 0); n];
    let mut arcs: Vec<(u32, u32, u32)> = Vec::new();
    let mut ids: HashMap<Structure, u32> = HashMap::new();
    fn visit(
        s: &Structure,
        colors: &mut Vec<(u64, u64)>,
        arcs: &mut Vec<(u32, u32, u32)>,
        ids: &mut HashMap<Structure, u32>,
    ) -> Result<u32> {
        if let Structure::Point(x) = s {
            return Ok(*x);
        }
        if let Some(&id) = ids.get(s) {
            return Ok(id);
        }
        checkpoint()?;
        let children: Vec<u32> = match s {
            Structure::Set(items) | Structure::Tuple(items) => items
                .iter()
                .map(|item| visit(item, colors, arcs, ids))
                .collect::<Result<_>>()?,
            _ => vec![],
        };
        let id = u32::try_from(colors.len())
            .map_err(|_| Error::InvalidConstraint("structure is too large".into()))?;
        colors.push(match s {
            Structure::Constant(c) => (1, *c),
            Structure::Set(_) => (2, 0),
            _ => (3, 0),
        });
        for (position, child) in children.into_iter().enumerate() {
            let label = match s {
                Structure::Set(_) => 0,
                _ => u32::try_from(position + 1)
                    .map_err(|_| Error::InvalidConstraint("tuple is too long".into()))?,
            };
            arcs.push((id, child, label));
        }
        ids.insert(s.clone(), id);
        Ok(id)
    }
    visit(object, &mut colors, &mut arcs, &mut ids)?;
    Auxiliary::new(n, colors, &arcs)
}

impl Refiner for ExtraVertexRefiner {
    fn degree(&self) -> usize {
        self.degree
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn is_stabilizer(&self) -> bool {
        self.stabilizer
    }
    fn supports_canonicalization(&self) -> bool {
        self.stabilizer && matches!(self.leaf, Leaf::Structure { .. })
    }
    fn memory_bytes(&self) -> usize {
        self.left.bytes() + self.right.as_ref().map_or(0, Auxiliary::bytes)
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        self.try_refine(p, side, ctx).unwrap_or(false)
    }
    fn try_refine(
        &self,
        p: &mut Partition,
        side: Side,
        ctx: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        let aux = self.side(side);
        let mut guard;
        let mut fresh;
        let scratch: &mut Scratch = match self.scratch.try_lock() {
            Ok(g) => {
                guard = g;
                &mut guard
            }
            // Every call rewrites the buffers before reading them, so a
            // panic in an earlier call leaves nothing stale behind.
            Err(TryLockError::Poisoned(e)) => {
                guard = e.into_inner();
                &mut guard
            }
            Err(TryLockError::WouldBlock) => {
                fresh = Scratch::default();
                &mut fresh
            }
        };
        let (fingerprint, count) = aux.refine(p, scratch)?;
        // The colour classes of the extra vertices must correspond on both
        // sides; the trace compares them, which prunes transporter branches
        // whose extra vertices cannot be matched.
        Ok(ctx.emit(TraceEvent::ColorCount {
            tag: 7,
            cell: 0,
            color: fingerprint,
            count,
        }) && ctx.split_by_labels(p, &scratch.color[..self.degree], 7))
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.try_is_satisfied(p).unwrap_or(false)
    }
    fn try_is_satisfied(&self, p: &Permutation) -> Result<bool> {
        checkpoint()?;
        if p.degree() != self.degree {
            return Ok(false);
        }
        let answer = match &self.leaf {
            Leaf::Structure { left, right } => &left.image(p) == right,
            Leaf::Digraph => self.digraph_extends(p)?,
        };
        checkpoint()?;
        Ok(answer)
    }
    fn append_code(&self, order: &[u32], side: Side, out: &mut Vec<u64>) {
        if let Leaf::Structure { left, right } = &self.leaf {
            let object = if side == Side::Left { left } else { right };
            let mut position = vec![0u32; self.degree];
            for (i, &v) in order.iter().enumerate() {
                position[v as usize] = i as u32;
            }
            object
                .map_points(&|x| position[x as usize])
                .normalized()
                .encode(out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng(u64);
    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_add(1);
            (mix(self.0) % n as u64) as usize
        }
    }

    fn check(aux: &Auxiliary, p: &Partition, scratch: &mut Scratch) {
        let (colors, fingerprint, count) = aux.refine_reference(p).unwrap();
        let got = aux.refine(p, scratch).unwrap();
        assert_eq!(got, (fingerprint, count));
        assert_eq!(&scratch.color[..aux.total()], &colors[..]);
    }

    /// Random partitions of the points, coarse and after individualising.
    fn partitions(n: usize, rng: &mut Rng, mut f: impl FnMut(&Partition)) {
        for classes in [1, 2, n.max(1)] {
            let keys: Vec<u32> = (0..n).map(|_| rng.below(classes) as u32).collect();
            let mut p = Partition::new(&keys).unwrap();
            f(&p);
            for _ in 0..n.min(3) {
                if let Some(cell) = p.branching_cell() {
                    let v = p.cell(cell)[rng.below(p.cell(cell).len())];
                    p.individualize(v);
                    f(&p);
                }
            }
        }
    }

    #[test]
    fn bucketed_refinement_matches_whole_digraph_sorting() {
        let mut rng = Rng(7);
        // One scratch across all sizes, as a refiner reuses it.
        let mut scratch = Scratch::default();
        for case in 0..300 {
            let n = rng.below(9);
            let extra = rng.below(7);
            let total = n + extra;
            if total == 0 {
                continue;
            }
            let palette = 1 + rng.below(3);
            let colors: Vec<(u64, u64)> =
                (0..total).map(|_| (0, rng.below(palette) as u64)).collect();
            let arcs: Vec<(u32, u32, u32)> = (0..rng.below(3 * total + 1))
                .map(|_| {
                    (
                        rng.below(total) as u32,
                        rng.below(total) as u32,
                        rng.below(1 + case % 3) as u32,
                    )
                })
                .collect();
            let aux = Auxiliary::new(n, colors, &arcs).unwrap();
            partitions(n, &mut rng, |p| check(&aux, p, &mut scratch));
        }
    }

    #[test]
    fn bucketed_refinement_matches_on_structures() {
        let mut scratch = Scratch::default();
        let pair = |a, b| Structure::Set(vec![Structure::Point(a), Structure::Point(b)]);
        let objects = [
            Structure::Set((0..6).map(|i| pair(i, (i + 1) % 6)).collect()),
            Structure::Tuple(vec![
                Structure::Set(vec![pair(0, 1), pair(2, 3)]),
                Structure::Tuple(vec![Structure::Point(4), Structure::Constant(9)]),
                Structure::Set(vec![pair(1, 5), Structure::Point(3)]),
            ]),
            Structure::Set(vec![
                Structure::Tuple(vec![Structure::Point(0), Structure::Point(1)]),
                Structure::Tuple(vec![Structure::Point(1), Structure::Point(0)]),
                Structure::Tuple(vec![Structure::Point(2), Structure::Point(3)]),
            ]),
        ];
        let mut rng = Rng(11);
        for object in &objects {
            let aux = encode(6, &object.normalized()).unwrap();
            partitions(6, &mut rng, |p| check(&aux, p, &mut scratch));
        }
    }
}
