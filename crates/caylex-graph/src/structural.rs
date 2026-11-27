//! Automorphism groups and canonical forms from graph structure.
//!
//! The generic engine searches one tree for the whole graph. Here the graph is
//! first decomposed along structure that every automorphism must respect, the
//! group is assembled from the pieces by a product formula, and the generic
//! search only ever sees the indecomposable pieces.
//!
//! Decomposition rules, applied recursively to a vertex-coloured graph `H`
//! with at least two vertices:
//!
//! 1. **Union.** `H` is disconnected. Automorphisms permute the connected
//!    components and map each component to an isomorphic one, so
//!    `Aut(H) = prod_j Aut(C_j) wr Sym(m_j)` over the isomorphism classes
//!    `C_j` with multiplicities `m_j`.
//! 2. **Join.** The complement of `H` is disconnected. `Aut(H)` is the
//!    automorphism group of the complement, and rule 1 applies to it. The
//!    complement is never built: a co-component is handled as an induced
//!    subgraph of `H`.
//! 3. **Twins.** Two vertices of equal colour are twins when every third
//!    vertex is adjacent to both or to neither. Being twins is an equivalence
//!    relation preserved by automorphisms, each class is independent or a
//!    clique, and any permutation inside a class is an automorphism. With `Q`
//!    the quotient coloured by (vertex colour, class kind, class size),
//!    `1 -> prod_i Sym(T_i) -> Aut(H) -> Aut(Q) -> 1` is exact and splits.
//! 4. **Modules** (0.6.6). Otherwise `H` and its complement are connected and
//!    `H` is twin-free, so its maximal strong modules partition the vertices
//!    and the quotient on them is prime. When colour refinement does not
//!    already make the partition discrete, the modules are found by
//!    partition refinement (see `modules`), each is analysed recursively,
//!    and `Aut(H) = (prod Aut(M_i)) x| Aut(Q)` with `Q` the prime quotient
//!    coloured by the canonical codes of the modules.
//! 5. Otherwise (`H` is prime, or its refinement is discrete) the generic
//!    canonical search runs on `H`.
//!
//! Every vertex set met by the recursion is a module of the input graph (all
//! outside vertices see it uniformly), so an automorphism of the induced
//! piece extended by the identity is an automorphism of the whole graph.
//!
//! The recursion is carried out with an explicit work stack (version 6), in
//! the order a recursive walk would take, so the nesting depth costs heap
//! memory only and is unbounded.
//!
//! These are classical facts (wreath products of components go back to
//! Jordan and Frucht; twin reduction and cotrees to Corneil, Lerchs and
//! Stewart Burlingham). What this module adds is their exact connection to
//! the engine: generators on the original vertices, each one checked, and a
//! group order from the product formula that certifies the single BSGS.
mod digraph;
mod modules;

use crate::{Csr, Graph, SearchConfig, SearchStats};
use caylex_backtrack::{RawSearchResult, Refiner, canonical_search};
use caylex_bsgs::{OrderCertificate, PermutationGroup};
use caylex_core::{Error, GroupOrder, Result, resources::checkpoint};
use caylex_permutation::Permutation;
use std::time::Instant;

/// Version of the canonical form produced by [`Graph::analyze_structural`].
///
/// Structural codes order the pieces of a decomposition by their own
/// canonical codes. They are unrelated to the search-trace order behind
/// `CANONICAL_CODE_VERSION`: codes of the two kinds must never be compared,
/// and stored structural codes must be regenerated when this number changes.
///
/// Version 2 differs from version 1 only for graphs whose version-1 analysis
/// reported `depth_fallbacks > 0`: chains of isolated and dominating vertices
/// no longer count towards the depth bound, so such graphs decompose further.
/// A version-1 code computed with `depth_fallbacks == 0` is equal to the
/// version-2 code of the same graph.
///
/// Version 3 (0.6.6) adds the substitution of maximal strong modules at
/// prime nodes. It differs from version 2 only for graphs whose version-3
/// analysis reports `module_nodes > 0`; every other graph has the same code
/// in both versions. Coloured digraphs have structural codes of their own
/// kind under the same number.
///
/// Version 4 (0.6.6) adds maximal strong modules of coloured digraphs
/// (complete, linear and prime roots). Codes of undirected graphs are the
/// same as in version 3. A coloured digraph has the same code in both
/// versions unless its version-4 analysis reports `module_nodes`,
/// `linear_nodes` or `join_nodes` above zero (digraphs had no join rule
/// before).
///
/// Version 5 (0.6.6) peels chains of universal vertices of coloured
/// digraphs iteratively, so, as for graphs in version 2, they no longer
/// count towards the depth bound. Codes of undirected graphs are the same
/// as in version 4, and a coloured digraph has the same code in both
/// versions unless its version-4 analysis reported `depth_fallbacks > 0`.
///
/// Version 6 (0.6.6) walks the decomposition with an explicit work stack
/// instead of a recursion, so nesting has no depth bound and nothing falls
/// back to the generic search because of depth. A graph or coloured digraph
/// has the same code in both versions unless its version-5 analysis
/// reported `depth_fallbacks > 0`.
///
/// Version 7 (7.0.0) inherits the codes of the generic search on prime
/// quotients and undecomposed pieces from `CANONICAL_CODE_VERSION` 6
/// (Hopcroft's rule in refinement). Every version-6 code must be
/// regenerated (on the 60 structured benchmark graphs, only those whose
/// analysis ran a generic search changed; that is an observation, not a
/// guarantee).
pub const STRUCTURAL_CANONICAL_CODE_VERSION: u32 = 7;

/// Which structure was recognised, and what it cost.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StructureStats {
    /// Disconnected pieces split into connected components.
    pub union_nodes: u64,
    /// Pieces with a disconnected complement split into co-components.
    pub join_nodes: u64,
    /// Pieces whose twin classes were contracted.
    pub twin_nodes: u64,
    /// Vertices removed from all quotients by contracting twin classes.
    pub twin_vertices_contracted: u64,
    /// Components or co-components isomorphic to an earlier sibling.
    pub isomorphic_copies: u64,
    /// Generic canonical searches, each on an indecomposable piece.
    pub generic_searches: u64,
    /// Total number of vertices given to generic searches.
    pub generic_vertices: u64,
    /// Order of the largest piece given to a generic search.
    pub largest_generic_search: usize,
    /// Pieces sent to the generic search only because of a depth bound.
    /// Always zero since `STRUCTURAL_CANONICAL_CODE_VERSION` 6, which has no
    /// such bound; kept so that reports keep their layout.
    pub depth_fallbacks: u64,
    /// Union and join nodes handled by peeling isolated or dominating
    /// vertices, without building an induced subgraph (also counted in
    /// `union_nodes` / `join_nodes`).
    pub peeled_nodes: u64,
    /// Prime nodes whose maximal strong modules were substituted (modules
    /// that are not twin classes; 0.6.6).
    pub module_nodes: u64,
    /// Vertices removed from quotients by contracting those modules.
    pub module_vertices_contracted: u64,
    /// Coloured digraphs only: pieces whose maximal strong modules are
    /// linearly ordered by one asymmetric arc label (0.6.6). Complete roots
    /// with a nonempty symmetric label are counted in `join_nodes`.
    pub linear_nodes: u64,
    /// Time in generic searches.
    pub generic_ns: u64,
    /// Time checking generators and building the certified BSGS.
    pub group_ns: u64,
    /// Remaining time: recognition, induced subgraphs, sorting and lifting.
    pub recognition_ns: u64,
}
impl StructureStats {
    /// True if at least one decomposition rule applied.
    pub fn decomposed(&self) -> bool {
        self.union_nodes + self.join_nodes + self.twin_nodes + self.module_nodes + self.linear_nodes
            > 0
    }
}

/// Result of [`Graph::analyze_structural`].
#[derive(Clone, Debug)]
pub struct StructuralGraphResult {
    /// The full automorphism group, on the vertices of the input graph.
    pub automorphisms: PermutationGroup,
    /// Maps each vertex to its position in the structural canonical graph.
    pub canonical_label: Permutation,
    /// Certificate of the relabelled graph, in the same layout as
    /// `GraphResult::canonical_code` but under
    /// [`STRUCTURAL_CANONICAL_CODE_VERSION`].
    pub canonical_code: Vec<u64>,
    /// Counters summed over the generic searches.
    pub stats: SearchStats,
    pub structure: StructureStats,
}

/// A permutation given by its moved points only, as `(point, image)`.
type Moves = Vec<(u32, u32)>;

struct Part {
    colors: Vec<u32>,
    offsets: Vec<usize>,
    neighbors: Vec<u32>,
    /// Name of each local vertex in the enclosing coordinate space.
    ids: Vec<u32>,
}
impl Part {
    fn view(&self) -> View<'_> {
        View {
            colors: &self.colors,
            offsets: &self.offsets,
            neighbors: &self.neighbors,
            ids: &self.ids,
        }
    }
}
#[derive(Clone, Copy)]
struct View<'a> {
    colors: &'a [u32],
    offsets: &'a [usize],
    neighbors: &'a [u32],
    ids: &'a [u32],
}
impl<'a> View<'a> {
    fn n(&self) -> usize {
        self.colors.len()
    }
    fn row(&self, v: usize) -> &'a [u32] {
        &self.neighbors[self.offsets[v]..self.offsets[v + 1]]
    }
}

/// Canonical data of one piece, in the coordinates of `View::ids`.
pub(crate) struct Canon {
    /// The vertices in canonical order.
    order: Vec<u32>,
    /// Complete isomorphism invariant. Two pieces with equal codes are
    /// isomorphic by the position-wise map between their orders.
    code: Vec<u64>,
    /// A base of the piece's automorphism group, and generators chosen to be
    /// strong for it: the generators fixing a prefix of the base generate
    /// that prefix's stabilizer. Strength only makes the final chain cheap
    /// (its orbits are complete as soon as the generators are entered); the
    /// certified order, not this property, establishes correctness.
    base: Vec<u32>,
    generators: Vec<Moves>,
    group_order: GroupOrder,
}

pub(crate) const TAG_VERTEX: u64 = 0;
pub(crate) const TAG_UNION: u64 = 1;
pub(crate) const TAG_JOIN: u64 = 2;
pub(crate) const TAG_TWINS: u64 = 3;
pub(crate) const TAG_SEARCH: u64 = 4;
pub(crate) const TAG_MODULES: u64 = 5;
pub(crate) const TAG_COMPLETE: u64 = 6;
pub(crate) const TAG_LINEAR: u64 = 7;

fn connected_components(view: View<'_>) -> (usize, Vec<u32>) {
    let n = view.n();
    let mut label = vec![u32::MAX; n];
    let mut stack = Vec::new();
    let mut count = 0u32;
    for start in 0..n {
        if label[start] != u32::MAX {
            continue;
        }
        label[start] = count;
        stack.push(start);
        while let Some(v) = stack.pop() {
            for &w in view.row(v) {
                if label[w as usize] == u32::MAX {
                    label[w as usize] = count;
                    stack.push(w as usize);
                }
            }
        }
        count += 1;
    }
    (count as usize, label)
}

/// Components of the complement in `O(n + m)`, without building it.
///
/// A vertex in a smallest co-component `A` is adjacent to all `n - |A| >= n/2`
/// vertices outside it, so a maximum degree below `n / 2` proves that the
/// complement is connected and the scan is skipped.
fn complement_components(view: View<'_>) -> (usize, Vec<u32>) {
    let n = view.n();
    let max_degree = (0..n).map(|v| view.row(v).len()).max().unwrap_or(0);
    if 2 * max_degree < n {
        return (1, Vec::new());
    }
    let mut label = vec![u32::MAX; n];
    let mut remaining: Vec<u32> = (0..n as u32).collect();
    let mut adjacent = vec![false; n];
    let mut stack = Vec::new();
    let mut count = 0u32;
    while let Some(start) = remaining.pop() {
        label[start as usize] = count;
        stack.push(start);
        while let Some(u) = stack.pop() {
            for &w in view.row(u as usize) {
                adjacent[w as usize] = true;
            }
            // Unvisited non-neighbours of u are its neighbours in the
            // complement. Vertices that stay are charged to an edge at u.
            let mut i = 0;
            while i < remaining.len() {
                let w = remaining[i];
                if adjacent[w as usize] {
                    i += 1;
                } else {
                    label[w as usize] = count;
                    stack.push(w);
                    remaining.swap_remove(i);
                }
            }
            for &w in view.row(u as usize) {
                adjacent[w as usize] = false;
            }
        }
        count += 1;
    }
    (count as usize, label)
}

/// Induced subgraphs on the classes of `label`. Local names are increasing in
/// the parent's names, so adjacency rows stay sorted.
fn induced(view: View<'_>, label: &[u32], count: usize) -> Vec<Part> {
    let n = view.n();
    let mut sizes = vec![0u32; count];
    let mut local = vec![0u32; n];
    for v in 0..n {
        local[v] = sizes[label[v] as usize];
        sizes[label[v] as usize] += 1;
    }
    let mut parts: Vec<Part> = sizes
        .iter()
        .map(|&size| Part {
            colors: Vec::with_capacity(size as usize),
            offsets: {
                let mut offsets = Vec::with_capacity(size as usize + 1);
                offsets.push(0);
                offsets
            },
            neighbors: Vec::new(),
            ids: Vec::with_capacity(size as usize),
        })
        .collect();
    for v in 0..n {
        let part = &mut parts[label[v] as usize];
        part.ids.push(view.ids[v]);
        part.colors.push(view.colors[v]);
        for &w in view.row(v) {
            if label[w as usize] == label[v] {
                part.neighbors.push(local[w as usize]);
            }
        }
        part.offsets.push(part.neighbors.len());
    }
    parts
}

/// The induced subgraph on `members` (increasing, all marked in `alive`),
/// with local names in increasing order of the parent's names.
fn induced_members(view: View<'_>, members: &[u32], alive: &[bool]) -> Part {
    let mut local = vec![u32::MAX; view.n()];
    for (i, &v) in members.iter().enumerate() {
        local[v as usize] = i as u32;
    }
    let mut part = Part {
        colors: Vec::with_capacity(members.len()),
        offsets: Vec::with_capacity(members.len() + 1),
        neighbors: Vec::new(),
        ids: Vec::with_capacity(members.len()),
    };
    part.offsets.push(0);
    for &v in members {
        part.ids.push(view.ids[v as usize]);
        part.colors.push(view.colors[v as usize]);
        part.neighbors.extend(
            view.row(v as usize)
                .iter()
                .filter(|&&w| alive[w as usize])
                .map(|&w| local[w as usize]),
        );
        part.offsets.push(part.neighbors.len());
    }
    part
}

pub(crate) fn mix(v: u32) -> u64 {
    let mut z = (u64::from(v) + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// `N(u) \ {v} == N(v) \ {u}` for adjacent `u`, `v` (rows are sorted).
fn closed_rows_equal(view: View<'_>, u: usize, v: usize) -> bool {
    let (a, b) = (view.row(u), view.row(v));
    if a.len() != b.len() || a.binary_search(&(v as u32)).is_err() {
        return false;
    }
    let mut x = a.iter().filter(|&&w| w as usize != v);
    let mut y = b.iter().filter(|&&w| w as usize != u);
    loop {
        match (x.next(), y.next()) {
            (None, None) => return true,
            (p, q) if p == q => {}
            _ => return false,
        }
    }
}

const KIND_SINGLE: u32 = 0;
const KIND_INDEPENDENT: u32 = 1;
const KIND_CLIQUE: u32 = 2;

/// Twin classes as `(representative of each vertex, kind of each vertex)`,
/// or `None` if every class is a single vertex. The representative of a
/// class is its smallest member.
///
/// Hashes only select candidates; every merge is decided by comparing the
/// actual neighbourhoods, so a collision can cost time but never an answer.
fn twin_classes(view: View<'_>) -> Option<(Vec<u32>, Vec<u32>)> {
    let n = view.n();
    let open: Vec<u64> = (0..n)
        .map(|v| {
            view.row(v)
                .iter()
                .fold(0u64, |sum, &w| sum.wrapping_add(mix(w)))
        })
        .collect();
    let mut representative: Vec<u32> = (0..n as u32).collect();
    let mut kind = vec![KIND_SINGLE; n];
    let mut found = false;
    let mut keys: Vec<(u32, usize, u64, u32)> = Vec::with_capacity(n);
    let mut leaders: Vec<u32> = Vec::new();
    for closed in [false, true] {
        keys.clear();
        for v in 0..n {
            // A vertex with a non-adjacent twin has no adjacent twin.
            if kind[v] != KIND_SINGLE {
                continue;
            }
            let hash = if closed {
                open[v].wrapping_add(mix(v as u32))
            } else {
                open[v]
            };
            keys.push((view.colors[v], view.row(v).len(), hash, v as u32));
        }
        keys.sort_unstable();
        let mut start = 0;
        while start < keys.len() {
            let mut end = start + 1;
            while end < keys.len()
                && (keys[end].0, keys[end].1, keys[end].2)
                    == (keys[start].0, keys[start].1, keys[start].2)
            {
                end += 1;
            }
            if end - start > 1 {
                leaders.clear();
                for &(_, _, _, v) in &keys[start..end] {
                    let twin = leaders.iter().copied().find(|&u| {
                        if closed {
                            closed_rows_equal(view, u as usize, v as usize)
                        } else {
                            view.row(u as usize) == view.row(v as usize)
                        }
                    });
                    if let Some(u) = twin {
                        representative[v as usize] = u;
                        let class_kind = if closed {
                            KIND_CLIQUE
                        } else {
                            KIND_INDEPENDENT
                        };
                        kind[u as usize] = class_kind;
                        kind[v as usize] = class_kind;
                        found = true;
                    } else {
                        leaders.push(v);
                    }
                }
            }
            start = end;
        }
    }
    found.then_some((representative, kind))
}

pub(crate) fn multiply_factorial(order: &mut GroupOrder, m: usize) {
    for i in 2..=m {
        order.multiply(i as u32);
    }
}

/// Where the data of a piece lives: the input graph itself, or an induced
/// copy owned by the work stack.
enum Source<'a> {
    Input(View<'a>),
    Built(Part),
}
impl Source<'_> {
    fn view(&self) -> View<'_> {
        match self {
            Source::Input(view) => *view,
            Source::Built(part) => part.view(),
        }
    }
}

/// A node whose children are on the work stack, with what it needs to
/// combine their canonical data once all of them are done.
enum Pending<'a> {
    /// Rules 1 and 2: `count` children of a piece of `n` vertices.
    Pieces { tag: u64, n: usize, count: usize },
    /// Rule 3: the one child is the quotient. `code` is the node's prefix.
    Twins {
        source: Source<'a>,
        members: Vec<Vec<u32>>,
        code: Vec<u64>,
    },
    /// Rule 4: one child per module; the quotient is searched afterwards.
    Modules {
        source: Source<'a>,
        found: Vec<Vec<u32>>,
        label: Vec<u32>,
    },
    /// A peeled chain, with the rest of the piece as its child if nonempty.
    Peel {
        source: Source<'a>,
        levels: Vec<PeelLevel>,
        has_rest: bool,
    },
}

/// One peeled node: (tag, removed vertices, size of the piece they were
/// removed from).
type PeelLevel = (u64, Vec<u32>, usize);

enum Task<'a> {
    /// Decompose a piece: its canonical data is pushed on the result stack,
    /// directly or by the `Combine` task this pushes above its children.
    Analyse {
        source: Source<'a>,
        whole: Option<&'a Graph>,
        known_biconnected: bool,
    },
    /// Pop the canonical data of the node's children and push the node's.
    Combine(Pending<'a>),
}

struct Engine {
    config: SearchConfig,
    stats: SearchStats,
    structure: StructureStats,
}
impl Engine {
    /// Canonical data of the whole graph `view`.
    ///
    /// The decomposition tree is walked depth first with an explicit work
    /// stack, children in order, so its depth costs heap and not call
    /// stack: nesting is unbounded. The pieces, their order and the generic
    /// searches (and so the shared node budget) are those of a recursion.
    fn canon<'a>(&mut self, view: View<'a>, whole: &'a Graph) -> Result<Canon> {
        let mut tasks = vec![Task::Analyse {
            source: Source::Input(view),
            whole: Some(whole),
            known_biconnected: false,
        }];
        let mut done: Vec<Canon> = Vec::new();
        while let Some(task) = tasks.pop() {
            let canon = match task {
                Task::Analyse {
                    source,
                    whole,
                    known_biconnected,
                } => match self.analyse(source, whole, known_biconnected, &mut tasks)? {
                    Some(canon) => canon,
                    None => continue,
                },
                Task::Combine(pending) => self.combine(pending, &mut done)?,
            };
            done.push(canon);
        }
        debug_assert_eq!(done.len(), 1);
        Ok(done.pop().expect("the root is analysed"))
    }

    /// Push `pending` and, above it, one task per child (the first on top).
    fn expand<'a>(
        tasks: &mut Vec<Task<'a>>,
        pending: Pending<'a>,
        children: Vec<Part>,
        known_biconnected: bool,
    ) {
        tasks.push(Task::Combine(pending));
        tasks.extend(children.into_iter().rev().map(|part| Task::Analyse {
            source: Source::Built(part),
            whole: None,
            known_biconnected,
        }));
    }

    /// The rules for one piece. Returns its canonical data when no rule
    /// leaves children to analyse; otherwise pushes the node on `tasks`.
    fn analyse<'a>(
        &mut self,
        source: Source<'a>,
        whole: Option<&'a Graph>,
        known_biconnected: bool,
        tasks: &mut Vec<Task<'a>>,
    ) -> Result<Option<Canon>> {
        checkpoint()?;
        let view = source.view();
        let n = view.n();
        if n == 0 {
            return Ok(Some(Canon {
                order: vec![],
                code: vec![TAG_VERTEX],
                base: vec![],
                generators: vec![],
                group_order: GroupOrder::one(),
            }));
        }
        if n == 1 {
            return Ok(Some(Canon {
                order: vec![view.ids[0]],
                code: vec![TAG_VERTEX, u64::from(view.colors[0])],
                base: vec![],
                generators: vec![],
                group_order: GroupOrder::one(),
            }));
        }
        if !known_biconnected {
            if let Some((levels, rest)) = self.peel(view)? {
                let has_rest = rest.is_some();
                let pending = Pending::Peel {
                    source,
                    levels,
                    has_rest,
                };
                Self::expand(tasks, pending, rest.into_iter().collect(), false);
                return Ok(None);
            }
            let (count, label) = connected_components(view);
            if count > 1 {
                self.structure.union_nodes += 1;
                let parts = induced(view, &label, count);
                // A component is connected and a co-component is
                // co-connected, but neither is known to be both.
                Self::expand(
                    tasks,
                    Pending::Pieces {
                        tag: TAG_UNION,
                        n,
                        count,
                    },
                    parts,
                    false,
                );
                return Ok(None);
            }
            let (count, label) = complement_components(view);
            if count > 1 {
                self.structure.join_nodes += 1;
                let parts = induced(view, &label, count);
                Self::expand(
                    tasks,
                    Pending::Pieces {
                        tag: TAG_JOIN,
                        n,
                        count,
                    },
                    parts,
                    false,
                );
                return Ok(None);
            }
        }
        if let Some((representative, kind)) = twin_classes(view) {
            let (members, code, quotient) = self.twins(view, &representative, &kind)?;
            let pending = Pending::Twins {
                source,
                members,
                code,
            };
            // Contracting modules keeps the graph and its complement connected.
            Self::expand(tasks, pending, vec![quotient], true);
            return Ok(None);
        }
        // The piece and its complement are connected. No twins of the same
        // colour remain, but vertices of different colours can share a module.
        if let Some(found) = modules::maximal_strong_modules(view)? {
            let k = found.len();
            self.structure.module_nodes += 1;
            self.structure.module_vertices_contracted += (n - k) as u64;
            let mut label = vec![0u32; n];
            for (c, list) in found.iter().enumerate() {
                for &v in list {
                    label[v as usize] = c as u32;
                }
            }
            let parts = induced(view, &label, k);
            let pending = Pending::Modules {
                source,
                found,
                label,
            };
            Self::expand(tasks, pending, parts, false);
            return Ok(None);
        }
        self.search(view, whole).map(Some)
    }

    /// The canonical data of a node from that of its children, which are
    /// the top entries of `done` (the first child lowest).
    fn combine(&mut self, pending: Pending<'_>, done: &mut Vec<Canon>) -> Result<Canon> {
        match pending {
            Pending::Pieces { tag, n, count } => {
                let children = done.split_off(done.len() - count);
                self.assemble(children, tag, n)
            }
            Pending::Twins {
                source,
                members,
                code,
            } => {
                let inner = done.pop().expect("the quotient is analysed");
                Ok(lift_twins(inner, &members, source.view().ids, code))
            }
            Pending::Modules {
                source,
                found,
                label,
            } => {
                let children = done.split_off(done.len() - found.len());
                self.modules(source.view(), &found, &label, children)
            }
            Pending::Peel {
                source,
                levels,
                has_rest,
            } => {
                let current = if has_rest {
                    Some(done.pop().expect("the rest is analysed"))
                } else {
                    None
                };
                self.unpeel(source.view(), levels, current)
            }
        }
    }

    /// Rule 4: substitute the maximal strong modules of a prime node, once
    /// their canonical data `children` is known.
    ///
    /// The quotient on the modules is prime, coloured by the canonical codes
    /// of the modules. An automorphism permutes the modules and maps each to
    /// one with an equal code; conversely a coloured quotient automorphism
    /// lifts by mapping each module to its image position by position in
    /// canonical order (an isomorphism, since the codes are equal), and arcs
    /// between modules are uniform. So `Aut = (prod Aut(M_i)) x| Aut(Q)`.
    fn modules(
        &mut self,
        view: View<'_>,
        found: &[Vec<u32>],
        label: &[u32],
        children: Vec<Canon>,
    ) -> Result<Canon> {
        let k = found.len();
        let mut table: Vec<&[u64]> = children.iter().map(|c| c.code.as_slice()).collect();
        table.sort_unstable();
        table.dedup();
        let mut quotient = Part {
            colors: Vec::with_capacity(k),
            offsets: Vec::with_capacity(k + 1),
            neighbors: Vec::new(),
            ids: (0..k as u32).collect(),
        };
        quotient.offsets.push(0);
        for (c, list) in found.iter().enumerate() {
            checkpoint()?;
            quotient.colors.push(
                table
                    .binary_search(&children[c].code.as_slice())
                    .expect("present") as u32,
            );
            let first = quotient.neighbors.len();
            for &w in view.row(list[0] as usize) {
                let d = label[w as usize];
                if d as usize != c {
                    quotient.neighbors.push(d);
                }
            }
            quotient.neighbors[first..].sort_unstable();
            let mut write = first;
            for read in first..quotient.neighbors.len() {
                if write == first || quotient.neighbors[write - 1] != quotient.neighbors[read] {
                    quotient.neighbors[write] = quotient.neighbors[read];
                    write += 1;
                }
            }
            quotient.neighbors.truncate(write);
            quotient.offsets.push(write);
        }
        let mut code = vec![TAG_MODULES, table.len() as u64];
        for entry in &table {
            code.push(entry.len() as u64);
            code.extend_from_slice(entry);
        }
        // The quotient of a prime node is prime: no rule applies to it.
        let inner = self.search(quotient.view(), None)?;
        Ok(substitute(inner, children, code))
    }

    /// Rules 1 and 2 along a chain of isolated and dominating vertices,
    /// without building any intermediate induced subgraph.
    ///
    /// Let `P` be a piece with at least two vertices. If `P` has isolated
    /// vertices `I`, the components of `P` are the singletons of `I` and the
    /// components of `P - I`; when `P - I` has a dominating vertex it is
    /// connected, so the union node has exactly the children `I` and
    /// `P - I`. Dually, dominating vertices `D` are isolated in the
    /// complement, and when `P - D` has an isolated vertex it is co-connected,
    /// so the join node has the children `D` and `P - D`. Removing an
    /// isolated vertex changes no degree, and removing `D` lowers each other
    /// degree by `|D|`, so degrees are maintained in `O(deg)` per removed
    /// vertex. The chain stops at the first piece that is neither (or whose
    /// remainder is not known to be connected, resp. co-connected); that
    /// piece alone is built, to be analysed as a child of the chain.
    ///
    /// The nodes and children are exactly those the plain rules would build,
    /// and they are assembled by the same code ([`Engine::unpeel`]), so the
    /// canonical code is unchanged; a whole threshold graph costs
    /// `O(n^2 + m)` instead of one induced copy per nesting level
    /// (`O(n·m)`). Returns `None` (having done `O(n)` work) when the first
    /// step does not apply, and otherwise the peeled levels and the rest of
    /// the piece, if any.
    fn peel(&mut self, view: View<'_>) -> Result<Option<(Vec<PeelLevel>, Option<Part>)>> {
        let n = view.n();
        let mut degree: Vec<usize> = (0..n).map(|v| view.row(v).len()).collect();
        if !degree.iter().any(|&d| d == 0 || d == n - 1) {
            return Ok(None);
        }
        let mut alive = vec![true; n];
        let mut members: Vec<u32> = (0..n as u32).collect();
        let mut levels: Vec<PeelLevel> = Vec::new();
        let mut rest_needs_search = true;
        loop {
            checkpoint()?;
            let size = members.len();
            debug_assert!(size >= 2);
            let isolated: Vec<u32> = members
                .iter()
                .copied()
                .filter(|&v| degree[v as usize] == 0)
                .collect();
            let (tag, removed) = if !isolated.is_empty() {
                (TAG_UNION, isolated)
            } else {
                let dominating: Vec<u32> = members
                    .iter()
                    .copied()
                    .filter(|&v| degree[v as usize] == size - 1)
                    .collect();
                if dominating.is_empty() {
                    break;
                }
                (TAG_JOIN, dominating)
            };
            let rest = size - removed.len();
            // A single remaining vertex would itself have been removed.
            debug_assert_ne!(rest, 1);
            for &v in &removed {
                alive[v as usize] = false;
            }
            if rest > 0 {
                // The remainder must be one child: connected for a union (it
                // has a dominating vertex), co-connected for a join (it has an
                // isolated vertex; each survivor sees every removed vertex).
                let (target, shift) = if tag == TAG_UNION {
                    (rest - 1, 0)
                } else {
                    (0, removed.len())
                };
                let single_child = members
                    .iter()
                    .any(|&v| alive[v as usize] && degree[v as usize] - shift == target);
                if !single_child {
                    for &v in &removed {
                        alive[v as usize] = true;
                    }
                    break;
                }
            }
            if tag == TAG_JOIN {
                for &v in &removed {
                    for &w in view.row(v as usize) {
                        if alive[w as usize] {
                            degree[w as usize] -= 1;
                        }
                    }
                }
            }
            members.retain(|&v| alive[v as usize]);
            levels.push((tag, removed, size));
            if tag == TAG_UNION {
                self.structure.union_nodes += 1;
            } else {
                self.structure.join_nodes += 1;
            }
            self.structure.peeled_nodes += 1;
            if members.is_empty() {
                rest_needs_search = false;
                break;
            }
        }
        if levels.is_empty() {
            return Ok(None);
        }
        let rest = rest_needs_search.then(|| induced_members(view, &members, &alive));
        Ok(Some((levels, rest)))
    }

    /// Assemble the nodes of a peeled chain from the innermost outwards,
    /// starting from the canonical data of the rest of the piece.
    fn unpeel(
        &mut self,
        view: View<'_>,
        mut levels: Vec<PeelLevel>,
        mut current: Option<Canon>,
    ) -> Result<Canon> {
        while let Some((tag, removed, size)) = levels.pop() {
            checkpoint()?;
            let mut children: Vec<Canon> = removed
                .iter()
                .map(|&v| Canon {
                    order: vec![view.ids[v as usize]],
                    code: vec![TAG_VERTEX, u64::from(view.colors[v as usize])],
                    base: vec![],
                    generators: vec![],
                    group_order: GroupOrder::one(),
                })
                .collect();
            children.extend(current.take());
            current = Some(self.assemble(children, tag, size)?);
        }
        Ok(current.expect("a peeled chain has a node"))
    }

    fn assemble(&mut self, children: Vec<Canon>, tag: u64, n: usize) -> Result<Canon> {
        assemble(&mut self.structure, children, tag, n)
    }

    /// Rule 3: contract every twin class. Returns the classes, the node's
    /// code prefix and the coloured quotient, which is canonised next.
    fn twins(
        &mut self,
        view: View<'_>,
        representative: &[u32],
        kind: &[u32],
    ) -> Result<(Vec<Vec<u32>>, Vec<u64>, Part)> {
        let n = view.n();
        // Classes are numbered by their smallest member.
        let mut class = vec![u32::MAX; n];
        let mut members: Vec<Vec<u32>> = Vec::new();
        for v in 0..n {
            let leader = representative[v] as usize;
            if leader == v {
                class[v] = members.len() as u32;
                members.push(vec![v as u32]);
            } else {
                class[v] = class[leader];
                members[class[leader] as usize].push(v as u32);
            }
        }
        let k = members.len();
        self.structure.twin_nodes += 1;
        self.structure.twin_vertices_contracted += (n - k) as u64;
        // A quotient vertex remembers everything automorphisms must preserve
        // about its class: vertex colour, independent or clique, and size.
        let signature = |c: usize| {
            let leader = members[c][0] as usize;
            (view.colors[leader], kind[leader], members[c].len() as u32)
        };
        let mut table: Vec<(u32, u32, u32)> = (0..k).map(signature).collect();
        table.sort_unstable();
        table.dedup();
        let mut quotient = Part {
            colors: Vec::with_capacity(k),
            offsets: Vec::with_capacity(k + 1),
            neighbors: Vec::new(),
            ids: (0..k as u32).collect(),
        };
        quotient.offsets.push(0);
        for (c, list) in members.iter().enumerate() {
            checkpoint()?;
            quotient
                .colors
                .push(table.binary_search(&signature(c)).expect("present") as u32);
            let first = quotient.neighbors.len();
            for &w in view.row(list[0] as usize) {
                let d = class[w as usize];
                if d as usize != c {
                    quotient.neighbors.push(d);
                }
            }
            quotient.neighbors[first..].sort_unstable();
            let mut write = first;
            for read in first..quotient.neighbors.len() {
                if write == first || quotient.neighbors[write - 1] != quotient.neighbors[read] {
                    quotient.neighbors[write] = quotient.neighbors[read];
                    write += 1;
                }
            }
            quotient.neighbors.truncate(write);
            quotient.offsets.push(write);
        }
        let mut code = vec![TAG_TWINS, table.len() as u64];
        for &(color, class_kind, size) in &table {
            code.extend([u64::from(color), u64::from(class_kind), u64::from(size)]);
        }
        Ok((members, code, quotient))
    }

    /// Rule 5: the generic search, with no BSGS for the piece.
    fn search(&mut self, view: View<'_>, whole: Option<&Graph>) -> Result<Canon> {
        let n = view.n();
        let built;
        let graph = match whole {
            Some(graph) => graph,
            None => {
                built = Graph {
                    colors: view.colors.to_vec(),
                    adjacency: Csr {
                        offsets: view.offsets.to_vec(),
                        neighbors: view.neighbors.to_vec(),
                    },
                };
                &built
            }
        };
        let started = Instant::now();
        // One node budget for the whole analysis.
        let config = SearchConfig {
            node_limit: self.config.node_limit.saturating_sub(self.stats.nodes),
            ..self.config
        };
        let refiners: [&dyn Refiner; 1] = [graph];
        let raw = canonical_search(n, &refiners, config)?;
        Ok(canon_from_search(
            &mut self.stats,
            &mut self.structure,
            raw,
            view.ids,
            started,
        ))
    }
}

/// The part of `pieces` after its children are known: sort them by code,
/// concatenate, and add the wreath products of isomorphic children.
/// Record a finished generic search of a piece and return its canonical
/// data in the coordinates `ids`.
pub(crate) fn canon_from_search(
    stats: &mut SearchStats,
    structure: &mut StructureStats,
    raw: RawSearchResult,
    ids: &[u32],
    started: Instant,
) -> Canon {
    let n = ids.len();
    structure.generic_ns += started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
    structure.generic_searches += 1;
    structure.generic_vertices += n as u64;
    structure.largest_generic_search = structure.largest_generic_search.max(n);
    let s = &raw.stats;
    stats.nodes += s.nodes;
    stats.leaves += s.leaves;
    stats.refinement_splits += s.refinement_splits;
    stats.orbit_pruned += s.orbit_pruned;
    stats.trace_pruned += s.trace_pruned;
    stats.orbit_updates += s.orbit_updates;
    stats.prefix_closure_products += s.prefix_closure_products;
    stats.rejected_leaves += s.rejected_leaves;
    stats.refinement_calls += s.refinement_calls;
    stats.touched_cells += s.touched_cells;
    stats.coset_returns += s.coset_returns;
    stats.splitter_visits += s.splitter_visits;
    stats.peak_memory_bytes = stats.peak_memory_bytes.max(s.peak_memory_bytes);
    let mut code = Vec::with_capacity(raw.canonical_code.len() + 1);
    code.push(TAG_SEARCH);
    code.extend_from_slice(&raw.canonical_code);
    Canon {
        order: raw
            .canonical_order
            .iter()
            .map(|&v| ids[v as usize])
            .collect(),
        code,
        // Generators found below the reference node of depth d fix the
        // first d reference points, which usually makes them strong.
        base: raw.rbase.points.iter().map(|&v| ids[v as usize]).collect(),
        generators: raw
            .generators
            .iter()
            .map(|p| {
                p.images()
                    .iter()
                    .enumerate()
                    .filter(|&(v, &image)| v != image as usize)
                    .map(|(v, &image)| (ids[v], ids[image as usize]))
                    .collect()
            })
            .collect(),
        group_order: raw.order.expect("canonical search reports its order"),
    }
}

pub(crate) fn assemble(
    structure: &mut StructureStats,
    mut children: Vec<Canon>,
    tag: u64,
    n: usize,
) -> Result<Canon> {
    let count = children.len();
    let mut sorted: Vec<usize> = (0..count).collect();
    sorted.sort_by(|&a, &b| children[a].code.cmp(&children[b].code));
    let mut order = Vec::with_capacity(n);
    let mut code = vec![tag, count as u64];
    let mut base = Vec::new();
    let mut generators = Vec::new();
    let mut group_order = GroupOrder::one();
    let mut start = 0;
    while start < count {
        checkpoint()?;
        let mut end = start + 1;
        while end < count && children[sorted[end]].code == children[sorted[start]].code {
            end += 1;
        }
        // Strong generators for the base "copy after copy": once the
        // copies before copy i are fixed pointwise, what remains is
        // Aut(copy i) and the wreath product of the later copies. The
        // swaps of later adjacent copies carry the first base point of
        // copy i through all of them, and copy i's own strong generators
        // serve its remaining base points.
        for i in start..end {
            let child = &mut children[sorted[i]];
            if child.base.is_empty() && i + 1 < end {
                // A rigid copy still has to witness its swap.
                child.base.push(child.order[0]);
            }
            base.append(&mut child.base);
            generators.append(&mut child.generators);
            let child = &children[sorted[i]];
            order.extend_from_slice(&child.order);
            code.push(child.code.len() as u64);
            code.extend_from_slice(&child.code);
            group_order.multiply_order(&child.group_order);
            if i + 1 < end {
                // Equal codes: the position-wise map is an isomorphism.
                let next = &children[sorted[i + 1]];
                let mut swap = Vec::with_capacity(2 * child.order.len());
                for (&a, &b) in child.order.iter().zip(&next.order) {
                    swap.push((a, b));
                    swap.push((b, a));
                }
                generators.push(swap);
            }
        }
        multiply_factorial(&mut group_order, end - start);
        structure.isomorphic_copies += (end - start - 1) as u64;
        start = end;
    }
    Ok(Canon {
        order,
        code,
        base,
        generators,
        group_order,
    })
}

/// Lift the canonical data of a prime quotient `inner`, whose vertex `c` is
/// the module with canonical data `children[c]`: modules in quotient order,
/// quotient generators lifted module by module, and the base described
/// below. `code` holds the node's own prefix; the quotient's code is
/// appended.
pub(crate) fn substitute(inner: Canon, mut children: Vec<Canon>, mut code: Vec<u64>) -> Canon {
    let n = children.iter().map(|c| c.order.len()).sum();
    let k = children.len();
    code.extend_from_slice(&inner.code);
    let mut order = Vec::with_capacity(n);
    for &c in &inner.order {
        order.extend_from_slice(&children[c as usize].order);
    }
    let mut group_order = inner.group_order;
    let mut generators = Vec::new();
    for moves in &inner.generators {
        let mut lifted = Vec::new();
        for &(a, b) in moves {
            let (from, to) = (&children[a as usize].order, &children[b as usize].order);
            lifted.extend(from.iter().copied().zip(to.iter().copied()));
        }
        generators.push(lifted);
    }
    // Base: for each quotient base module c a first point p_c (its own
    // first base point, or any vertex if Aut(M_c) is trivial), then the
    // remaining base points of every module. Fixing p_c forces the
    // quotient part to fix c (a lift that moves c moves all of M_c), and
    // a lift fixing c is the identity on M_c; so the stabilizers are
    // products as in the twin case and the generators are strong.
    let mut in_quotient_base = vec![false; k];
    let mut base = Vec::new();
    for &c in &inner.base {
        in_quotient_base[c as usize] = true;
        let child = &children[c as usize];
        base.push(child.base.first().copied().unwrap_or(child.order[0]));
    }
    for (c, child) in children.iter_mut().enumerate() {
        group_order.multiply_order(&child.group_order);
        let skip = usize::from(in_quotient_base[c] && !child.base.is_empty());
        base.extend_from_slice(&child.base[skip..]);
        generators.append(&mut child.generators);
    }
    Canon {
        order,
        code,
        base,
        generators,
        group_order,
    }
}

/// Lift the canonical data of a twin quotient to the piece: classes in
/// quotient order, generators lifted class by class plus adjacent
/// transpositions inside classes, and the base described below. `code`
/// already holds the node's own prefix; the quotient's code is appended.
pub(crate) fn lift_twins(
    inner: Canon,
    members: &[Vec<u32>],
    ids: &[u32],
    mut code: Vec<u64>,
) -> Canon {
    let n: usize = members.iter().map(Vec::len).sum();
    let k = members.len();
    let mut order = Vec::with_capacity(n);
    for &c in &inner.order {
        order.extend(members[c as usize].iter().map(|&v| ids[v as usize]));
    }
    code.extend_from_slice(&inner.code);
    let mut group_order = inner.group_order;
    let mut generators = Vec::with_capacity(inner.generators.len() + n - k);
    // Lift a quotient automorphism class by class. Equal quotient colours
    // mean equal size, kind and vertex colour, so any bijection works.
    for moves in &inner.generators {
        let mut lifted = Vec::new();
        for &(a, b) in moves {
            let (from, to) = (&members[a as usize], &members[b as usize]);
            lifted.extend(
                from.iter()
                    .zip(to)
                    .map(|(&x, &y)| (ids[x as usize], ids[y as usize])),
            );
        }
        generators.push(lifted);
    }
    // The group is N x| L with N the product of the Sym(T_c) and L the
    // lifts, which act on first members exactly as Aut(Q) acts on classes.
    // Base: the first members of the quotient's base classes, then the
    // remaining members of every class (all but one). An element fixing a
    // first member f_c is n*l with l fixing c, so lifted strong generators
    // of Aut(Q) and adjacent transpositions are strong for this base.
    let mut in_quotient_base = vec![false; k];
    let mut base = Vec::with_capacity(inner.base.len() + n - k);
    for &c in &inner.base {
        in_quotient_base[c as usize] = true;
        base.push(ids[members[c as usize][0] as usize]);
    }
    for (c, list) in members.iter().enumerate() {
        multiply_factorial(&mut group_order, list.len());
        let skip = usize::from(in_quotient_base[c]);
        if list.len() > 1 {
            base.extend(list[skip..list.len() - 1].iter().map(|&v| ids[v as usize]));
        }
        for pair in list.windows(2) {
            let (x, y) = (ids[pair[0] as usize], ids[pair[1] as usize]);
            generators.push(vec![(x, y), (y, x)]);
        }
    }
    Canon {
        order,
        code,
        base,
        generators,
        group_order,
    }
}

impl Graph {
    /// The full automorphism group and a canonical form, computed from the
    /// structure of the graph wherever possible.
    ///
    /// Connected components, components of the complement and twin classes
    /// are split off recursively; the generic search of [`Graph::analyze`]
    /// runs only on pieces that none of these rules decomposes, and a graph
    /// without such structure is searched whole after `O(n + m)` recognition.
    ///
    /// The returned group equals `analyze(..).automorphisms` as a group. Each
    /// generator is checked to be an automorphism, and the BSGS is certified
    /// by the order from the product formula; a mismatch is an error. The
    /// canonical code follows [`STRUCTURAL_CANONICAL_CODE_VERSION`], not
    /// `CANONICAL_CODE_VERSION`: two graphs are isomorphic iff their
    /// structural codes are equal, and then
    /// `a.canonical_label.compose(&b.canonical_label.inverse())` is an
    /// isomorphism, but structural and search codes are not comparable.
    ///
    /// `config.node_limit` bounds the total over all generic searches.
    pub fn analyze_structural(&self, config: SearchConfig) -> Result<StructuralGraphResult> {
        let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
        let n = self.degree();
        let ids: Vec<u32> = (0..n as u32).collect();
        let mut engine = Engine {
            config,
            stats: SearchStats::default(),
            structure: StructureStats::default(),
        };
        let canon = engine.canon(
            View {
                colors: &self.colors,
                offsets: &self.adjacency.offsets,
                neighbors: &self.adjacency.neighbors,
                ids: &ids,
            },
            self,
        )?;
        let group_started = Instant::now();
        let mut images = ids;
        let mut generators = Vec::with_capacity(canon.generators.len());
        // For a long row, `mark[w] == stamp` iff `w` is a neighbour of the
        // current target: one pass over each row instead of a binary search
        // per neighbour. Short rows keep the search (no array to allocate).
        const MARK_DEGREE: usize = 16;
        let mut mark: Vec<u32> = Vec::new();
        let mut stamp = 0u32;
        for moves in &canon.generators {
            checkpoint()?;
            for &(from, to) in moves {
                images[from as usize] = to;
            }
            // Only edges at moved vertices can change. Equal degrees turn the
            // injective map of each neighbourhood into a bijection.
            let automorphism = moves.iter().all(|&(from, to)| {
                if self.colors[from as usize] != self.colors[to as usize]
                    || self.adjacency.row(from).len() != self.adjacency.row(to).len()
                {
                    return false;
                }
                if self.adjacency.row(to).len() < MARK_DEGREE {
                    return self
                        .adjacency
                        .row(from)
                        .iter()
                        .all(|&w| self.adjacency.adjacent(to, images[w as usize]));
                }
                if mark.is_empty() {
                    mark = vec![0; n];
                }
                stamp = stamp.wrapping_add(1);
                if stamp == 0 {
                    mark.fill(0);
                    stamp = 1;
                }
                for &w in self.adjacency.row(to) {
                    mark[w as usize] = stamp;
                }
                self.adjacency
                    .row(from)
                    .iter()
                    .all(|&w| mark[images[w as usize] as usize] == stamp)
            });
            // `Permutation::new` rejects anything that is not a bijection.
            let permutation = Permutation::new(images.clone());
            for &(from, _) in moves {
                images[from as usize] = from;
            }
            match permutation {
                Ok(p) if automorphism => generators.push(p),
                _ => {
                    return Err(Error::Verification(
                        "structural generator is not an automorphism".into(),
                    ));
                }
            }
        }
        // The order is the product formula of the decomposition.
        let automorphisms = PermutationGroup::with_base_and_exact_order_from(
            n,
            generators,
            &canon.base,
            Some(&canon.group_order),
            OrderCertificate::Trusted,
        )?;
        let mut label = images;
        for (position, &v) in canon.order.iter().enumerate() {
            label[v as usize] = position as u32;
        }
        let canonical_label = Permutation::new(label)?;
        let mut canonical_code = Vec::new();
        self.certificate(&canon.order, &mut canonical_code);
        checkpoint()?;
        let mut stats = engine.stats;
        let mut structure = engine.structure;
        stats.group_rebuilds = 1;
        stats.peak_memory_bytes = stats
            .peak_memory_bytes
            .max(self.storage_bytes_lower_bound() + automorphisms.storage_bytes_lower_bound());
        stats.elapsed_ns = scope.elapsed_ns();
        structure.group_ns = group_started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
        structure.recognition_ns = stats
            .elapsed_ns
            .saturating_sub(structure.generic_ns + structure.group_ns);
        Ok(StructuralGraphResult {
            automorphisms,
            canonical_label,
            canonical_code,
            stats,
            structure,
        })
    }
}
