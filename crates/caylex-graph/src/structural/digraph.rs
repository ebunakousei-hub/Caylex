//! Structural analysis of vertex- and arc-coloured digraphs.
//!
//! The rules of the undirected module, restated for [`ColoredDigraph`]:
//!
//! 1. **Union.** Automorphisms permute the weakly connected components and
//!    map each to an isomorphic one: `Aut = prod_j Aut(C_j) wr Sym(m_j)`.
//! 2. **Twins.** `u ~ v` when they have the same colour and loop colours,
//!    every third vertex `w` has the same arc colours to (and from) `u` as to
//!    (and from) `v`, and the colours on `u -> v` equal those on `v -> u`.
//!    Then the transposition `(u v)` is an automorphism. The relation is an
//!    equivalence (for `u ~ v ~ w` the colours `u -> w` equal `u -> v` and
//!    `v -> w`), all arcs inside a class carry one symmetric colour set `T`,
//!    and arcs between two classes are uniform. Contracting classes gives a
//!    quotient coloured by (colour, loops, size, `T`), with
//!    `1 -> prod Sym(class) -> Aut -> Aut(Q) -> 1` split as before.
//! 3. **Modules** (0.6.6). Otherwise the maximal strong modules of the
//!    piece, for the labels (colours `u -> v`, colours `v -> u`) of its
//!    vertex pairs, are found by partition refinement (see
//!    `digraph_modules`). The root is
//!    * *complete* with a symmetric label `L`: the children are pairwise
//!      joined by `L`, and `Aut = prod_j Aut(C_j) wr Sym(m_j)` as for a
//!      union (this generalises the join of graphs);
//!    * *linear* with a label `r` unequal to its reverse: the children are
//!      ordered, every earlier one joined to every later one by `r`, so an
//!      automorphism fixes each child and `Aut = prod Aut(C_i)`;
//!    * *prime*: the children are recursed into and the quotient, coloured
//!      by their codes, is searched, with `Aut = (prod Aut(M_i)) x| Aut(Q)`
//!      as for undirected graphs.
//! 4. Otherwise the generic canonical search runs on the piece.
//!
//! Before these, chains of *universal* vertices (one label towards every
//! other vertex) are peeled iteratively (version 5, see `Engine::peel`):
//! the nodes are those the rules above build, without copying the rest of
//! the piece at every level.
//!
//! The rules are applied along an explicit work stack rather than by
//! recursion (version 6), so nesting has no depth bound.
//!
//! Codes are built by the shared [`super::assemble`] and
//! [`super::lift_twins`] and follow `STRUCTURAL_CANONICAL_CODE_VERSION`;
//! they are comparable only with codes of coloured digraphs.
use super::{
    Canon, StructuralGraphResult, StructureStats, TAG_COMPLETE, TAG_LINEAR, TAG_MODULES, TAG_TWINS,
    TAG_UNION, TAG_VERTEX, assemble, canon_from_search, lift_twins, substitute,
};
use crate::{ColoredDigraph, SearchConfig, SearchStats};
use caylex_backtrack::{Refiner, Side, canonical_search};
use caylex_bsgs::{OrderCertificate, PermutationGroup};
use caylex_core::{Error, GroupOrder, Result, resources::checkpoint};
use caylex_permutation::Permutation;
use std::time::Instant;

#[path = "digraph_modules.rs"]
mod modules;
use modules::{LevelKind, Root};

/// Arcs of each vertex without loops, sorted by `(neighbour, colour)`, and
/// the sorted loop colours.
struct Adjacency {
    out: Vec<Vec<(u32, u32)>>,
    inn: Vec<Vec<(u32, u32)>>,
    loops: Vec<Vec<u32>>,
}
impl Adjacency {
    fn of(g: &ColoredDigraph) -> Self {
        let n = g.degree();
        let mut out = Vec::with_capacity(n);
        let mut inn = Vec::with_capacity(n);
        let mut loops = Vec::with_capacity(n);
        for v in 0..n {
            let (targets, colors) = g.out_row(v);
            let mut row: Vec<(u32, u32)> = Vec::with_capacity(targets.len());
            let mut own = vec![];
            for (&w, &c) in targets.iter().zip(colors) {
                if w as usize == v {
                    own.push(c);
                } else {
                    row.push((w, c));
                }
            }
            row.sort_unstable();
            own.sort_unstable();
            out.push(row);
            loops.push(own);
            let (sources, colors) = g.in_row(v);
            let mut row: Vec<(u32, u32)> = sources
                .iter()
                .zip(colors)
                .filter(|&(&w, _)| w as usize != v)
                .map(|(&w, &c)| (w, c))
                .collect();
            row.sort_unstable();
            inn.push(row);
        }
        Self { out, inn, loops }
    }
    /// The adjacency of `n` vertices without loops from arcs sorted by
    /// `(tail, head, colour)` with `tail != head`.
    fn from_sorted_arcs(n: usize, arcs: &[(u32, u32, u32)]) -> Self {
        let mut out = vec![Vec::new(); n];
        let mut inn = vec![Vec::new(); n];
        // Tails arrive in increasing order, so every incoming row is sorted.
        for &(a, b, c) in arcs {
            out[a as usize].push((b, c));
            inn[b as usize].push((a, c));
        }
        Self {
            out,
            inn,
            loops: vec![Vec::new(); n],
        }
    }
    /// The coloured digraph with these arcs (for the generic search).
    fn digraph(&self, colors: &[u32]) -> Result<ColoredDigraph> {
        let mut arcs = Vec::with_capacity(self.out.iter().map(Vec::len).sum());
        for (v, (row, own)) in self.out.iter().zip(&self.loops).enumerate() {
            let v = v as u32;
            arcs.extend(own.iter().map(|&c| (v, v, c)));
            arcs.extend(row.iter().map(|&(w, c)| (v, w, c)));
        }
        ColoredDigraph::new(colors.to_vec(), &arcs)
    }
    /// Colours of the arcs `u -> v` (sorted).
    fn between(&self, u: usize, v: u32) -> Vec<u32> {
        self.arcs_to(u, v).iter().map(|&(_, c)| c).collect()
    }
    /// The entries `(v, colour)` of the arcs `u -> v` in the row of `u`.
    fn arcs_to(&self, u: usize, v: u32) -> &[(u32, u32)] {
        let row = &self.out[u];
        let start = row.partition_point(|&(w, _)| w < v);
        let end = start + row[start..].partition_point(|&(w, _)| w == v);
        &row[start..end]
    }
}

/// A piece of the input: vertex colours and arcs, and the input digraph
/// itself when the piece is the whole of it (the generic search then runs
/// on that digraph without building a copy).
struct Piece<'g> {
    colors: Vec<u32>,
    adj: Adjacency,
    whole: Option<&'g ColoredDigraph>,
}
impl Piece<'_> {
    fn n(&self) -> usize {
        self.colors.len()
    }
}

fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
/// Hash of one arc end: neighbour, colour and direction.
fn arc_hash(w: u32, c: u32, incoming: bool) -> u64 {
    mix64((u64::from(w) << 32 | u64::from(c)) ^ if incoming { 0x5555_5555_5555_5555 } else { 0 })
}

/// `row` without the entries whose neighbour is `skip`.
fn without(row: &[(u32, u32)], skip: u32) -> impl Iterator<Item = &(u32, u32)> {
    row.iter().filter(move |&&(w, _)| w != skip)
}

fn find(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[x as usize] != x {
        parent[x as usize] = parent[parent[x as usize] as usize];
        x = parent[x as usize];
    }
    x
}

/// Twin classes as member lists (each sorted, classes ordered by smallest
/// member), or `None` if every class is a single vertex. Hashes only select
/// candidates; every merge is decided by comparing the actual arcs.
fn twin_classes(colors: &[u32], adj: &Adjacency) -> Result<Option<Vec<Vec<u32>>>> {
    let n = colors.len();
    let open: Vec<u64> = (0..n)
        .map(|v| {
            adj.out[v]
                .iter()
                .map(|&(w, c)| arc_hash(w, c, false))
                .chain(adj.inn[v].iter().map(|&(w, c)| arc_hash(w, c, true)))
                .fold(0u64, u64::wrapping_add)
        })
        .collect();
    let same_vertex = |u: usize, v: usize| colors[u] == colors[v] && adj.loops[u] == adj.loops[v];
    let mut parent: Vec<u32> = (0..n as u32).collect();
    let mut found = false;
    // Twins with no arc between them have identical arc lists.
    let mut keys: Vec<(u32, usize, usize, u64, u32)> = (0..n)
        .map(|v| {
            (
                colors[v],
                adj.out[v].len(),
                adj.inn[v].len(),
                open[v],
                v as u32,
            )
        })
        .collect();
    keys.sort_unstable();
    let mut leaders: Vec<u32> = Vec::new();
    let mut start = 0;
    while start < n {
        let mut end = start + 1;
        while end < n
            && (keys[end].0, keys[end].1, keys[end].2, keys[end].3)
                == (keys[start].0, keys[start].1, keys[start].2, keys[start].3)
        {
            end += 1;
        }
        if end - start > 1 {
            leaders.clear();
            for &(_, _, _, _, v) in &keys[start..end] {
                let twin = leaders.iter().copied().find(|&u| {
                    same_vertex(u as usize, v as usize)
                        && adj.out[u as usize] == adj.out[v as usize]
                        && adj.inn[u as usize] == adj.inn[v as usize]
                });
                if let Some(u) = twin {
                    let (a, b) = (find(&mut parent, u), find(&mut parent, v));
                    parent[a.max(b) as usize] = a.min(b);
                    found = true;
                } else {
                    leaders.push(v);
                }
            }
        }
        start = end;
    }
    // Adjacent twins: test each arc u -> v with equal colours both ways.
    for u in 0..n {
        checkpoint()?;
        let row = &adj.out[u];
        let mut i = 0;
        while i < row.len() {
            let v = row[i].0;
            let mut j = i;
            while j < row.len() && row[j].0 == v {
                j += 1;
            }
            let (vu, uv) = (v as usize, u as u32);
            if (u as u32) < v && same_vertex(u, vu) {
                let forward = &row[i..j];
                let backward = adj.arcs_to(vu, uv);
                if backward.len() == forward.len()
                    && backward.iter().zip(forward).all(|(a, b)| a.1 == b.1)
                {
                    // Removing the arcs between u and v from both sides must
                    // leave equal hashes, then equal lists.
                    let strip = |x: u32| -> u64 {
                        forward
                            .iter()
                            .map(|&(_, c)| arc_hash(x, c, false).wrapping_add(arc_hash(x, c, true)))
                            .fold(0u64, u64::wrapping_add)
                    };
                    if open[u].wrapping_sub(strip(v)) == open[vu].wrapping_sub(strip(uv))
                        && without(&adj.out[u], v).eq(without(&adj.out[vu], uv))
                        && without(&adj.inn[u], v).eq(without(&adj.inn[vu], uv))
                    {
                        let (a, b) = (find(&mut parent, uv), find(&mut parent, v));
                        parent[a.max(b) as usize] = a.min(b);
                        found = true;
                    }
                }
            }
            i = j;
        }
    }
    if !found {
        return Ok(None);
    }
    let mut index = vec![u32::MAX; n];
    let mut classes: Vec<Vec<u32>> = Vec::new();
    for v in 0..n as u32 {
        let root = find(&mut parent, v);
        if index[root as usize] == u32::MAX {
            index[root as usize] = classes.len() as u32;
            classes.push(vec![]);
        }
        classes[index[root as usize] as usize].push(v);
    }
    Ok(Some(classes))
}

/// A node whose children are on the work stack, with what it needs to
/// combine their canonical data once all of them are done.
enum Pending<'g> {
    /// Rule 1: `count` weak components of a piece of `n` vertices.
    Union { n: usize, count: usize },
    /// A complete root; `prefix` replaces the tag of the assembled code.
    Complete {
        prefix: Vec<u64>,
        n: usize,
        count: usize,
    },
    /// A linear root; `code` is the node's prefix.
    Linear {
        code: Vec<u64>,
        n: usize,
        count: usize,
    },
    /// A prime root: `k` module children, then the quotient with these arcs
    /// between modules is searched.
    Prime { arcs: Arcs, k: usize },
    /// Rule 2: the one child is the quotient. `code` is the node's prefix.
    Twins {
        members: Vec<Vec<u32>>,
        ids: Vec<u32>,
        code: Vec<u64>,
    },
    /// Peeled segments of `piece`, with the rest of the piece as their
    /// child if it is nonempty.
    Peel {
        piece: Box<Piece<'g>>,
        ids: Vec<u32>,
        plan: Box<Peeled>,
        has_rest: bool,
    },
}

/// What [`Engine::peel`] removed: the labels of the piece, its steps, and
/// the segments of steps that form the peeled nodes.
struct Peeled {
    labels: modules::Labels,
    levels: Vec<modules::Level>,
    segments: Vec<(usize, usize)>,
}

/// An induced piece with the ids of its vertices.
type Induced = (Piece<'static>, Vec<u32>);

/// Coloured arcs `(tail, head, colour)`.
type Arcs = Vec<(u32, u32, u32)>;

enum Task<'g> {
    /// Decompose a piece: its canonical data is pushed on the result stack,
    /// directly or by the `Combine` task this pushes above its children.
    Analyse {
        piece: Piece<'g>,
        ids: Vec<u32>,
        known_connected: bool,
    },
    /// Pop the canonical data of the node's children and push the node's.
    Combine(Pending<'g>),
}

struct Engine {
    config: SearchConfig,
    stats: SearchStats,
    structure: StructureStats,
    /// Peel chains of universal vertices iteratively (off only in tests,
    /// to compare with the plain rules).
    peel: bool,
}
impl Engine {
    fn vertex(piece: &Piece<'_>, v: usize, id: u32) -> Canon {
        let loops = &piece.adj.loops[v];
        let mut code = vec![TAG_VERTEX, u64::from(piece.colors[v]), loops.len() as u64];
        code.extend(loops.iter().map(|&c| u64::from(c)));
        Canon {
            order: vec![id],
            code,
            base: vec![],
            generators: vec![],
            group_order: GroupOrder::one(),
        }
    }

    /// Canonical data of the whole digraph `piece`.
    ///
    /// The decomposition tree is walked depth first with an explicit work
    /// stack, children in order, so its depth costs heap and not call
    /// stack: nesting is unbounded. The pieces, their order and the generic
    /// searches (and so the shared node budget) are those of a recursion.
    fn canon(&mut self, piece: Piece<'_>, ids: Vec<u32>) -> Result<Canon> {
        let mut tasks = vec![Task::Analyse {
            piece,
            ids,
            known_connected: false,
        }];
        let mut done: Vec<Canon> = Vec::new();
        while let Some(task) = tasks.pop() {
            let canon = match task {
                Task::Analyse {
                    piece,
                    ids,
                    known_connected,
                } => match self.analyse(piece, ids, known_connected, &mut tasks)? {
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
    fn expand<'g>(
        tasks: &mut Vec<Task<'g>>,
        pending: Pending<'g>,
        children: Vec<Induced>,
        known_connected: bool,
    ) {
        tasks.push(Task::Combine(pending));
        tasks.extend(
            children
                .into_iter()
                .rev()
                .map(|(piece, ids)| Task::Analyse {
                    piece,
                    ids,
                    known_connected,
                }),
        );
    }

    /// The rules for one piece. Returns its canonical data when no rule
    /// leaves children to analyse; otherwise pushes the node on `tasks`.
    fn analyse<'g>(
        &mut self,
        piece: Piece<'g>,
        ids: Vec<u32>,
        known_connected: bool,
        tasks: &mut Vec<Task<'g>>,
    ) -> Result<Option<Canon>> {
        checkpoint()?;
        let n = piece.n();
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
            return Ok(Some(Self::vertex(&piece, 0, ids[0])));
        }
        if self.peel {
            if let Some((plan, rest)) = self.peel(&piece, &ids)? {
                let has_rest = rest.0.n() > 0;
                let pending = Pending::Peel {
                    piece: Box::new(piece),
                    ids,
                    plan: Box::new(plan),
                    has_rest,
                };
                let children = if has_rest { vec![rest] } else { vec![] };
                Self::expand(tasks, pending, children, false);
                return Ok(None);
            }
        }
        if !known_connected {
            let (count, label) = weak_components(&piece.adj);
            if count > 1 {
                self.structure.union_nodes += 1;
                let parts = induced(&piece, &label, count, &ids);
                drop(piece);
                Self::expand(tasks, Pending::Union { n, count }, parts, false);
                return Ok(None);
            }
        }
        if let Some(classes) = twin_classes(&piece.colors, &piece.adj)? {
            let (code, quotient) = self.twins(&piece, &classes)?;
            drop(piece);
            let pending = Pending::Twins {
                members: classes,
                ids,
                code,
            };
            // Contracting classes keeps the digraph weakly connected.
            Self::expand(tasks, pending, vec![quotient], true);
            return Ok(None);
        }
        match modules::decompose(&piece.adj, &piece.colors)? {
            Some((labels, Root::Prime(found))) => {
                drop(labels);
                let (arcs, parts) = self.prime(piece, &ids, &found)?;
                let pending = Pending::Prime {
                    arcs,
                    k: found.len(),
                };
                Self::expand(tasks, pending, parts, false);
            }
            Some((labels, Root::Complete { label, parts })) => {
                let mut prefix = vec![TAG_COMPLETE];
                push_label(&mut prefix, labels.encoding(label));
                drop(labels);
                self.structure.join_nodes += 1;
                let count = parts.len();
                let parts = split(piece, &ids, &parts);
                Self::expand(tasks, Pending::Complete { prefix, n, count }, parts, false);
            }
            Some((labels, Root::Linear { label, parts })) => {
                let mut code = vec![TAG_LINEAR];
                push_label(&mut code, labels.encoding(label));
                drop(labels);
                self.structure.linear_nodes += 1;
                let count = parts.len();
                let parts = split(piece, &ids, &parts);
                Self::expand(tasks, Pending::Linear { code, n, count }, parts, false);
            }
            None => return self.search(&piece, &ids).map(Some),
        }
        Ok(None)
    }

    /// The canonical data of a node from that of its children, which are
    /// the top entries of `done` (the first child lowest).
    fn combine(&mut self, pending: Pending<'_>, done: &mut Vec<Canon>) -> Result<Canon> {
        match pending {
            Pending::Union { n, count } => {
                let children = done.split_off(done.len() - count);
                assemble(&mut self.structure, children, TAG_UNION, n)
            }
            Pending::Complete { prefix, n, count } => {
                let children = done.split_off(done.len() - count);
                let mut canon = assemble(&mut self.structure, children, TAG_COMPLETE, n)?;
                canon.code.splice(..1, prefix);
                Ok(canon)
            }
            Pending::Linear { code, n, count } => {
                let children = done.split_off(done.len() - count);
                Ok(linear(children, code, n))
            }
            Pending::Prime { arcs, k } => {
                let children = done.split_off(done.len() - k);
                self.quotient(arcs, children)
            }
            Pending::Twins { members, ids, code } => {
                let inner = done.pop().expect("the quotient is analysed");
                Ok(lift_twins(inner, &members, &ids, code))
            }
            Pending::Peel {
                piece,
                ids,
                plan,
                has_rest,
            } => {
                let current = if has_rest {
                    Some(done.pop().expect("the rest is analysed"))
                } else {
                    None
                };
                self.unpeel(&piece, &ids, &plan, current)
            }
        }
    }

    /// Rule 0: chains of universal vertices, removed without copying the
    /// rest at every level.
    ///
    /// A vertex is *universal* in a piece when its label towards every
    /// other vertex is one label `L` (`digraph_modules::universal_levels`
    /// lists the steps `D_0, D_1, …` and the pieces `P_0 ⊃ P_1 ⊃ …` they
    /// leave, the last one `P_k` without universal vertices). On `P_i` the
    /// rules build a union node (`L` empty), a complete node (`L`
    /// symmetric) or a linear node (`L` and its reverse; consecutive steps
    /// with the same pair form one node) whose children are the removed
    /// vertices and `P_{i+1}`, provided `P_{i+1}` is one child and the rules
    /// before the modules do not apply:
    ///
    /// * `P_{i+1}` is one child when the next step exists (with a label
    ///   other than `L`, which it always has, and, for a linear node, other
    ///   than `L` and its reverse, which ends the node): its universal
    ///   vertex joins all of `P_{i+1}` by a label the node does not split
    ///   on. So the last node is never peeled; the plain rules build it.
    /// * Twins of `P_i` are twins inside one `D_j` (`j >= i`; for union and
    ///   complete steps, two removed vertices with one colour and one set of
    ///   loop colours) or twins of `P_k`: removed vertices see all later
    ///   vertices alike, and a twin of a universal vertex is universal.
    /// * Colour refinement of `P_i` restricted to `P_{i+1}` is that of
    ///   `P_{i+1}` (a universal vertex adds the same arc to every vertex),
    ///   and a universal vertex is split off in the first round (a vertex
    ///   with its arc colours towards all others is universal too). So it
    ///   is discrete on `P_i` exactly when it is on `P_k` and no `D_j`
    ///   (`j >= i`) holds twins.
    /// * The underlying graph of a piece with a universal vertex and three
    ///   or more vertices is neither a long cycle nor a tree without two
    ///   leaves of one label at a vertex (a star has them).
    ///
    /// Peeling stops at the first step where a rule before the modules
    /// would apply; the plain rules continue from that piece, which is
    /// returned (empty when every vertex is peeled) with the labels, the
    /// steps and the peeled segments. The nodes, their children and their
    /// assembly ([`Engine::unpeel`]) are those of the plain rules, so the
    /// code is theirs. Returns `None` when nothing is peeled.
    fn peel(&mut self, piece: &Piece<'_>, ids: &[u32]) -> Result<Option<(Peeled, Induced)>> {
        let Some((labels, levels, alive)) = modules::universal_levels(&piece.adj)? else {
            return Ok(None);
        };
        // Segments: one step each, except runs of linear steps on one pair.
        let pair = |level: &modules::Level| {
            let k = level.removed[0].1;
            let r = labels.reverse(k);
            (k.min(r), k.max(r))
        };
        let mut segments: Vec<(usize, usize)> = Vec::new();
        let mut i = 0;
        while i < levels.len() {
            let mut j = i + 1;
            if levels[i].kind == LevelKind::Linear {
                while j < levels.len()
                    && levels[j].kind == LevelKind::Linear
                    && pair(&levels[j]) == pair(&levels[i])
                {
                    j += 1;
                }
            }
            segments.push((i, j));
            i = j;
        }
        // Twins and colour refinement of the final piece P_k.
        let final_label: Vec<u32> = alive.iter().map(|&a| u32::from(!a)).collect();
        let (last_piece, last_ids) = induced(piece, &final_label, 1, ids)
            .pop()
            .expect("one part");
        drop(final_label);
        let (final_twins, final_discrete) = if last_piece.n() <= 1 {
            (false, true)
        } else {
            (
                twin_classes(&last_piece.colors, &last_piece.adj)?.is_some(),
                modules::refinement_is_discrete(&last_piece.adj, &last_piece.colors)?,
            )
        };
        // twins_below[i]: some D_j (j >= i) or P_k holds twins.
        let mut twins_below = vec![final_twins; levels.len() + 1];
        for (i, level) in levels.iter().enumerate().rev() {
            let mut kinds: Vec<(u32, &[u32])> = level
                .removed
                .iter()
                .map(|&(v, _)| {
                    (
                        piece.colors[v as usize],
                        piece.adj.loops[v as usize].as_slice(),
                    )
                })
                .collect();
            kinds.sort_unstable();
            let twins = level.kind != LevelKind::Linear && kinds.windows(2).any(|w| w[0] == w[1]);
            twins_below[i] = twins || twins_below[i + 1];
        }
        let mut peeled = 0;
        while peeled < segments.len() {
            let level = &levels[segments[peeled].0];
            if level.kind != LevelKind::Union && (final_discrete || twins_below[segments[peeled].0])
            {
                break;
            }
            // The last segment has no next step to make P_k one child: test
            // it on P_k. A piece of two vertices that is not a union goes to
            // the generic search (its underlying graph is a tree).
            if peeled + 1 == segments.len()
                && !((level.kind == LevelKind::Union || level.size >= 3)
                    && modules::single_child(&labels, &alive, level.kind, level.removed[0].1))
            {
                break;
            }
            peeled += 1;
        }
        if peeled == 0 {
            return Ok(None);
        }
        // The plain rules continue on the piece left before the first
        // segment that is not peeled (P_k when all are).
        let rest = if peeled == segments.len() {
            (last_piece, last_ids)
        } else {
            drop(last_piece);
            let mut label = vec![0u32; piece.n()];
            for level in &levels[..segments[peeled].0] {
                for &(v, _) in &level.removed {
                    label[v as usize] = 1;
                }
            }
            induced(piece, &label, 1, ids).pop().expect("one part")
        };
        segments.truncate(peeled);
        Ok(Some((
            Peeled {
                labels,
                levels,
                segments,
            },
            rest,
        )))
    }

    /// Assemble the nodes of the peeled `segments` from the innermost
    /// outwards, starting from the canonical data of the rest of the piece.
    fn unpeel(
        &mut self,
        piece: &Piece<'_>,
        ids: &[u32],
        plan: &Peeled,
        mut current: Option<Canon>,
    ) -> Result<Canon> {
        let (labels, levels) = (&plan.labels, &plan.levels);
        for &(start, end) in plan.segments.iter().rev() {
            checkpoint()?;
            let level = &levels[start];
            let size = level.size;
            let single = |v: u32| Self::vertex(piece, v as usize, ids[v as usize]);
            current = Some(match level.kind {
                LevelKind::Union => {
                    self.structure.union_nodes += 1;
                    let mut children: Vec<Canon> =
                        level.removed.iter().map(|&(v, _)| single(v)).collect();
                    children.extend(current.take());
                    assemble(&mut self.structure, children, TAG_UNION, size)?
                }
                LevelKind::Complete => {
                    self.structure.join_nodes += 1;
                    let mut prefix = vec![TAG_COMPLETE];
                    push_label(&mut prefix, labels.encoding(level.removed[0].1));
                    let mut children: Vec<Canon> =
                        level.removed.iter().map(|&(v, _)| single(v)).collect();
                    children.extend(current.take());
                    let mut canon = assemble(&mut self.structure, children, TAG_COMPLETE, size)?;
                    canon.code.splice(..1, prefix);
                    canon
                }
                LevelKind::Linear => {
                    self.structure.linear_nodes += 1;
                    // As in `decompose`: the orientation with the smaller
                    // encoding; its vertices come first in removal order,
                    // the reverse ones last in reverse removal order.
                    let k = level.removed[0].1;
                    let reverse = labels.reverse(k);
                    let r = if labels.encoding(k) <= labels.encoding(reverse) {
                        k
                    } else {
                        reverse
                    };
                    let mut code = vec![TAG_LINEAR];
                    push_label(&mut code, labels.encoding(r));
                    let mut first = Vec::new();
                    let mut last = Vec::new();
                    for step in &levels[start..end] {
                        for &(v, l) in &step.removed {
                            if l == r {
                                first.push(single(v));
                            } else {
                                last.push(single(v));
                            }
                        }
                    }
                    first.extend(current.take());
                    first.extend(last.into_iter().rev());
                    linear(first, code, size)
                }
            });
            self.structure.peeled_nodes += 1;
        }
        Ok(current.expect("a peeled chain has a node"))
    }

    /// A prime root: the arcs between its maximal strong modules and the
    /// induced pieces on the modules, whose codes colour the quotient (as
    /// rule 4 for graphs; see [`Engine::quotient`]).
    fn prime(
        &mut self,
        piece: Piece<'_>,
        ids: &[u32],
        found: &[Vec<u32>],
    ) -> Result<(Arcs, Vec<Induced>)> {
        let n = piece.n();
        let k = found.len();
        self.structure.module_nodes += 1;
        self.structure.module_vertices_contracted += (n - k) as u64;
        let mut module = vec![0u32; n];
        for (c, list) in found.iter().enumerate() {
            for &v in list {
                module[v as usize] = c as u32;
            }
        }
        // Arcs between modules are uniform: one representative suffices.
        let mut arcs: Vec<(u32, u32, u32)> = Vec::new();
        for (c, list) in found.iter().enumerate() {
            checkpoint()?;
            for &(w, color) in &piece.adj.out[list[0] as usize] {
                let d = module[w as usize];
                if d as usize != c {
                    arcs.push((c as u32, d, color));
                }
            }
        }
        drop(module);
        arcs.sort_unstable();
        arcs.dedup();
        Ok((arcs, split(piece, ids, found)))
    }

    /// Search the quotient of a prime root, coloured by the codes of its
    /// modules `children`, and substitute the modules into it.
    fn quotient(&mut self, arcs: Arcs, children: Vec<Canon>) -> Result<Canon> {
        let k = children.len();
        let mut table: Vec<&[u64]> = children.iter().map(|c| c.code.as_slice()).collect();
        table.sort_unstable();
        table.dedup();
        let colors: Vec<u32> = children
            .iter()
            .map(|c| table.binary_search(&c.code.as_slice()).expect("present") as u32)
            .collect();
        let mut code = vec![TAG_MODULES, table.len() as u64];
        for entry in &table {
            code.push(entry.len() as u64);
            code.extend_from_slice(entry);
        }
        let quotient = ColoredDigraph::new(colors, &arcs)?;
        drop(arcs);
        let quotient_ids: Vec<u32> = (0..k as u32).collect();
        // The quotient of a prime root is prime: no rule applies to it.
        let inner = self.search_digraph(&quotient, &quotient_ids)?;
        Ok(substitute(inner, children, code))
    }

    /// Rule 2: contract the twin classes `members`. Returns the node's code
    /// prefix and the coloured quotient, which is canonised next.
    fn twins(&mut self, piece: &Piece<'_>, members: &[Vec<u32>]) -> Result<(Vec<u64>, Induced)> {
        let (n, adj) = (piece.n(), &piece.adj);
        let k = members.len();
        self.structure.twin_nodes += 1;
        self.structure.twin_vertices_contracted += (n - k) as u64;
        let mut class = vec![0u32; n];
        for (c, list) in members.iter().enumerate() {
            for &v in list {
                class[v as usize] = c as u32;
            }
        }
        // (colour, loop colours, size, colours inside the class).
        type Signature = (u32, Vec<u32>, u32, Vec<u32>);
        let signature = |c: usize| -> Signature {
            let list = &members[c];
            let leader = list[0] as usize;
            let inside = if list.len() > 1 {
                adj.between(leader, list[1])
            } else {
                vec![]
            };
            (
                piece.colors[leader],
                adj.loops[leader].clone(),
                list.len() as u32,
                inside,
            )
        };
        let signatures: Vec<Signature> = (0..k).map(signature).collect();
        let mut table = signatures.clone();
        table.sort_unstable();
        table.dedup();
        let colors: Vec<u32> = signatures
            .iter()
            .map(|s| table.binary_search(s).expect("present") as u32)
            .collect();
        let mut arcs: Vec<(u32, u32, u32)> = Vec::new();
        for (c, list) in members.iter().enumerate() {
            checkpoint()?;
            for &(w, color) in &adj.out[list[0] as usize] {
                let d = class[w as usize];
                if d as usize != c {
                    arcs.push((c as u32, d, color));
                }
            }
        }
        arcs.sort_unstable();
        arcs.dedup();
        let quotient = Piece {
            colors,
            adj: Adjacency::from_sorted_arcs(k, &arcs),
            whole: None,
        };
        drop(arcs);
        let quotient_ids: Vec<u32> = (0..k as u32).collect();
        let mut code = vec![TAG_TWINS, table.len() as u64];
        for (color, loops, size, inside) in &table {
            code.push(u64::from(*color));
            code.push(loops.len() as u64);
            code.extend(loops.iter().map(|&c| u64::from(c)));
            code.push(u64::from(*size));
            code.push(inside.len() as u64);
            code.extend(inside.iter().map(|&c| u64::from(c)));
        }
        Ok((code, (quotient, quotient_ids)))
    }

    /// The generic search on a piece, on the input digraph itself when the
    /// piece is all of it.
    fn search(&mut self, piece: &Piece<'_>, ids: &[u32]) -> Result<Canon> {
        match piece.whole {
            Some(g) => self.search_digraph(g, ids),
            None => {
                let g = piece.adj.digraph(&piece.colors)?;
                self.search_digraph(&g, ids)
            }
        }
    }

    fn search_digraph(&mut self, g: &ColoredDigraph, ids: &[u32]) -> Result<Canon> {
        let started = Instant::now();
        let config = SearchConfig {
            node_limit: self.config.node_limit.saturating_sub(self.stats.nodes),
            ..self.config
        };
        let refiners: [&dyn Refiner; 1] = [g];
        let raw = canonical_search(g.degree(), &refiners, config)?;
        Ok(canon_from_search(
            &mut self.stats,
            &mut self.structure,
            raw,
            ids,
            started,
        ))
    }
}

/// Append a label encoding to a code.
fn push_label(code: &mut Vec<u64>, encoding: &[u32]) {
    code.extend(encoding.iter().map(|&c| u64::from(c)));
}

/// A linear root: the children in their forced order, each with its own
/// group; nothing moves a child.
fn linear(children: Vec<Canon>, mut code: Vec<u64>, n: usize) -> Canon {
    code.push(children.len() as u64);
    let mut order = Vec::with_capacity(n);
    let mut base = Vec::new();
    let mut generators = Vec::new();
    let mut group_order = GroupOrder::one();
    for mut child in children {
        code.push(child.code.len() as u64);
        code.extend_from_slice(&child.code);
        order.extend_from_slice(&child.order);
        base.append(&mut child.base);
        generators.append(&mut child.generators);
        group_order.multiply_order(&child.group_order);
    }
    Canon {
        order,
        code,
        base,
        generators,
        group_order,
    }
}

/// Weakly connected components.
fn weak_components(adj: &Adjacency) -> (usize, Vec<u32>) {
    let n = adj.out.len();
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
            for &(w, _) in adj.out[v].iter().chain(&adj.inn[v]) {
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

/// The induced pieces on `parts`, in that order.
fn split(piece: Piece<'_>, ids: &[u32], parts: &[Vec<u32>]) -> Vec<Induced> {
    let mut label = vec![0u32; piece.n()];
    for (c, list) in parts.iter().enumerate() {
        for &v in list {
            label[v as usize] = c as u32;
        }
    }
    induced(&piece, &label, parts.len(), ids)
}

/// Induced pieces on the classes `0..count` of `label` (vertices with a
/// larger label are left out), with local names increasing in the parent's
/// names (so every row stays sorted) and the parent's ids carried along.
fn induced(piece: &Piece<'_>, label: &[u32], count: usize, ids: &[u32]) -> Vec<Induced> {
    let n = piece.n();
    let adj = &piece.adj;
    let mut local = vec![0u32; n];
    let mut sizes = vec![0usize; count];
    for v in 0..n {
        if let Some(size) = sizes.get_mut(label[v] as usize) {
            local[v] = *size as u32;
            *size += 1;
        }
    }
    let mut parts: Vec<Induced> = sizes
        .iter()
        .map(|&size| {
            (
                Piece {
                    colors: Vec::with_capacity(size),
                    adj: Adjacency {
                        out: Vec::with_capacity(size),
                        inn: Vec::with_capacity(size),
                        loops: Vec::with_capacity(size),
                    },
                    whole: None,
                },
                Vec::with_capacity(size),
            )
        })
        .collect();
    let inside = |row: &[(u32, u32)], c: u32| -> Vec<(u32, u32)> {
        row.iter()
            .filter(|&&(w, _)| label[w as usize] == c)
            .map(|&(w, col)| (local[w as usize], col))
            .collect()
    };
    for v in 0..n {
        let c = label[v];
        let Some((part, part_ids)) = parts.get_mut(c as usize) else {
            continue;
        };
        part.colors.push(piece.colors[v]);
        part.adj.out.push(inside(&adj.out[v], c));
        part.adj.inn.push(inside(&adj.inn[v], c));
        part.adj.loops.push(adj.loops[v].clone());
        part_ids.push(ids[v]);
    }
    parts
}

impl ColoredDigraph {
    /// The full automorphism group and a canonical form, computed from the
    /// structure of the digraph wherever possible: weakly connected
    /// components, twin classes and maximal strong modules are split off
    /// recursively, and the generic search of [`ColoredDigraph::analyze`]
    /// runs only on the pieces (and prime quotients) that no rule
    /// decomposes.
    ///
    /// As for [`crate::Graph::analyze_structural`], every generator is
    /// checked to be an automorphism and the BSGS is certified by the order
    /// from the product formula. The canonical code is the certificate of the
    /// relabelled digraph under `STRUCTURAL_CANONICAL_CODE_VERSION`; two
    /// coloured digraphs are isomorphic iff their structural codes are
    /// equal, and these codes are not comparable with those of `analyze` or
    /// with structural codes of undirected graphs.
    pub fn analyze_structural(&self, config: SearchConfig) -> Result<StructuralGraphResult> {
        self.analyze_structural_with(config, true)
    }

    fn analyze_structural_with(
        &self,
        config: SearchConfig,
        peel: bool,
    ) -> Result<StructuralGraphResult> {
        let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
        let n = self.degree();
        let ids: Vec<u32> = (0..n as u32).collect();
        let mut engine = Engine {
            config,
            stats: SearchStats::default(),
            structure: StructureStats::default(),
            peel,
        };
        let piece = Piece {
            colors: self.colors().to_vec(),
            adj: Adjacency::of(self),
            whole: Some(self),
        };
        let canon = engine.canon(piece, ids.clone())?;
        let group_started = Instant::now();
        let mut images = ids;
        let mut generators = Vec::with_capacity(canon.generators.len());
        let (mut mark, mut stamp) = (Vec::new(), 0u32);
        for moves in &canon.generators {
            checkpoint()?;
            for &(from, to) in moves {
                images[from as usize] = to;
            }
            let permutation = Permutation::new(images.clone());
            // Only arcs at moved vertices can change.
            let preserved = permutation.is_ok()
                && self.preserves_arcs_at(moves, &images, &mut mark, &mut stamp);
            for &(from, _) in moves {
                images[from as usize] = from;
            }
            match permutation {
                Ok(p) if preserved => generators.push(p),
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
        self.append_code(&canon.order, Side::Left, &mut canonical_code);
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

    /// A small random core, then steps that each add one or two vertices
    /// joined to everything before by one label (none, symmetric, one way,
    /// or a pair of opposite ways), with random vertex colours and loops,
    /// sometimes with a random arc to break the pattern.
    fn add(
        rng: &mut Rng,
        colors: &mut Vec<u32>,
        arcs: &mut Vec<(u32, u32, u32)>,
        how: usize,
        color: u32,
    ) {
        let v = colors.len() as u32;
        colors.push(u32::from(rng.below(4) == 0));
        if rng.below(6) == 0 {
            arcs.push((v, v, 7));
        }
        for w in 0..v {
            match how {
                1 => arcs.extend([(v, w, color), (w, v, color)]),
                2 => arcs.push((v, w, color + 2)),
                3 => arcs.push((w, v, color + 2)),
                _ => {}
            }
        }
    }

    fn chain(rng: &mut Rng) -> (Vec<u32>, Vec<(u32, u32, u32)>) {
        // The core: random, a directed cycle (symmetric, so colour
        // refinement is not discrete), or nothing.
        let core = rng.below(6);
        let mut colors: Vec<u32> = vec![0; core];
        let mut arcs = vec![];
        let shape = rng.below(4);
        if shape == 0 {
            arcs.extend((0..core as u32).map(|v| (v, (v + 1) % core as u32, 4)));
        } else if shape == 1 {
            // Two directed triangles, apart or with every arc of one colour
            // from the first to the second, so the core can be several
            // children of the last chain node.
            colors = vec![0; 6];
            for base in [0, 3] {
                arcs.extend((0..3).map(|v| (base + v, base + (v + 1) % 3, 4)));
            }
            let joined = rng.below(3);
            for a in 0..3 {
                for b in 3..6 {
                    match joined {
                        1 => arcs.push((a, b, 2)),
                        2 => arcs.extend([(a, b, 0), (b, a, 0)]),
                        _ => {}
                    }
                }
            }
        } else {
            for (a, color) in colors.iter_mut().enumerate() {
                *color = rng.below(2) as u32;
                for b in 0..core {
                    if a != b && rng.below(3) == 0 {
                        arcs.push((a as u32, b as u32, rng.below(2) as u32));
                    }
                }
            }
        }
        for _ in 0..2 + rng.below(14) {
            let kind = rng.below(5);
            let color = rng.below(2) as u32;
            match kind {
                4 => {
                    add(rng, &mut colors, &mut arcs, 2, color);
                    add(rng, &mut colors, &mut arcs, 3, color);
                }
                k => {
                    for _ in 0..1 + rng.below(2) {
                        add(rng, &mut colors, &mut arcs, k, color);
                    }
                }
            }
            if rng.below(8) == 0 && colors.len() >= 2 {
                let n = colors.len() as u32;
                arcs.push((
                    rng.below(n as usize) as u32,
                    rng.below(n as usize) as u32,
                    5,
                ));
            }
        }
        if colors.is_empty() {
            colors.push(0);
        }
        arcs.sort_unstable();
        arcs.dedup();
        (colors, arcs)
    }

    fn relabel(colors: &[u32], arcs: &[(u32, u32, u32)], rng: &mut Rng) -> ColoredDigraph {
        let n = colors.len();
        let mut map: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            map.swap(i, rng.below(i + 1));
        }
        let mut mapped = vec![0; n];
        for (v, &c) in colors.iter().enumerate() {
            mapped[map[v] as usize] = c;
        }
        let arcs: Vec<_> = arcs
            .iter()
            .map(|&(a, b, c)| (map[a as usize], map[b as usize], c))
            .collect();
        ColoredDigraph::new(mapped, &arcs).unwrap()
    }

    #[test]
    fn peeling_builds_the_nodes_of_the_recursion() {
        let mut rng = Rng(0x9EE1);
        // Trials where steps were peeled, where the recursion built some of
        // the chain's nodes (peeling stopped early), and where a twin node
        // followed peeling.
        let (mut peeled, mut partial, mut twins) = (0, 0, 0);
        for _ in 0..4000 {
            let (colors, arcs) = chain(&mut rng);
            let g = relabel(&colors, &arcs, &mut rng);
            let config = SearchConfig::default();
            let with = g.analyze_structural_with(config, true).unwrap();
            let without = g.analyze_structural_with(config, false).unwrap();
            assert_eq!(with.canonical_code, without.canonical_code);
            assert_eq!(with.automorphisms.order(), without.automorphisms.order());
            assert_eq!(
                with.automorphisms.order(),
                g.analyze(config).unwrap().automorphisms.order()
            );
            let (a, b) = (&with.structure, &without.structure);
            assert_eq!(
                (
                    a.union_nodes,
                    a.join_nodes,
                    a.linear_nodes,
                    a.twin_nodes,
                    a.module_nodes
                ),
                (
                    b.union_nodes,
                    b.join_nodes,
                    b.linear_nodes,
                    b.twin_nodes,
                    b.module_nodes
                )
            );
            assert_eq!(b.peeled_nodes, 0);
            let chain_nodes = a.union_nodes + a.join_nodes + a.linear_nodes;
            peeled += usize::from(a.peeled_nodes > 0);
            partial += usize::from(a.peeled_nodes > 0 && a.peeled_nodes < chain_nodes);
            twins += usize::from(a.peeled_nodes > 0 && a.twin_nodes > 0);
            let other = relabel(&colors, &arcs, &mut rng)
                .analyze_structural(config)
                .unwrap();
            assert_eq!(other.canonical_code, with.canonical_code);
        }
        println!("peeled {peeled}, partial {partial}, twins {twins}");
        assert!(
            peeled > 1400 && partial > 400 && twins > 600,
            "{peeled} {partial} {twins}"
        );
    }

    #[test]
    fn long_chains_are_peeled_without_depth_fallback() {
        // A directed 5-cycle under 600 vertices that alternate between
        // isolated, symmetric, outgoing and incoming joins.
        let (mut colors, mut arcs) = (vec![0u32; 5], vec![]);
        arcs.extend((0..5).map(|v| (v, (v + 1) % 5, 2)));
        for i in 0..600 {
            let v = colors.len() as u32;
            colors.push(0);
            for w in 0..v {
                match i % 4 {
                    1 => arcs.extend([(v, w, 0), (w, v, 0)]),
                    2 => arcs.push((v, w, 1)),
                    3 => arcs.push((w, v, 1)),
                    _ => {}
                }
            }
        }
        let mut rng = Rng(3);
        let g = relabel(&colors, &arcs, &mut rng);
        let result = g.analyze_structural(SearchConfig::default()).unwrap();
        let s = &result.structure;
        assert_eq!(s.depth_fallbacks, 0);
        assert!(s.peeled_nodes >= 440, "{s:?}");
        assert_eq!(s.generic_vertices, 5);
        assert_eq!(result.automorphisms.order().to_string(), "5");
        let other = relabel(&colors, &arcs, &mut rng).analyze_structural(SearchConfig::default());
        assert_eq!(other.unwrap().canonical_code, result.canonical_code);
    }
}
