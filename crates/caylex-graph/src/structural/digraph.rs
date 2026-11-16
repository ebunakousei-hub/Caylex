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
//! Codes are built by the shared [`super::assemble`] and
//! [`super::lift_twins`] and follow `STRUCTURAL_CANONICAL_CODE_VERSION`;
//! they are comparable only with codes of coloured digraphs.
use super::{
    Canon, MAX_DEPTH, StructuralGraphResult, StructureStats, TAG_COMPLETE, TAG_LINEAR, TAG_MODULES,
    TAG_TWINS, TAG_UNION, TAG_VERTEX, assemble, canon_from_search, lift_twins, substitute,
};
use crate::{ColoredDigraph, SearchConfig, SearchStats};
use caylex_backtrack::{Refiner, Side, canonical_search};
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, GroupOrder, Result, resources::checkpoint};
use caylex_permutation::Permutation;
use std::time::Instant;

#[path = "digraph_modules.rs"]
mod modules;
use modules::Root;

/// Arcs of each vertex without loops, sorted by `(neighbour, colour)`, and
/// the sorted loop colours.
struct Adjacency {
    out: Vec<Vec<(u32, u32)>>,
    inn: Vec<Vec<(u32, u32)>>,
    loops: Vec<Vec<u32>>,
}
impl Adjacency {
    fn new(g: &ColoredDigraph) -> Self {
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
    /// Colours of the arcs `u -> v` (sorted).
    fn between(&self, u: usize, v: u32) -> Vec<u32> {
        let row = &self.out[u];
        let start = row.partition_point(|&(w, _)| w < v);
        row[start..]
            .iter()
            .take_while(|&&(w, _)| w == v)
            .map(|&(_, c)| c)
            .collect()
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
fn twin_classes(g: &ColoredDigraph, adj: &Adjacency) -> Result<Option<Vec<Vec<u32>>>> {
    let n = g.degree();
    let colors = g.colors();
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
                let forward: Vec<u32> = row[i..j].iter().map(|&(_, c)| c).collect();
                if adj.between(vu, uv) == forward {
                    // Removing the arcs between u and v from both sides must
                    // leave equal hashes, then equal lists.
                    let strip = |x: u32| -> u64 {
                        forward
                            .iter()
                            .map(|&c| arc_hash(x, c, false).wrapping_add(arc_hash(x, c, true)))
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

struct Engine {
    config: SearchConfig,
    stats: SearchStats,
    structure: StructureStats,
}
impl Engine {
    fn vertex(g: &ColoredDigraph, adj: &Adjacency, v: usize, id: u32) -> Canon {
        let mut code = vec![
            TAG_VERTEX,
            u64::from(g.colors()[v]),
            adj.loops[v].len() as u64,
        ];
        code.extend(adj.loops[v].iter().map(|&c| u64::from(c)));
        Canon {
            order: vec![id],
            code,
            base: vec![],
            generators: vec![],
            group_order: GroupOrder::one(),
        }
    }

    fn canon(
        &mut self,
        g: &ColoredDigraph,
        ids: &[u32],
        depth: usize,
        known_connected: bool,
    ) -> Result<Canon> {
        checkpoint()?;
        let n = g.degree();
        if n == 0 {
            return Ok(Canon {
                order: vec![],
                code: vec![TAG_VERTEX],
                base: vec![],
                generators: vec![],
                group_order: GroupOrder::one(),
            });
        }
        let adj = Adjacency::new(g);
        if n == 1 {
            return Ok(Self::vertex(g, &adj, 0, ids[0]));
        }
        if depth >= MAX_DEPTH {
            self.structure.depth_fallbacks += 1;
            return self.search(g, ids);
        }
        if !known_connected {
            let (count, label) = weak_components(&adj);
            if count > 1 {
                self.structure.union_nodes += 1;
                let parts = induced(g, &adj, &label, count, ids)?;
                drop(adj);
                let mut children = Vec::with_capacity(count);
                for (part, part_ids) in &parts {
                    children.push(self.canon(part, part_ids, depth + 1, false)?);
                }
                drop(parts);
                return assemble(&mut self.structure, children, TAG_UNION, n);
            }
        }
        if let Some(classes) = twin_classes(g, &adj)? {
            return self.twins(g, &adj, ids, classes, depth);
        }
        match modules::decompose(&adj, g.colors())? {
            Some((labels, Root::Prime(found))) => {
                drop(labels);
                self.prime(g, &adj, ids, found, depth)
            }
            Some((labels, Root::Complete { label, parts })) => {
                let mut prefix = vec![TAG_COMPLETE];
                push_label(&mut prefix, labels.encoding(label));
                drop(labels);
                self.structure.join_nodes += 1;
                let children = self.children(g, &adj, ids, &parts, depth)?;
                let mut canon = assemble(&mut self.structure, children, TAG_COMPLETE, n)?;
                canon.code.splice(..1, prefix);
                Ok(canon)
            }
            Some((labels, Root::Linear { label, parts })) => {
                let mut code = vec![TAG_LINEAR];
                push_label(&mut code, labels.encoding(label));
                drop(labels);
                self.structure.linear_nodes += 1;
                let children = self.children(g, &adj, ids, &parts, depth)?;
                Ok(linear(children, code, n))
            }
            None => {
                drop(adj);
                self.search(g, ids)
            }
        }
    }

    /// Canonical data of the induced pieces on `parts`, in that order.
    fn children(
        &mut self,
        g: &ColoredDigraph,
        adj: &Adjacency,
        ids: &[u32],
        parts: &[Vec<u32>],
        depth: usize,
    ) -> Result<Vec<Canon>> {
        let mut label = vec![0u32; g.degree()];
        for (c, list) in parts.iter().enumerate() {
            for &v in list {
                label[v as usize] = c as u32;
            }
        }
        let pieces = induced(g, adj, &label, parts.len(), ids)?;
        let mut children = Vec::with_capacity(parts.len());
        for (part, part_ids) in &pieces {
            children.push(self.canon(part, part_ids, depth + 1, false)?);
        }
        Ok(children)
    }

    /// A prime root: recurse into the maximal strong modules and search the
    /// quotient coloured by their codes (as `Engine::modules` for graphs).
    fn prime(
        &mut self,
        g: &ColoredDigraph,
        adj: &Adjacency,
        ids: &[u32],
        found: Vec<Vec<u32>>,
        depth: usize,
    ) -> Result<Canon> {
        let n = g.degree();
        let k = found.len();
        self.structure.module_nodes += 1;
        self.structure.module_vertices_contracted += (n - k) as u64;
        let children = self.children(g, adj, ids, &found, depth)?;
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
            for &(w, color) in &adj.out[list[0] as usize] {
                let d = module[w as usize];
                if d as usize != c {
                    arcs.push((c as u32, d, color));
                }
            }
        }
        arcs.sort_unstable();
        arcs.dedup();
        let quotient = ColoredDigraph::new(colors, &arcs)?;
        drop(arcs);
        let quotient_ids: Vec<u32> = (0..k as u32).collect();
        // The quotient of a prime root is prime: no rule applies to it.
        let inner = self.search(&quotient, &quotient_ids)?;
        Ok(substitute(inner, children, code))
    }

    fn twins(
        &mut self,
        g: &ColoredDigraph,
        adj: &Adjacency,
        ids: &[u32],
        members: Vec<Vec<u32>>,
        depth: usize,
    ) -> Result<Canon> {
        let n = g.degree();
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
                g.colors()[leader],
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
        let quotient = ColoredDigraph::new(colors, &arcs)?;
        drop(arcs);
        let quotient_ids: Vec<u32> = (0..k as u32).collect();
        // Contracting classes keeps the digraph weakly connected.
        let inner = self.canon(&quotient, &quotient_ids, depth + 1, true)?;
        let mut code = vec![TAG_TWINS, table.len() as u64];
        for (color, loops, size, inside) in &table {
            code.push(u64::from(*color));
            code.push(loops.len() as u64);
            code.extend(loops.iter().map(|&c| u64::from(c)));
            code.push(u64::from(*size));
            code.push(inside.len() as u64);
            code.extend(inside.iter().map(|&c| u64::from(c)));
        }
        Ok(lift_twins(inner, &members, ids, code))
    }

    fn search(&mut self, g: &ColoredDigraph, ids: &[u32]) -> Result<Canon> {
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

/// Induced sub-digraphs on the classes of `label`, with local names
/// increasing in the parent's names and the parent's ids carried along.
fn induced(
    g: &ColoredDigraph,
    adj: &Adjacency,
    label: &[u32],
    count: usize,
    ids: &[u32],
) -> Result<Vec<(ColoredDigraph, Vec<u32>)>> {
    let n = g.degree();
    let mut local = vec![0u32; n];
    let mut sizes = vec![0u32; count];
    for v in 0..n {
        local[v] = sizes[label[v] as usize];
        sizes[label[v] as usize] += 1;
    }
    let mut colors: Vec<Vec<u32>> = vec![vec![]; count];
    let mut arcs: Vec<Vec<(u32, u32, u32)>> = vec![vec![]; count];
    let mut part_ids: Vec<Vec<u32>> = vec![vec![]; count];
    for v in 0..n {
        let c = label[v] as usize;
        colors[c].push(g.colors()[v]);
        part_ids[c].push(ids[v]);
        for &col in &adj.loops[v] {
            arcs[c].push((local[v], local[v], col));
        }
        for &(w, col) in &adj.out[v] {
            if label[w as usize] as usize == c {
                arcs[c].push((local[v], local[w as usize], col));
            }
        }
    }
    colors
        .into_iter()
        .zip(arcs)
        .zip(part_ids)
        .map(|((colors, arcs), ids)| Ok((ColoredDigraph::new(colors, &arcs)?, ids)))
        .collect()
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
        let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
        let n = self.degree();
        let ids: Vec<u32> = (0..n as u32).collect();
        let mut engine = Engine {
            config,
            stats: SearchStats::default(),
            structure: StructureStats::default(),
        };
        let canon = engine.canon(self, &ids, 0, false)?;
        let group_started = Instant::now();
        let mut images = ids;
        let mut generators = Vec::with_capacity(canon.generators.len());
        for moves in &canon.generators {
            checkpoint()?;
            for &(from, to) in moves {
                images[from as usize] = to;
            }
            let permutation = Permutation::new(images.clone());
            for &(from, _) in moves {
                images[from as usize] = from;
            }
            match permutation {
                Ok(p) if self.is_automorphism(&p)? => generators.push(p),
                _ => {
                    return Err(Error::Verification(
                        "structural generator is not an automorphism".into(),
                    ));
                }
            }
        }
        let automorphisms = PermutationGroup::with_base_and_exact_order(
            n,
            generators,
            &canon.base,
            Some(&canon.group_order),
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
