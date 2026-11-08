//! Orbit presheaves: the categorical reading of drlib's realization theory.
//!
//! Let `Gr` be the category of finite simple graphs and induced embeddings
//! (injective, adjacency preserving *and reflecting*).  For a host graph `B`
//! and a group `G` acting on `B` by automorphisms (drlib: `G = Aut(B)`), the
//! **orbit presheaf**
//!
//! ```text
//!     O_{B,G} : Gr^op -> FinSet,     A  |->  Emb(A, B) / G,
//! ```
//!
//! restricts along an induced embedding `a : A' -> A` by precomposition, which
//! is well defined on `G`-orbits because `G` acts by postcomposition.
//!
//! A *realization datum* of a probe `Y` in `B` is an element of `O(Y)`, i.e. a
//! natural transformation `eta : h_Y -> O_{B,G}` from the representable
//! presheaf `h_Y = Emb(-, Y)` (Yoneda).  Concretely `eta_A(a) = [f0 o a]` for a
//! chosen copy `f0 : Y -> B`.  drlib's notions are then:
//!
//! * (T)  - `eta_Y` is surjective (`Aut(Y)` hits every `G`-orbit of copies);
//! * (C1) - `eta_{K1}` is surjective (every vertex orbit meets the copy);
//! * the type `(H, pi)` - the kernel of `eta` at the levels `Y` and `K1`:
//!   `H = {s in Aut(Y) : eta_Y(s) = eta_Y(id)}` and `pi = ker eta_{K1}`.
//!
//! This module computes `eta` at *every* level `A` (all induced subgraphs of
//! `Y`), giving the complete **profile** of a realization: for each `A` the
//! number of `G`-orbits of induced `A` in `B`, the kernel of `eta_A` on
//! `Emb(A, Y)`, and whether `eta_A` is surjective.  drlib's decision problem
//! is the restriction of this profile to the two levels `K1` and `Y`; the
//! profile also supports generalized coverage conditions
//! (`A`-coverage: `eta_A` surjective) that interpolate between (C1) and (T).

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use anyhow::{Result, ensure};

use super::analyse::Analysis;
use super::aut::{automorphism_group, canonical_code, canonical_form};
use super::graph::{BitIter, Graph};
use super::perm::Perm;
use super::tuple_orbits::TupleOrbits;

/// An induced embedding `A -> B` as the image list `i -> map[i]`.
pub type Emb = Vec<u32>;

/// All induced embeddings of `a` into `b` (ordered tuples), at most `limit`.
/// Returns `None` if the limit would be exceeded.
pub fn embeddings(a: &Graph, b: &Graph, limit: usize) -> Option<Vec<Emb>> {
    let m = a.n();
    let w = b.words();
    let mut valid = vec![0u64; w];
    for v in 0..b.n() {
        valid[v >> 6] |= 1 << (v & 63);
    }
    let mut out: Vec<Emb> = Vec::new();
    let mut img = vec![0u32; m];
    let mut cand = vec![vec![0u64; w]; m + 1];
    fn rec(
        a: &Graph,
        b: &Graph,
        valid: &[u64],
        i: usize,
        img: &mut [u32],
        cand: &mut [Vec<u64>],
        out: &mut Vec<Emb>,
        limit: usize,
    ) -> bool {
        let m = a.n();
        if i == m {
            if out.len() >= limit {
                return false;
            }
            out.push(img.to_vec());
            return true;
        }
        let mut c = std::mem::take(&mut cand[i]);
        c.copy_from_slice(valid);
        for j in 0..i {
            let row = b.row(img[j] as usize);
            let adj = a.has_edge(i, j);
            for t in 0..c.len() {
                c[t] &= if adj { row[t] } else { !row[t] };
            }
            let x = img[j] as usize;
            c[x >> 6] &= !(1u64 << (x & 63));
        }
        let mut ok = true;
        for v in BitIter::new(&c) {
            img[i] = v as u32;
            if !rec(a, b, valid, i + 1, img, cand, out, limit) {
                ok = false;
                break;
            }
        }
        cand[i] = c;
        ok
    }
    rec(a, b, &valid, 0, &mut img, &mut cand, &mut out, limit).then_some(out)
}

/// One level `O(A) = Emb(A, B)/G` of an orbit presheaf, held as one canonical
/// (lexicographically smallest) embedding per orbit; `Emb(A, B)` itself is
/// never listed (see [`crate::tuple_orbits`]).  Classes are numbered in
/// lexicographic order of their canonical embeddings.
#[derive(Clone)]
pub struct Component {
    pub nclasses: usize,
    reps: Vec<Emb>,
    orbits: std::rc::Rc<TupleOrbits>,
}

impl Component {
    /// The class of an induced embedding `e : A -> B` (`None` if `e` is not one).
    pub fn class_of(&self, e: &[u32]) -> Option<u32> {
        let can = self.orbits.canonical(e);
        self.reps.binary_search(&can).ok().map(|i| i as u32)
    }
    /// The class of the embedding `i |-> map_vertex(e[i])`.
    pub fn class_of_mapped(
        &self,
        embedding: &[u32],
        map_vertex: impl FnMut(u32) -> u32,
    ) -> Option<u32> {
        let mut image: Emb = embedding.iter().copied().map(map_vertex).collect();
        self.orbits.canonical_in_place(&mut image);
        self.reps.binary_search(&image).ok().map(|i| i as u32)
    }
    /// Canonical (smallest) embedding of an orbit class.
    pub fn representative(&self, c: u32) -> &Emb {
        &self.reps[c as usize]
    }
    /// All canonical embeddings, in class order.
    pub fn representatives(&self) -> &[Emb] {
        &self.reps
    }
}

/// The orbit presheaf of `host` under the group generated by `gens`.
pub struct OrbitPresheaf<'a> {
    host: &'a Graph,
    orbits: std::rc::Rc<TupleOrbits>,
    /// Largest number of orbit classes held per level.
    limit: usize,
    cache: RefCell<HashMap<(usize, Vec<u64>), std::rc::Rc<Component>>>,
}

impl<'a> OrbitPresheaf<'a> {
    /// `gens` generate `G <= Aut(host)`; `limit` bounds `|O(A)|` per level.
    pub fn new(host: &'a Graph, gens: Vec<Perm>, limit: usize) -> Self {
        let orbits = std::rc::Rc::new(TupleOrbits::new(host.n(), gens));
        OrbitPresheaf {
            host,
            orbits,
            limit,
            cache: RefCell::new(HashMap::new()),
        }
    }
    /// As [`OrbitPresheaf::new`] when `|G|` is known (no Schreier-Sims for the order).
    pub fn with_order(host: &'a Graph, gens: Vec<Perm>, order: u128, limit: usize) -> Self {
        let orbits = std::rc::Rc::new(TupleOrbits::with_order(host.n(), gens, order));
        OrbitPresheaf {
            host,
            orbits,
            limit,
            cache: RefCell::new(HashMap::new()),
        }
    }
    pub fn host(&self) -> &Graph {
        self.host
    }
    /// Canonical images of tuples under `G` (shared by all levels).
    pub fn tuple_orbits(&self) -> &TupleOrbits {
        &self.orbits
    }

    /// The set `O(A) = Emb(A, B)/G` (computed once per labelled `A`).
    pub fn component(&self, a: &Graph) -> Result<std::rc::Rc<Component>> {
        let key = (a.n(), a.code());
        if let Some(c) = self.cache.borrow().get(&key) {
            return Ok(c.clone());
        }
        let reps = self
            .orbits
            .canonical_embeddings(a, self.host, self.limit)
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "more than {} orbits of embeddings of a {}-vertex graph",
                    self.limit,
                    a.n()
                )
            })?;
        let c = std::rc::Rc::new(Component {
            nclasses: reps.len(),
            reps,
            orbits: self.orbits.clone(),
        });
        self.cache.borrow_mut().insert(key, c.clone());
        Ok(c)
    }

    /// Restriction of the class `c in O(A)` along the induced embedding `arrow : A' -> A`.
    pub fn restrict(&self, a_prime: &Graph, a: &Graph, arrow: &[u32], c: u32) -> Result<u32> {
        ensure!(
            is_induced_embedding(a_prime, a, arrow),
            "not an induced embedding"
        );
        let ca = self.component(a)?;
        let cp = self.component(a_prime)?;
        let e = ca.representative(c);
        Ok(cp
            .class_of_mapped(arrow, |vertex| e[vertex as usize])
            .expect("restriction of an embedding is an embedding"))
    }
}

pub fn is_induced_embedding(a: &Graph, b: &Graph, f: &[u32]) -> bool {
    if f.len() != a.n() {
        return false;
    }
    let mut seen = vec![false; b.n()];
    for &x in f {
        if x as usize >= b.n() || seen[x as usize] {
            return false;
        }
        seen[x as usize] = true;
    }
    (0..a.n()).all(|i| (0..i).all(|j| a.has_edge(i, j) == b.has_edge(f[i] as usize, f[j] as usize)))
}

/// Level data of a realization at one object `A`.
#[derive(Clone, Debug)]
pub struct LevelInfo {
    pub graph6: String,
    pub order: usize,
    /// `|Emb(A, B)/G|`.
    pub host_orbits: usize,
    /// `|Emb(A, Y)|`.
    pub probe_embeddings: usize,
    /// Number of classes of `Emb(A, Y)` modulo `ker eta_A` (= size of the image).
    pub image_classes: usize,
    /// `eta_A` surjective: every orbit of induced `A` in `B` meets the copy.
    pub surjective: bool,
    /// Kernel of `eta_A` as a partition of `Emb(A, Y)`: class label per embedding.
    pub kernel: Vec<u32>,
}

/// The natural transformation `eta : h_Y -> O_{B,G}` determined by a copy `f0`.
pub struct Realization<'a> {
    pub y: &'a Graph,
    pub f0: Emb,
    pub presheaf: &'a OrbitPresheaf<'a>,
}

impl<'a> Realization<'a> {
    pub fn new(y: &'a Graph, f0: Emb, presheaf: &'a OrbitPresheaf<'a>) -> Result<Self> {
        ensure!(
            is_induced_embedding(y, presheaf.host, &f0),
            "f0 is not an induced embedding of Y"
        );
        Ok(Realization { y, f0, presheaf })
    }

    /// Build from a drlib-style analysis (uses `f0` and `Aut(B)` generators).
    pub fn from_analysis(
        y: &'a Graph,
        an: &Analysis,
        presheaf: &'a OrbitPresheaf<'a>,
    ) -> Result<Self> {
        let f0 = an.f0.as_ref().ok_or_else(|| anyhow::anyhow!("no copy"))?;
        Realization::new(y, f0.iter().map(|&x| x as u32).collect(), presheaf)
    }

    /// `eta_A` for a probe-side object `A`.
    pub fn level(&self, a: &Graph) -> Result<LevelInfo> {
        let comp = self.presheaf.component(a)?;
        let src = embeddings(a, self.y, usize::MAX).unwrap();
        let mut label = vec![u32::MAX; comp.nclasses];
        let mut image_classes = 0;
        let mut kernel = Vec::with_capacity(src.len());
        for e in &src {
            let c = comp
                .class_of_mapped(e, |vertex| self.f0[vertex as usize])
                .expect("composite is an embedding");
            let class = &mut label[c as usize];
            if *class == u32::MAX {
                *class = image_classes;
                image_classes += 1;
            }
            kernel.push(*class);
        }
        Ok(LevelInfo {
            graph6: a.to_graph6(),
            order: a.n(),
            host_orbits: comp.nclasses,
            probe_embeddings: src.len(),
            image_classes: image_classes as usize,
            surjective: image_classes as usize == comp.nclasses,
            kernel,
        })
    }

    /// Check naturality on every arrow between the given objects: the square
    /// `eta_{A'}(a) = restrict(eta_A(...))` commutes.
    pub fn check_naturality(&self, objects: &[Graph]) -> Result<bool> {
        let components = objects
            .iter()
            .map(|object| self.presheaf.component(object))
            .collect::<Result<Vec<_>>>()?;
        let source_embeddings = objects
            .iter()
            .map(|object| embeddings(object, self.y, usize::MAX).unwrap())
            .collect::<Vec<_>>();
        for (i, a) in objects.iter().enumerate() {
            for (j, ap) in objects.iter().enumerate() {
                if ap.n() > a.n() {
                    continue;
                }
                for arrow in embeddings(ap, a, usize::MAX).unwrap() {
                    // for every b : A -> Y, eta_{A'}(b o arrow) == restrict_arrow(eta_A(b))
                    let comp_a = &components[i];
                    let comp_ap = &components[j];
                    let restriction = (0..comp_a.nclasses)
                        .map(|class| self.presheaf.restrict(ap, a, &arrow, class as u32))
                        .collect::<Result<Vec<_>>>()?;
                    for b in &source_embeddings[i] {
                        let class = comp_a
                            .class_of_mapped(b, |vertex| self.f0[vertex as usize])
                            .unwrap();
                        let rhs = comp_ap
                            .class_of_mapped(&arrow, |vertex| self.f0[b[vertex as usize] as usize])
                            .unwrap();
                        if rhs != restriction[class as usize] {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        Ok(true)
    }
}

/// Isomorphism classes of induced subgraphs of `y` (canonical representatives),
/// ordered by size then canonical code.
pub fn induced_subobjects(y: &Graph, max_order: usize) -> Vec<Graph> {
    if max_order == 0 || y.n() == 0 {
        return Vec::new();
    }
    let k = y.n();
    let max_order = max_order.min(k);
    let mut found: BTreeMap<(usize, Vec<u64>), Graph> = BTreeMap::new();
    let mut state = SubobjectCollector::new(max_order);
    if k <= 6 {
        let mut subset = Vec::with_capacity(max_order);
        collect_all_subobjects(y, max_order, 0, &mut subset, &mut state, &mut found);
    } else {
        let action = automorphism_group(y, None);
        let mut subset = Vec::with_capacity(max_order);
        if action.order() == 1 {
            collect_all_subobjects(y, max_order, 0, &mut subset, &mut state, &mut found);
        } else {
            let to = TupleOrbits::with_order(k, action.generators().to_vec(), action.order());
            if k <= 64 {
                let mut candidates_by_size = vec![Vec::new(); max_order + 1];
                collect_stabilizer_minimal_masks(
                    k,
                    &to,
                    0,
                    max_order,
                    0,
                    0u64,
                    0,
                    &mut candidates_by_size,
                );
                let mut seen_masks = HashSet::new();
                let mut orbit_stack = Vec::new();
                for (size, masks) in candidates_by_size.into_iter().enumerate().skip(1) {
                    if masks.is_empty() {
                        continue;
                    }
                    seen_masks.clear();
                    for (idx, &mask) in masks.iter().enumerate() {
                        if seen_masks.contains(&mask) {
                            continue;
                        }
                        // Only expand the group orbit when later candidates of the same size exist.
                        if idx + 1 < masks.len() && size > 3 {
                            seen_masks.insert(mask);
                            orbit_stack.clear();
                            orbit_stack.push(mask);
                            while let Some(cur) = orbit_stack.pop() {
                                for g in action.generators() {
                                    let mut img = 0u64;
                                    let mut tmp = cur;
                                    while tmp != 0 {
                                        let v = tmp.trailing_zeros() as usize;
                                        tmp &= tmp - 1;
                                        img |= 1u64 << g[v];
                                    }
                                    if seen_masks.insert(img) {
                                        orbit_stack.push(img);
                                    }
                                }
                            }
                        }
                        subset.clear();
                        let mut tmp = mask;
                        while tmp != 0 {
                            let v = tmp.trailing_zeros() as usize;
                            tmp &= tmp - 1;
                            subset.push(v);
                        }
                        state.record(y, &subset, &mut found);
                    }
                }
            } else {
                let mut seen = HashSet::new();
                collect_subobject_orbits_vec(
                    y,
                    action.generators(),
                    &to,
                    0,
                    max_order,
                    0,
                    &mut subset,
                    &mut seen,
                    &mut state,
                    &mut found,
                );
            }
        }
    }
    found.into_values().collect()
}

struct SubobjectCollector {
    small_seen: [[bool; 4]; 4],
    /// For `4 <= m <= 11`, upper-triangle adjacency fits in `C(11,2) = 55 <= 64` bits:
    /// identical labelled induced subgraphs are skipped before allocating or canonicalizing.
    seen_labelled: [HashSet<u64>; 12],
}

impl SubobjectCollector {
    fn new(_max_order: usize) -> Self {
        SubobjectCollector {
            small_seen: [[false; 4]; 4],
            seen_labelled: std::array::from_fn(|_| HashSet::new()),
        }
    }

    #[inline]
    fn record(
        &mut self,
        graph: &Graph,
        subset: &[usize],
        found: &mut BTreeMap<(usize, Vec<u64>), Graph>,
    ) {
        let m = subset.len();
        match m {
            1 => {
                if !self.small_seen[1][0] {
                    self.small_seen[1][0] = true;
                    let c = Graph::empty(1);
                    found.insert((1, c.code()), c);
                }
            }
            2 => {
                let e = graph.has_edge(subset[0], subset[1]) as usize;
                if !self.small_seen[2][e] {
                    self.small_seen[2][e] = true;
                    let sub = graph.induced(subset);
                    let (c, _) = canonical_form(&sub, None);
                    found.insert((2, c.code()), c);
                }
            }
            3 => {
                let e = graph.has_edge(subset[0], subset[1]) as usize
                    + graph.has_edge(subset[0], subset[2]) as usize
                    + graph.has_edge(subset[1], subset[2]) as usize;
                if !self.small_seen[3][e] {
                    self.small_seen[3][e] = true;
                    let sub = graph.induced(subset);
                    let (c, _) = canonical_form(&sub, None);
                    found.insert((3, c.code()), c);
                }
            }
            4..=11 => {
                let mut adj_bits = 0u64;
                let mut bit = 0u32;
                for j in 1..m {
                    let row = graph.row(subset[j]);
                    for &vi in &subset[..j] {
                        if (row[vi >> 6] >> (vi & 63)) & 1 == 1 {
                            adj_bits |= 1u64 << bit;
                        }
                        bit += 1;
                    }
                }
                if !self.seen_labelled[m].insert(adj_bits) {
                    return;
                }
                let mut sub = Graph::empty(m);
                let mut b = 0u32;
                for j in 1..m {
                    for i in 0..j {
                        if (adj_bits >> b) & 1 == 1 {
                            sub.add_edge(i, j);
                        }
                        b += 1;
                    }
                }
                let (code, lab) = canonical_code(&sub);
                found.entry((m, code)).or_insert_with(|| sub.relabel(&lab));
            }
            _ => {
                let sub = graph.induced(subset);
                let (code, lab) = canonical_code(&sub);
                found.entry((m, code)).or_insert_with(|| sub.relabel(&lab));
            }
        }
    }
}

fn collect_all_subobjects(
    graph: &Graph,
    max_order: usize,
    next_vertex: usize,
    subset: &mut Vec<usize>,
    state: &mut SubobjectCollector,
    found: &mut BTreeMap<(usize, Vec<u64>), Graph>,
) {
    if !subset.is_empty() {
        state.record(graph, subset, found);
    }
    if subset.len() == max_order {
        return;
    }
    for vertex in next_vertex..graph.n() {
        subset.push(vertex);
        collect_all_subobjects(graph, max_order, vertex + 1, subset, state, found);
        subset.pop();
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_stabilizer_minimal_masks(
    n: usize,
    to: &TupleOrbits,
    node_id: usize,
    max_order: usize,
    next_vertex: usize,
    mask: u64,
    depth: usize,
    candidates_by_size: &mut [Vec<u64>],
) {
    if depth > 0 {
        candidates_by_size[depth].push(mask);
    }
    if depth == max_order {
        return;
    }
    for vertex in next_vertex..n {
        // Any lexicographically minimal subset in its Aut(Y)-orbit has each vertex minimal
        // in its orbit under the pointwise stabilizer of the prefix.
        if to.min_at(node_id, vertex) != vertex as u32 {
            continue;
        }
        let child_id = if depth + 1 < max_order {
            to.child(node_id, vertex as u32)
        } else {
            node_id
        };
        collect_stabilizer_minimal_masks(
            n,
            to,
            child_id,
            max_order,
            vertex + 1,
            mask | (1u64 << vertex),
            depth + 1,
            candidates_by_size,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_subobject_orbits_vec(
    graph: &Graph,
    generators: &[Perm],
    to: &TupleOrbits,
    node_id: usize,
    max_order: usize,
    next_vertex: usize,
    subset: &mut Vec<usize>,
    seen: &mut HashSet<Vec<usize>>,
    state: &mut SubobjectCollector,
    found: &mut BTreeMap<(usize, Vec<u64>), Graph>,
) {
    if !subset.is_empty() && seen.insert(subset.clone()) {
        let mut orbit = vec![subset.clone()];
        while let Some(current) = orbit.pop() {
            for generator in generators {
                let mut image = current
                    .iter()
                    .map(|&vertex| generator[vertex] as usize)
                    .collect::<Vec<_>>();
                image.sort_unstable();
                if seen.insert(image.clone()) {
                    orbit.push(image);
                }
            }
        }
        state.record(graph, subset, found);
    }
    if subset.len() == max_order {
        return;
    }
    for vertex in next_vertex..graph.n() {
        if to.min_at(node_id, vertex) != vertex as u32 {
            continue;
        }
        subset.push(vertex);
        let child_id = if subset.len() < max_order {
            to.child(node_id, vertex as u32)
        } else {
            node_id
        };
        collect_subobject_orbits_vec(
            graph,
            generators,
            to,
            child_id,
            max_order,
            vertex + 1,
            subset,
            seen,
            state,
            found,
        );
        subset.pop();
    }
}

/// Complete profile of a realization over all induced subobjects of `Y`.
pub fn profile(r: &Realization<'_>, max_order: usize) -> Result<Vec<LevelInfo>> {
    induced_subobjects(r.y, max_order)
        .iter()
        .map(|a| r.level(a))
        .collect()
}

/// Generalized coverage: the set of probe-side objects at which `eta` is surjective.
pub fn surjective_levels(levels: &[LevelInfo]) -> Vec<&str> {
    levels
        .iter()
        .filter(|l| l.surjective)
        .map(|l| l.graph6.as_str())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyse::{AnalyseOpts, analyse};
    use crate::aut::automorphism_group;
    use crate::copies::Probe;

    fn setup(y: Graph, b: Graph) -> (Graph, Graph, Analysis) {
        let p = Probe::new(&y).unwrap();
        let an = analyse(&p, &b, &AnalyseOpts::default());
        (y, b, an)
    }

    #[test]
    fn k1_level_recovers_drlib_pi_and_t_is_surjectivity_at_y() {
        for (y, b) in [
            (Graph::complete(2), Graph::cycle(5)),
            (
                Graph::path(3),
                Graph::from_edges(5, &[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]).unwrap(),
            ),
            (Graph::cycle(4), cube()),
            (Graph::path(3), Graph::cycle(6)),
        ] {
            let (y, b, an) = setup(y, b);
            let g = automorphism_group(&b, None);
            let ps = OrbitPresheaf::new(&b, g.generators().to_vec(), 1_000_000);
            let r = Realization::from_analysis(&y, &an, &ps).unwrap();
            // level K1: kernel = drlib's pi, surjectivity = (C1)
            let k1 = r.level(&Graph::empty(1)).unwrap();
            assert_eq!(k1.surjective, an.c1);
            let pi = an.ty.as_ref().unwrap().pi.clone();
            // kernel classes (by embedding K1 -> Y, i.e. vertex y) == pi up to relabelling
            assert_eq!(
                crate::types::normalize_labels(
                    &k1.kernel.iter().map(|&x| x as u8).collect::<Vec<_>>()
                ),
                pi
            );
            // level Y: surjective iff (T)
            let ly = r.level(&y).unwrap();
            assert_eq!(ly.surjective, an.t);
            // H = stabiliser of eta_Y(id) = number of kernel-trivial automorphisms
            let h_order = ly
                .kernel
                .iter()
                .filter(|&&c| c == ly.kernel[identity_index(&y)])
                .count();
            assert_eq!(h_order as u128, an.ty.as_ref().unwrap().h.order());
        }
    }

    fn cube() -> Graph {
        let e: Vec<(usize, usize)> = (0..8usize)
            .flat_map(|v| {
                (0..3).filter_map(move |b| (v < (v ^ (1 << b))).then_some((v, v ^ (1 << b))))
            })
            .collect();
        Graph::from_edges(8, &e).unwrap()
    }

    fn identity_index(y: &Graph) -> usize {
        let id: Emb = (0..y.n() as u32).collect();
        embeddings(y, y, usize::MAX)
            .unwrap()
            .iter()
            .position(|e| *e == id)
            .unwrap()
    }

    #[test]
    fn naturality_and_profile() {
        let (y, b, an) = setup(Graph::path(3), Graph::cycle(6));
        let g = automorphism_group(&b, None);
        let ps = OrbitPresheaf::new(&b, g.generators().to_vec(), 1_000_000);
        let r = Realization::from_analysis(&y, &an, &ps).unwrap();
        let objs = induced_subobjects(&y, 3);
        assert!(r.check_naturality(&objs).unwrap());
        let prof = profile(&r, 3).unwrap();
        // induced subobjects of P3: K1, K2, 2K1, P3
        assert_eq!(prof.len(), 4);
        let by6 = |s: &str| prof.iter().find(|l| l.graph6 == s).unwrap();
        // C6 has 6 edges forming one orbit; the copy contains edges: surjective on K2
        assert!(by6(&Graph::complete(2).to_graph6()).surjective);
        // non-adjacent pairs in C6 split into distance-2 and distance-3 orbits: 2 orbits; P3 copy only sees distance 2
        let nn = by6(&Graph::empty(2).to_graph6());
        assert_eq!(nn.host_orbits, 2);
        assert!(!nn.surjective);
    }

    #[test]
    fn restriction_is_independent_of_representative() {
        let b = Graph::cycle(6);
        let g = automorphism_group(&b, None);
        let ps = OrbitPresheaf::new(&b, g.generators().to_vec(), 1_000_000);
        let (a, ap) = (Graph::path(3), Graph::complete(2));
        let ca = ps.component(&a).unwrap();
        let cp = ps.component(&ap).unwrap();
        for arrow in embeddings(&ap, &a, 100).unwrap() {
            for e in embeddings(&a, &b, usize::MAX).unwrap() {
                let r: Emb = arrow.iter().map(|&x| e[x as usize]).collect();
                assert_eq!(
                    cp.class_of(&r).unwrap(),
                    ps.restrict(&ap, &a, &arrow, ca.class_of(&e).unwrap())
                        .unwrap()
                );
            }
        }
    }

    #[test]
    fn symmetric_subobject_enumeration_matches_all_subsets() {
        for graph in [
            Graph::path(9),
            Graph::cycle(9),
            Graph::complete(9),
            Graph::complete(5).disjoint_union(&Graph::complete(4)),
        ] {
            let mut expected = BTreeMap::new();
            for mask in 1_u16..(1_u16 << graph.n()) {
                let vertices = (0..graph.n())
                    .filter(|&vertex| mask >> vertex & 1 == 1)
                    .collect::<Vec<_>>();
                let (canonical, _) = canonical_form(&graph.induced(&vertices), None);
                expected.insert((canonical.n(), canonical.code()), ());
            }
            let actual = induced_subobjects(&graph, graph.n());
            assert_eq!(
                actual
                    .iter()
                    .map(|subobject| (subobject.n(), subobject.code()))
                    .collect::<Vec<_>>(),
                expected.into_keys().collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn subobject_order_bound_is_respected() {
        assert!(induced_subobjects(&Graph::complete(10), 0).is_empty());
        let subobjects = induced_subobjects(&Graph::complete(10), 3);
        assert_eq!(subobjects.len(), 3);
        assert!(subobjects.iter().all(|graph| graph.n() <= 3));
    }

    #[test]
    fn embedding_index_falls_back_when_a_packed_key_would_overflow() {
        let probe = Graph::path(19);
        let host = probe.disjoint_union(&Graph::empty(111));
        let component = OrbitPresheaf::new(&host, Vec::new(), 10)
            .component(&probe)
            .unwrap();
        let embs = embeddings(&probe, &host, usize::MAX).unwrap();
        assert_eq!((component.nclasses, embs.len()), (2, 2));
        assert_eq!(component.class_of(&embs[0]), Some(0));
        assert_eq!(component.class_of(&embs[1]), Some(1));
    }
}
