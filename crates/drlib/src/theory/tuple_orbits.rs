//! Orbits of a permutation group on tuples of points, without listing the
//! orbits' elements.
//!
//! For `G <= Sym(n)` and a tuple `t = (t_0, ..., t_{k-1})` the *canonical image*
//! of `t` is the lexicographically smallest element of `G.t`.  It is computed
//! along a tree of stabilizers: at depth `i` the group is the pointwise
//! stabilizer `G_{(m_0, ..., m_{i-1})}` of the canonical prefix; `t_i` is moved
//! to the smallest point `m_i` of its orbit under that group (a Schreier vector
//! gives the group element, applied to the remaining entries only).  Nodes of
//! the tree are shared by all tuples with the same canonical prefix, so the
//! cost is proportional to the number of distinct prefixes (at most the number
//! of orbits on the tuples), not to the size of the orbits.
//!
//! [`TupleOrbits::canonical_embeddings`] enumerates one canonical tuple per
//! `G`-orbit of induced embeddings `A -> B` (`G <= Aut(B)`): at each depth only
//! candidates that are the smallest point of their orbit under the current
//! stabilizer are extended.  This is `Emb(A, B)/G`, the level `O_{B,G}(A)` of
//! the orbit presheaf, computed without `Emb(A, B)` itself.

use std::cell::RefCell;
use std::collections::HashMap;

use super::graph::{BitIter, Graph};
use super::perm::{Perm, inverse};

const NONE: u32 = u32::MAX;

/// Online Sims (Jerrum) filter keeping a small generating set for a subgroup.
struct SimsFilter {
    n: usize,
    inv_table: Vec<Option<Perm>>,
    gens: Vec<Perm>,
}

impl SimsFilter {
    fn new(n: usize) -> Self {
        SimsFilter {
            n,
            inv_table: vec![None; n * n],
            gens: Vec::new(),
        }
    }

    fn insert(&mut self, mut h: Perm) {
        let n = self.n;
        for i in 0..n {
            let j = h[i] as usize;
            if j != i {
                let idx = i * n + j;
                if let Some(ref inv_g) = self.inv_table[idx] {
                    for x in h.iter_mut() {
                        *x = inv_g[*x as usize];
                    }
                } else {
                    self.inv_table[idx] = Some(inverse(&h));
                    self.gens.push(h);
                    return;
                }
            }
        }
    }
}

struct Node {
    /// Generators and their inverses (the stabilizer of the prefix).
    gens: Vec<Perm>,
    inv: Vec<Perm>,
    /// Smallest point of the orbit of each point.
    min: Vec<u32>,
    /// Parent point in the BFS tree from the orbit minimum (`NONE` at roots).
    par: Vec<u32>,
    /// Schreier vector rooted at the orbit minima: `x = gens[via[x]](par[x])`,
    /// so `inv[via[x]]` moves `x` one step towards the minimum.
    via: Vec<u32>,
}

impl Node {
    fn new(n: usize, gens: Vec<Perm>) -> Node {
        let inv: Vec<Perm> = gens.iter().map(|g| inverse(g)).collect();
        let mut min = vec![NONE; n];
        let mut par = vec![NONE; n];
        let mut via = vec![NONE; n];
        let mut queue = Vec::with_capacity(n);
        for r in 0..n {
            if min[r] != NONE {
                continue;
            }
            // points are visited in increasing order: `r` is the minimum of its orbit
            min[r] = r as u32;
            queue.clear();
            queue.push(r as u32);
            let mut i = 0;
            while i < queue.len() {
                let x = queue[i];
                i += 1;
                for (gi, g) in gens.iter().enumerate() {
                    let y = g[x as usize];
                    if min[y as usize] == NONE {
                        min[y as usize] = r as u32;
                        par[y as usize] = x;
                        via[y as usize] = gi as u32;
                        queue.push(y);
                    }
                }
            }
        }
        Node {
            gens,
            inv,
            min,
            par,
            via,
        }
    }

    /// Generators of the point stabilizer of `m` (an orbit minimum), computed
    /// via Schreier's lemma and filtered online with [`SimsFilter`].
    fn stabilizer_gens(&self, n: usize, m: u32) -> Vec<Perm> {
        if self.gens.is_empty() {
            return Vec::new();
        }
        // Fast path: if every generator already fixes `m`, the stabilizer is `self`.
        if self.gens.iter().all(|g| g[m as usize] == m) {
            return self.gens.clone();
        }
        // Build the BFS orbit of `m` and coset representatives `u[k]` (with inverses `ui[k]`).
        let mut orbit = vec![m];
        let mut idx = vec![usize::MAX; n];
        idx[m as usize] = 0;
        let mut i = 0;
        while i < orbit.len() {
            let x = orbit[i] as usize;
            i += 1;
            for (gi, g) in self.gens.iter().enumerate() {
                let y = g[x] as usize;
                if idx[y] == usize::MAX {
                    idx[y] = orbit.len();
                    orbit.push(y as u32);
                    debug_assert_eq!(self.par[y], x as u32);
                    debug_assert_eq!(self.via[y], gi as u32);
                }
            }
        }
        let mut u: Vec<Perm> = Vec::with_capacity(orbit.len());
        let mut ui: Vec<Perm> = Vec::with_capacity(orbit.len());
        u.push((0..n as u32).collect());
        ui.push((0..n as u32).collect());
        for k in 1..orbit.len() {
            let p = orbit[k] as usize;
            let parent_idx = idx[self.par[p] as usize];
            let g = &self.gens[self.via[p] as usize];
            let rep: Perm = u[parent_idx].iter().map(|&x| g[x as usize]).collect();
            ui.push(inverse(&rep));
            u.push(rep);
        }

        let mut filter = SimsFilter::new(n);
        // Generators that already fix `m` belong directly to the stabilizer.
        for g in &self.gens {
            if g[m as usize] == m {
                filter.insert(g.clone());
            }
        }
        // Non-tree Schreier generators `u[k] * g * u[t]^{-1}`.
        for (k, &p) in orbit.iter().enumerate() {
            let uk = &u[k];
            for (gi, g) in self.gens.iter().enumerate() {
                let q = g[p as usize] as usize;
                if self.par[q] == p && self.via[q] == gi as u32 {
                    continue;
                }
                if k == 0 && q == m as usize {
                    continue;
                }
                let uit = &ui[idx[q]];
                let mut h = Vec::with_capacity(n);
                let mut moved = false;
                for x in 0..n {
                    let img = uit[g[uk[x] as usize] as usize];
                    if img as usize != x {
                        moved = true;
                    }
                    h.push(img);
                }
                if moved {
                    filter.insert(h);
                }
            }
        }
        filter.gens
    }

    /// Apply the element sending `t[i]` to its orbit minimum to `t[i..]`.
    fn move_to_min(&self, t: &mut [u32], i: usize) {
        let mut x = t[i];
        while self.via[x as usize] != NONE {
            let h = &self.inv[self.via[x as usize] as usize];
            for v in t[i..].iter_mut() {
                *v = h[*v as usize];
            }
            x = t[i];
        }
    }
}

/// Canonical images of tuples under a fixed group (see the module documentation).
pub struct TupleOrbits {
    n: usize,
    nodes: RefCell<Vec<Node>>,
    children: RefCell<HashMap<(usize, u32), usize>>,
}

impl TupleOrbits {
    /// `gens` generate `G <= Sym(n)`.
    pub fn new(n: usize, gens: Vec<Perm>) -> TupleOrbits {
        let gens: Vec<Perm> = gens
            .into_iter()
            .filter(|g| g.iter().enumerate().any(|(i, &x)| x as usize != i))
            .collect();
        TupleOrbits {
            n,
            nodes: RefCell::new(vec![Node::new(n, gens)]),
            children: RefCell::new(HashMap::new()),
        }
    }

    /// Compatibility constructor when `|G|` is already known.
    pub fn with_order(n: usize, gens: Vec<Perm>, _order: u128) -> TupleOrbits {
        TupleOrbits::new(n, gens)
    }

    pub fn degree(&self) -> usize {
        self.n
    }

    /// Number of stabilizer nodes built so far (for statistics).
    pub fn nodes(&self) -> usize {
        self.nodes.borrow().len()
    }

    /// Smallest point in the orbit of `v` at the given stabilizer node `id`.
    #[inline]
    pub(crate) fn min_at(&self, id: usize, v: usize) -> u32 {
        self.nodes.borrow()[id].min[v]
    }

    /// The node of the stabilizer of `m` (an orbit minimum) inside node `id`.
    pub(crate) fn child(&self, id: usize, m: u32) -> usize {
        if let Some(&c) = self.children.borrow().get(&(id, m)) {
            return c;
        }
        let sgens = {
            let nodes = self.nodes.borrow();
            nodes[id].stabilizer_gens(self.n, m)
        };
        let node = Node::new(self.n, sgens);
        let mut nodes = self.nodes.borrow_mut();
        nodes.push(node);
        let c = nodes.len() - 1;
        self.children.borrow_mut().insert((id, m), c);
        c
    }

    /// The lexicographically smallest element of the orbit of `t`.
    pub fn canonical(&self, t: &[u32]) -> Vec<u32> {
        let mut t = t.to_vec();
        self.canonical_in_place(&mut t);
        t
    }

    /// Replace `t` in place with the lexicographically smallest element of its orbit.
    pub fn canonical_in_place(&self, t: &mut [u32]) {
        let mut id = 0;
        for i in 0..t.len() {
            {
                let nodes = self.nodes.borrow();
                nodes[id].move_to_min(t, i);
            }
            if i + 1 < t.len() {
                id = self.child(id, t[i]);
            }
        }
    }

    /// One canonical embedding per `G`-orbit of induced embeddings `a -> b`
    /// (`G <= Aut(b)`), in lexicographic order; `None` if more than `limit`.
    pub fn canonical_embeddings(
        &self,
        a: &Graph,
        b: &Graph,
        limit: usize,
    ) -> Option<Vec<Vec<u32>>> {
        assert_eq!(b.n(), self.n, "host order differs from the group degree");
        let m = a.n();
        if m == 0 {
            return Some(vec![vec![]]);
        }
        let w = b.words();
        let mut valid = vec![0u64; w];
        for v in 0..b.n() {
            valid[v >> 6] |= 1 << (v & 63);
        }
        let mut out = Vec::new();
        let mut img = vec![0u32; m];
        let mut cand = vec![vec![0u64; w]; m];
        self.rec(a, b, &valid, 0, 0, &mut img, &mut cand, &mut out, limit)
            .then_some(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn rec(
        &self,
        a: &Graph,
        b: &Graph,
        valid: &[u64],
        i: usize,
        id: usize,
        img: &mut [u32],
        cand: &mut [Vec<u64>],
        out: &mut Vec<Vec<u32>>,
        limit: usize,
    ) -> bool {
        let m = a.n();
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
            // only the smallest point of each orbit of the prefix stabilizer
            if self.nodes.borrow()[id].min[v] != v as u32 {
                continue;
            }
            img[i] = v as u32;
            if i + 1 == m {
                if out.len() >= limit {
                    ok = false;
                    break;
                }
                out.push(img.to_vec());
            } else {
                let cid = self.child(id, v as u32);
                if !self.rec(a, b, valid, i + 1, cid, img, cand, out, limit) {
                    ok = false;
                    break;
                }
            }
        }
        cand[i] = c;
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aut::automorphism_group;
    use crate::category::embeddings;
    use std::collections::{BTreeMap, BTreeSet};

    /// Orbit classes from the canonical images agree with explicit union-find
    /// over all embeddings, and the canonical tuples are the class minima.
    #[test]
    fn canonical_images_match_explicit_orbits() {
        let mut prism = Graph::cycle(6).edges();
        prism.extend((0..6).map(|v| (v, v + 6)));
        let hosts = [
            Graph::cycle(9),
            Graph::complete(6),
            Graph::from_edges(12, &prism).unwrap(),
            Graph::complete(4).disjoint_union(&Graph::cycle(5)),
            Graph::path(7),
        ];
        let probes = [
            Graph::complete(2),
            Graph::empty(2),
            Graph::path(3),
            Graph::empty(3),
            Graph::cycle(4),
            Graph::complete(1),
        ];
        for b in &hosts {
            let g = automorphism_group(b, None);
            let to = TupleOrbits::with_order(b.n(), g.generators().to_vec(), g.order());
            let elems = g.elements(1_000_000).unwrap();
            for a in &probes {
                let all = embeddings(a, b, usize::MAX).unwrap();
                // explicit orbit minima
                let mut minima: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
                for e in &all {
                    let min = elems
                        .iter()
                        .map(|p| e.iter().map(|&x| p[x as usize]).collect::<Vec<u32>>())
                        .min()
                        .unwrap();
                    minima.insert(e.clone(), min);
                }
                for e in &all {
                    assert_eq!(
                        to.canonical(e),
                        minima[e],
                        "host {} probe {}",
                        b.to_graph6(),
                        a.to_graph6()
                    );
                }
                let reps = to.canonical_embeddings(a, b, usize::MAX).unwrap();
                let expect: BTreeSet<Vec<u32>> = minima.values().cloned().collect();
                assert_eq!(reps.iter().cloned().collect::<BTreeSet<_>>(), expect);
                assert!(reps.windows(2).all(|w| w[0] < w[1]));
            }
        }
    }
}
