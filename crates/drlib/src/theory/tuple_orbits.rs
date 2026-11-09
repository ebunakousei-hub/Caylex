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

use super::graph::{BitIter, Graph};
use super::perm::Perm;
use caylex_bsgs::PermutationGroup;
use caylex_permutation::Permutation;
use std::cell::RefCell;
use std::collections::HashMap;

struct Node {
    group: PermutationGroup,
    min: Vec<u32>,
    transports: RefCell<HashMap<u32, Permutation>>,
}
impl Node {
    fn new(group: PermutationGroup) -> Self {
        let mut min = vec![0; group.degree()];
        for orbit in group.orbits() {
            for &v in &orbit {
                min[v as usize] = orbit[0];
            }
        }
        Self {
            group,
            min,
            transports: RefCell::new(HashMap::new()),
        }
    }
    fn move_to_min(&self, tuple: &mut [u32], i: usize) -> caylex_core::Result<()> {
        let point = tuple[i];
        if point as usize >= self.group.degree() {
            return Err(caylex_core::Error::PointOutOfRange {
                point,
                degree: self.group.degree(),
            });
        }
        if self.min[point as usize] == point {
            return Ok(());
        }
        if !self.transports.borrow().contains_key(&point) {
            let (_, witness) = self.group.canonical_tuple(&[point])?;
            self.transports.borrow_mut().insert(point, witness);
        }
        let transports = self.transports.borrow();
        let witness = &transports[&point];
        for v in &mut tuple[i..] {
            *v = witness.images()[*v as usize];
        }
        Ok(())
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
    pub fn try_new(n: usize, gens: Vec<Perm>) -> caylex_core::Result<Self> {
        let generators = gens
            .into_iter()
            .map(Permutation::new)
            .collect::<caylex_core::Result<Vec<_>>>()?;
        let group = PermutationGroup::new(n, generators)?;
        Ok(Self {
            n,
            nodes: RefCell::new(vec![Node::new(group)]),
            children: RefCell::new(HashMap::new()),
        })
    }
    pub fn new(n: usize, gens: Vec<Perm>) -> Self {
        Self::try_new(n, gens).expect("invalid tuple action or failed BSGS construction")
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
        self.try_child(id, m)
            .expect("tuple stabilizer construction failed")
    }
    fn try_child(&self, id: usize, m: u32) -> caylex_core::Result<usize> {
        if let Some(&c) = self.children.borrow().get(&(id, m)) {
            return Ok(c);
        }
        let group = self.nodes.borrow()[id].group.point_stabilizer(m)?;
        let node = Node::new(group);
        let mut nodes = self.nodes.borrow_mut();
        nodes.push(node);
        let c = nodes.len() - 1;
        self.children.borrow_mut().insert((id, m), c);
        Ok(c)
    }

    /// The lexicographically smallest element of the orbit of `t`.
    pub fn canonical(&self, t: &[u32]) -> Vec<u32> {
        let mut t = t.to_vec();
        self.canonical_in_place(&mut t);
        t
    }

    /// Replace `t` in place with the lexicographically smallest element of its orbit.
    pub fn canonical_in_place(&self, t: &mut [u32]) {
        self.try_canonical_in_place(t)
            .expect("invalid tuple or failed Caylex tuple action")
    }
    pub fn try_canonical_in_place(&self, t: &mut [u32]) -> caylex_core::Result<()> {
        for &point in t.iter() {
            if point as usize >= self.n {
                return Err(caylex_core::Error::PointOutOfRange {
                    point,
                    degree: self.n,
                });
            }
        }
        let mut id = 0;
        for i in 0..t.len() {
            caylex_core::resources::checkpoint()?;
            self.nodes.borrow()[id].move_to_min(t, i)?;
            if i + 1 < t.len() {
                id = self.try_child(id, t[i])?;
            }
        }
        Ok(())
    }

    /// One canonical embedding per `G`-orbit of induced embeddings `a -> b`
    /// (`G <= Aut(b)`), in lexicographic order; `None` if more than `limit`.
    pub fn canonical_embeddings(
        &self,
        a: &Graph,
        b: &Graph,
        limit: usize,
    ) -> Option<Vec<Vec<u32>>> {
        self.try_canonical_embeddings(a, b, limit)
            .expect("invalid embedding action or failed Caylex tuple search")
    }
    pub fn try_canonical_embeddings(
        &self,
        a: &Graph,
        b: &Graph,
        limit: usize,
    ) -> caylex_core::Result<Option<Vec<Vec<u32>>>> {
        caylex_core::resources::checkpoint()?;
        if b.n() != self.n {
            return Err(caylex_core::Error::DegreeMismatch {
                expected: self.n,
                actual: b.n(),
            });
        }
        let m = a.n();
        if m == 0 {
            return Ok((limit > 0).then(|| vec![vec![]]));
        }
        let w = b.words();
        let mut valid = vec![0u64; w];
        for v in 0..b.n() {
            valid[v >> 6] |= 1 << (v & 63);
        }
        let mut out = Vec::new();
        let mut img = vec![0u32; m];
        let mut cand = vec![vec![0u64; w]; m];
        Ok(self
            .rec(a, b, &valid, 0, 0, &mut img, &mut cand, &mut out, limit)?
            .then_some(out))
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
    ) -> caylex_core::Result<bool> {
        caylex_core::resources::checkpoint()?;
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
                let cid = self.try_child(id, v as u32)?;
                if !self.rec(a, b, valid, i + 1, cid, img, cand, out, limit)? {
                    ok = false;
                    break;
                }
            }
        }
        cand[i] = c;
        Ok(ok)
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
