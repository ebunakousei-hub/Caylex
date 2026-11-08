//! Induced-copy enumeration (port of `drlib/lib/copies.g`).
//!
//! A probe `Y` is searched through its working graph `Yw` (`Y` itself when it is
//! connected, otherwise its complement; induced copies of `Y` in `B` and of
//! `complement(Y)` in `complement(B)` are the same vertex sets).  The search
//! extends partial embeddings in BFS order of `Yw`; the candidate set for the
//! next vertex is computed with word-parallel intersections of host rows.

use anyhow::{Result, ensure};

use super::aut::automorphism_group;
use super::graph::{BitIter, Graph};
use super::perm::{Perm, PermGroup};

/// Maximum order of `Aut(Y)` that is enumerated explicitly (as in drcore.h).
pub const AUT_CAP: usize = 40320;

#[derive(Clone, Debug)]
pub struct Plan {
    /// BFS order of the probe vertices; `order[0]` is the root.
    pub order: Vec<usize>,
    /// For position `i >= 1`, the position of its BFS parent.
    pub parpos: Vec<usize>,
    /// `yadj[i][j]` (j < i): are `order[i]` and `order[j]` adjacent?
    pub yadj: Vec<Vec<bool>>,
}

impl Plan {
    pub fn new(yw: &Graph, root: usize) -> Option<Plan> {
        let n = yw.n();
        let mut order = vec![root];
        let mut parpos = vec![usize::MAX];
        let mut pos = vec![usize::MAX; n];
        pos[root] = 0;
        let mut i = 0;
        while i < order.len() {
            let u = order[i];
            for w in yw.neighbors(u) {
                if pos[w] == usize::MAX {
                    pos[w] = order.len();
                    order.push(w);
                    parpos.push(i);
                }
            }
            i += 1;
        }
        if order.len() < n {
            return None;
        }
        let yadj = (0..n)
            .map(|i| (0..i).map(|j| yw.has_edge(order[i], order[j])).collect())
            .collect();
        Some(Plan {
            order,
            parpos,
            yadj,
        })
    }
}

/// A prepared probe: working graph, automorphism data and search plans.
#[derive(Clone, Debug)]
pub struct Probe {
    pub y: Graph,
    pub yw: Graph,
    /// `true` when the search runs in complements (probe was disconnected).
    pub comp: bool,
    pub k: usize,
    pub aut: PermGroup,
    pub aut_size: u128,
    /// All of `Aut(Y)` (None if larger than `AUT_CAP`).
    pub aut_elems: Option<Vec<Perm>>,
    pub plans: Vec<(Plan, u128)>,
    pub plan0: Plan,
}

impl Probe {
    pub fn new(y: &Graph) -> Result<Probe> {
        let k = y.n();
        ensure!(k >= 1, "probe must have a vertex");
        let (yw, comp) = if y.is_connected() {
            (y.clone(), false)
        } else {
            (y.complement(), true)
        };
        ensure!(
            yw.is_connected(),
            "probe and its complement are both disconnected"
        );
        let aut = automorphism_group(y, None);
        let orbits = aut.orbits();
        let plans = orbits
            .iter()
            .map(|o| (Plan::new(&yw, o[0]).unwrap(), o.len() as u128))
            .collect::<Vec<_>>();
        let plan0 = plans[0].0.clone();
        let aut_elems = aut.elements(AUT_CAP);
        Ok(Probe {
            y: y.clone(),
            yw,
            comp,
            k,
            aut_size: aut.order(),
            aut,
            aut_elems,
            plans,
            plan0,
        })
    }

    /// The host as searched (complement if the probe was disconnected).
    pub fn work_graph(&self, b: &Graph) -> Graph {
        if self.comp { b.complement() } else { b.clone() }
    }
}

struct Ctx<'a> {
    bw: &'a Graph,
    plan: &'a Plan,
    img: Vec<usize>,
    cand: Vec<Vec<u64>>,
    count: u128,
    collect: usize,
    list: Vec<Vec<usize>>,
    stop_at_first: bool,
}

impl Ctx<'_> {
    fn step(&mut self, i: usize) -> bool {
        let k = self.plan.order.len();
        if i == k {
            self.count += 1;
            if self.list.len() < self.collect {
                let mut f = vec![0; k];
                for j in 0..k {
                    f[self.plan.order[j]] = self.img[j];
                }
                self.list.push(f);
            }
            return self.stop_at_first;
        }
        let w = self.bw.words();
        // candidates: adjacency pattern to all placed vertices, not already used
        let par = self.img[self.plan.parpos[i]];
        let mut cand = std::mem::take(&mut self.cand[i]);
        cand.copy_from_slice(self.bw.row(par));
        for j in 0..i {
            let row = self.bw.row(self.img[j]);
            if self.plan.yadj[i][j] {
                for t in 0..w {
                    cand[t] &= row[t];
                }
            } else {
                for t in 0..w {
                    cand[t] &= !row[t];
                }
            }
        }
        for j in 0..i {
            let x = self.img[j];
            cand[x >> 6] &= !(1u64 << (x & 63));
        }
        if i + 1 == k && !self.stop_at_first && self.collect == 0 {
            // last level: just count the candidates
            self.count += cand.iter().map(|x| x.count_ones() as u128).sum::<u128>();
            self.cand[i] = cand;
            return false;
        }
        let mut stop = false;
        for c in BitIter::new(&cand) {
            self.img[i] = c;
            if self.step(i + 1) {
                stop = true;
                break;
            }
        }
        self.cand[i] = cand;
        stop
    }
}

/// Count (and optionally collect, as maps `Y-vertex -> B-vertex`) the induced
/// embeddings `f` of `Yw` into `bw` with `f(order[0]) = v`.
pub fn rooted_embeddings(
    bw: &Graph,
    plan: &Plan,
    v: usize,
    collect: usize,
    first_only: bool,
) -> (u128, Vec<Vec<usize>>) {
    let k = plan.order.len();
    if k == 1 {
        return (1, if collect > 0 { vec![vec![v]] } else { vec![] });
    }
    let mut ctx = Ctx {
        bw,
        plan,
        img: vec![v; k],
        cand: vec![vec![0; bw.words()]; k],
        count: 0,
        collect,
        list: vec![],
        stop_at_first: first_only,
    };
    ctx.step(1);
    (ctx.count, ctx.list)
}

/// Number of induced copies (vertex sets) of the probe through host vertex `v`.
pub fn copies_through(p: &Probe, bw: &Graph, v: usize) -> u128 {
    let tot: u128 = p
        .plans
        .iter()
        .map(|(pl, wt)| wt * rooted_embeddings(bw, pl, v, 0, false).0)
        .sum();
    debug_assert_eq!(tot % p.aut_size, 0);
    tot / p.aut_size
}

/// One embedding `Y -> B` whose image contains `v`, if any.
pub fn one_copy_through(p: &Probe, bw: &Graph, v: usize) -> Option<Vec<usize>> {
    for (pl, _) in &p.plans {
        let (_, l) = rooted_embeddings(bw, pl, v, 1, true);
        if let Some(f) = l.into_iter().next() {
            return Some(f);
        }
    }
    None
}

/// All copies as `(sorted vertex set, embedding)`, one embedding per set.
pub fn all_copies(p: &Probe, bw: &Graph) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut seen = std::collections::BTreeMap::<Vec<usize>, Vec<usize>>::new();
    for v in 0..bw.n() {
        let (_, l) = rooted_embeddings(bw, &p.plan0, v, usize::MAX, false);
        for f in l {
            let mut s = f.clone();
            s.sort_unstable();
            seen.entry(s).or_insert(f);
        }
    }
    seen.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copy_counts() {
        // P3 copies in C5: 5; in K4: 0; edges in K4: 6
        let c5 = Graph::cycle(5);
        let p3 = Probe::new(&Graph::path(3)).unwrap();
        assert_eq!(all_copies(&p3, &c5).len(), 5);
        assert_eq!(all_copies(&p3, &Graph::complete(4)).len(), 0);
        let e = Probe::new(&Graph::complete(2)).unwrap();
        assert_eq!(all_copies(&e, &Graph::complete(4)).len(), 6);
        // through-vertex counts: each vertex of C5 lies in 3 copies of P3
        assert_eq!(copies_through(&p3, &c5, 0), 3);
        // disconnected probe 2K1 in C5 (non-edges): 5; searched in complements
        let nn = Probe::new(&Graph::empty(2)).unwrap();
        assert!(nn.comp);
        let bw = nn.work_graph(&c5);
        assert_eq!(all_copies(&nn, &bw).len(), 5);
    }

    #[test]
    fn weighted_total_matches_enumeration() {
        let b = Graph::from_graph6("IsP@OkWHG").unwrap();
        for y in [
            Graph::path(3),
            Graph::cycle(4),
            Graph::complete(3),
            Graph::star(3),
        ] {
            let p = Probe::new(&y).unwrap();
            let total = all_copies(&p, &b).len() as u128;
            let via: u128 = (0..b.n()).map(|v| copies_through(&p, &b, v)).sum();
            assert_eq!(via, total * p.k as u128);
        }
    }
}
