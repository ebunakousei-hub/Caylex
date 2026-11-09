//! Realization analysis of a host graph `B` for a probe `Y`
//! (port of `drlib/lib/analyse.g`).
//!
//! For `A = Aut(B)` the number of induced copies is obtained from the local
//! counts `c(v)` at one representative `v` of every vertex orbit,
//! `#copies = sum_O |O| c(v_O) / k`, without listing the copies.  Condition (T)
//! (`A` is transitive on copies) holds iff the `A`-orbit of one copy `S0` has
//! that size.  The type `(H, pi)` is read off `f0 : Y -> S0`: `H` is the action
//! of `Stab_A(S0)` on `S0`, computed from Schreier generators of the set orbit,
//! and `pi` is the partition of positions by `A`-orbit of the image vertex.

use std::collections::HashMap;

use anyhow::Result;

use super::aut::automorphism_group;
use super::copies::{Probe, copies_through, one_copy_through};
use super::graph::Graph;
use super::perm::{Perm, PermGroup};
use super::types::{Mode, Type, types_match};

#[derive(Clone, Debug)]
pub struct Analysis {
    pub n: usize,
    pub ncopies: u128,
    pub c1: bool,
    pub t: bool,
    pub aut_size: u128,
    pub ty: Option<Type>,
    pub f0: Option<Vec<usize>>,
    pub orbits_of_b: usize,
}

impl Analysis {
    pub fn realization(&self, mode: Mode) -> bool {
        self.ncopies > 0 && self.t && (!mode.c1() || self.c1)
    }
    pub fn report(&self, p: &Probe) -> String {
        let mut s = format!(
            "n={} copies={} |Aut B|={} T={} C1={}",
            self.n, self.ncopies, self.aut_size, self.t, self.c1
        );
        if let Some(t) = &self.ty {
            let _ = p;
            s.push(' ');
            s.push_str(&t.describe());
        }
        s
    }
}

#[derive(Default)]
pub struct AnalyseOpts {
    /// `Aut(B)` if already known (saves the automorphism computation).
    pub aut: Option<PermGroup>,
}

pub fn analyse(p: &Probe, b: &Graph, opts: &AnalyseOpts) -> Analysis {
    let bw = p.work_graph(b);
    let n = bw.n();
    let k = p.k;
    let mut res = Analysis {
        n,
        ncopies: 0,
        c1: false,
        t: false,
        aut_size: 1,
        ty: None,
        f0: None,
        orbits_of_b: 0,
    };
    let a = opts
        .aut
        .clone()
        .unwrap_or_else(|| automorphism_group(&bw, None));
    res.aut_size = a.order();
    let orbs = a.orbits();
    res.orbits_of_b = orbs.len();
    if n < k {
        return res;
    }
    let mut oid = vec![0usize; n];
    for (i, o) in orbs.iter().enumerate() {
        for &v in o {
            oid[v] = i;
        }
    }
    let mut c1 = true;
    let mut total: u128 = 0;
    let mut f0: Option<Vec<usize>> = None;
    for o in &orbs {
        let c = copies_through(p, &bw, o[0]);
        if c == 0 {
            c1 = false;
        }
        total += o.len() as u128 * c;
        if c > 0 && f0.is_none() {
            f0 = one_copy_through(p, &bw, o[0]);
        }
    }
    debug_assert_eq!(total % k as u128, 0);
    let ncopies = total / k as u128;
    res.ncopies = ncopies;
    res.c1 = c1;
    let Some(f0) = f0 else { return res };

    // orbit of S0 under A (as sets), with k-vectors t_S = images of f0 under u_S
    let mut s0 = f0.clone();
    s0.sort_unstable();
    let mut index: HashMap<Vec<u32>, usize> = HashMap::new();
    let mut tvec: Vec<Vec<u32>> = Vec::new();
    index.insert(s0.iter().map(|&x| x as u32).collect(), 0);
    tvec.push(f0.iter().map(|&x| x as u32).collect());
    let mut h_gens: std::collections::HashSet<Perm> = std::collections::HashSet::new();
    let mut hg = PermGroup::trivial(k);
    let mut full_h = p.aut_size == 1;
    let mut i = 0;
    while i < tvec.len() {
        for s in a.generators() {
            let t_new: Vec<u32> = tvec[i].iter().map(|&x| s[x as usize]).collect();
            let mut key = t_new.clone();
            key.sort_unstable();
            match index.get(&key) {
                None => {
                    index.insert(key, tvec.len());
                    tvec.push(t_new);
                }
                Some(&j) => {
                    if !full_h {
                        // Schreier generator acting on positions of f0
                        let tj = &tvec[j];
                        let g: Perm = t_new
                            .iter()
                            .map(|x| tj.iter().position(|y| y == x).unwrap() as u32)
                            .collect();
                        if g.iter().enumerate().any(|(y, &z)| y as u32 != z)
                            && h_gens.insert(g.clone())
                            && !hg.contains(&g)
                        {
                            let mut gens = hg.generators().to_vec();
                            gens.push(g);
                            hg = PermGroup::new(k, gens);
                            if hg.order() == p.aut_size {
                                full_h = true;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
    res.t = tvec.len() as u128 == ncopies;
    // block labels by first occurrence (orbit ids can exceed u8 on large hosts)
    let mut lab: HashMap<usize, u8> = HashMap::new();
    let pi: Vec<u8> = f0
        .iter()
        .map(|&v| {
            let next = lab.len() as u8;
            *lab.entry(oid[v]).or_insert(next)
        })
        .collect();
    res.ty = Some(Type::new(hg, &pi));
    res.f0 = Some(f0);
    res
}

/// Does `B` realize type `t` of the probe in the given mode?
pub fn is_realization_of(p: &Probe, b: &Graph, t: &Type, mode: Mode) -> Result<bool> {
    let r = analyse(p, b, &AnalyseOpts::default());
    if !r.realization(mode) {
        return Ok(false);
    }
    types_match(p, r.ty.as_ref().unwrap(), t, mode)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::type_key;

    #[test]
    fn cycle_realizes_edge_probe() {
        // C5 with probe K2: copies = 5 edges, Aut = D5 acts transitively on edges.
        let p = Probe::new(&Graph::complete(2)).unwrap();
        let r = analyse(&p, &Graph::cycle(5), &AnalyseOpts::default());
        assert_eq!((r.ncopies, r.t, r.c1, r.aut_size), (5, true, true, 10));
        let ty = r.ty.unwrap();
        assert_eq!(ty.h.order(), 2); // reflection through an edge swaps endpoints
        assert_eq!(ty.pi, vec![0, 0]); // both endpoints in one vertex orbit
    }

    /// A host with more than 256 vertex orbits: block labels must not wrap.
    /// Vertex 0 is a leaf on vertex 256 of the path 1-2-...-300, so Aut(B) is
    /// trivial, orbit ids are vertex ids and the copy through vertex 0 is the
    /// edge {0, 256}; with `u8` orbit ids its two ends looked fused.
    #[test]
    fn many_orbits_do_not_overflow_block_labels() {
        let mut b = Graph::empty(301);
        for v in 1..300 {
            b.add_edge(v, v + 1);
        }
        b.add_edge(0, 256);
        let p = Probe::new(&Graph::complete(2)).unwrap();
        let r = analyse(&p, &b, &AnalyseOpts::default());
        assert_eq!((r.aut_size, r.orbits_of_b), (1, 301));
        let mut f0 = r.f0.clone().unwrap();
        f0.sort_unstable();
        assert_eq!(f0, vec![0, 256]);
        let pi = r.ty.unwrap().pi;
        assert_ne!(pi[0], pi[1]);
    }

    #[test]
    fn path_is_not_edge_transitive() {
        let p = Probe::new(&Graph::complete(2)).unwrap();
        let r = analyse(&p, &Graph::path(4), &AnalyseOpts::default());
        assert!(!r.t);
        assert_eq!(r.ncopies, 3);
    }

    #[test]
    fn k33_with_p3_probe_and_disconnected_probe() {
        let k33 = Graph::from_edges(
            6,
            &[
                (0, 3),
                (0, 4),
                (0, 5),
                (1, 3),
                (1, 4),
                (1, 5),
                (2, 3),
                (2, 4),
                (2, 5),
            ],
        )
        .unwrap();
        let p = Probe::new(&Graph::path(3)).unwrap();
        let r = analyse(&p, &k33, &AnalyseOpts::default());
        assert_eq!(r.ncopies, 18);
        assert!(r.t && r.c1);
        // K33 is vertex-transitive (the automorphism group swaps the parts): one block
        assert_eq!(r.ty.as_ref().unwrap().blocks().len(), 1);
        // K23: centers lie in the 3-part or the 2-part; P3 copies are not all equivalent
        let k23 = Graph::from_edges(5, &[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]).unwrap();
        let r23 = analyse(&p, &k23, &AnalyseOpts::default());
        assert_eq!(r23.ncopies, 2 * 3 + 3 * 1);
        assert!(!r23.t);
        // 2K1 in K33: non-edges within a part: 6 pairs, transitive; Y disconnected
        let q = Probe::new(&Graph::empty(2)).unwrap();
        let rq = analyse(&q, &k33, &AnalyseOpts::default());
        assert_eq!(rq.ncopies, 6);
        assert!(rq.t && rq.c1);
        assert_eq!(rq.ty.as_ref().unwrap().blocks().len(), 1);
        let _ = type_key;
    }

    #[test]
    fn brute_force_agreement_on_small_graphs() {
        // Independent brute force: all copies, all automorphisms by permutation search.
        fn brute_autos(g: &Graph) -> Vec<Perm> {
            let n = g.n();
            let mut out = vec![];
            let mut perm: Vec<u32> = (0..n as u32).collect();
            fn rec(g: &Graph, i: usize, perm: &mut Vec<u32>, out: &mut Vec<Perm>) {
                let n = g.n();
                if i == n {
                    out.push(perm.clone());
                    return;
                }
                for j in i..n {
                    perm.swap(i, j);
                    if (0..i)
                        .all(|a| g.has_edge(a, i) == g.has_edge(perm[a] as usize, perm[i] as usize))
                    {
                        rec(g, i + 1, perm, out);
                    }
                    perm.swap(i, j);
                }
            }
            rec(g, 0, &mut perm, &mut out);
            out
        }
        let hosts = ["E?Bw", "FEh~W", "ECxw", "Dhc", "E@QO", "E?~o"];
        for hs in hosts {
            let b = Graph::from_graph6(hs).unwrap();
            let autos = brute_autos(&b);
            for y in [
                Graph::path(3),
                Graph::complete(2),
                Graph::cycle(4),
                Graph::empty(2),
                Graph::star(3),
            ] {
                let p = Probe::new(&y).unwrap();
                let r = analyse(&p, &b, &AnalyseOpts::default());
                assert_eq!(r.aut_size, autos.len() as u128, "{hs}");
                let copies = crate::copies::all_copies(&p, &p.work_graph(&b));
                assert_eq!(r.ncopies, copies.len() as u128, "{hs}");
                // (T): orbit of one copy under all autos covers all copies
                if let Some((s0, _)) = copies.first() {
                    let mut orb: std::collections::HashSet<Vec<usize>> = Default::default();
                    for a in &autos {
                        let mut s: Vec<usize> = s0.iter().map(|&x| a[x] as usize).collect();
                        s.sort_unstable();
                        orb.insert(s);
                    }
                    assert_eq!(r.t, orb.len() == copies.len(), "{hs}");
                    // C1: copies cover everything
                    let mut cov = vec![false; b.n()];
                    for (s, _) in &copies {
                        for &x in s {
                            cov[x] = true;
                        }
                    }
                    assert_eq!(r.c1, cov.iter().all(|&c| c), "{hs}");
                }
            }
        }
    }
}
