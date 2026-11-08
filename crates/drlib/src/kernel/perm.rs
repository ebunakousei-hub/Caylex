//! Permutations and permutation groups (deterministic Schreier–Sims).
//!
//! Permutations act on the right as in GAP: `x^(a*b) = (x^a)^b`, and
//! `mul(a, b)` is "first `a`, then `b`".  This is the convention used by the
//! original drlib, so group data can be exchanged without conversion.

pub type Perm = Vec<u32>;

pub fn identity(n: usize) -> Perm {
    (0..n as u32).collect()
}
pub fn is_identity(p: &[u32]) -> bool {
    p.iter().enumerate().all(|(i, &x)| x as usize == i)
}
/// `a * b`: first `a`, then `b`.
#[inline]
pub fn mul(a: &[u32], b: &[u32]) -> Perm {
    a.iter().map(|&x| b[x as usize]).collect()
}
pub fn inverse(a: &[u32]) -> Perm {
    let mut r = vec![0u32; a.len()];
    for (i, &x) in a.iter().enumerate() {
        r[x as usize] = i as u32;
    }
    r
}
/// `b^-1 * a * b` (conjugate of `a` by `b`, GAP's `a^b`).
pub fn conj(a: &[u32], b: &[u32]) -> Perm {
    mul(&mul(&inverse(b), a), b)
}
pub fn first_moved(p: &[u32]) -> Option<usize> {
    p.iter()
        .enumerate()
        .find(|(i, x)| **x as usize != *i)
        .map(|(i, _)| i)
}

const NONE: u32 = u32::MAX;

#[derive(Clone, Debug)]
struct Level {
    base: u32,
    gens: Vec<Perm>,
    orbit: Vec<u32>,
    par: Vec<u32>, // parent point in the Schreier tree (NONE if not in orbit)
    via: Vec<u32>, // index into gens
}

impl Level {
    fn recompute(&mut self, n: usize) {
        self.orbit.clear();
        self.par.clear();
        self.par.resize(n, NONE);
        self.via.clear();
        self.via.resize(n, NONE);
        self.orbit.push(self.base);
        self.par[self.base as usize] = self.base;
        let mut i = 0;
        while i < self.orbit.len() {
            let p = self.orbit[i];
            i += 1;
            for (gi, g) in self.gens.iter().enumerate() {
                let q = g[p as usize];
                if self.par[q as usize] == NONE {
                    self.par[q as usize] = p;
                    self.via[q as usize] = gi as u32;
                    self.orbit.push(q);
                }
            }
        }
    }
    #[inline]
    fn contains(&self, p: u32) -> bool {
        self.par[p as usize] != NONE
    }
    /// All coset representatives `u_β` (indexed like `orbit`) and their inverses.
    fn reps(&self, n: usize) -> (Vec<Perm>, Vec<Perm>) {
        let mut idx = vec![0usize; n];
        for (i, &p) in self.orbit.iter().enumerate() {
            idx[p as usize] = i;
        }
        let mut u: Vec<Perm> = Vec::with_capacity(self.orbit.len());
        for (i, &p) in self.orbit.iter().enumerate() {
            if i == 0 {
                u.push(identity(n));
            } else {
                let parent = idx[self.par[p as usize] as usize];
                u.push(mul(&u[parent], &self.gens[self.via[p as usize] as usize]));
            }
        }
        let ui = u.iter().map(|x| inverse(x)).collect();
        (u, ui)
    }
}

#[derive(Clone, Debug)]
pub struct PermGroup {
    n: usize,
    gens: Vec<Perm>,
    /// Stabilizer chain, built on first use (`orbits`, `generators` and a
    /// supplied `order_hint` never need it).
    chain: std::sync::OnceLock<Vec<Level>>,
    order_hint: Option<u128>,
}

impl PermGroup {
    pub fn trivial(n: usize) -> Self {
        PermGroup {
            n,
            gens: vec![],
            chain: std::sync::OnceLock::new(),
            order_hint: Some(1),
        }
    }

    pub fn new(n: usize, gens: Vec<Perm>) -> Self {
        let mut proper = Vec::new();
        for p in gens {
            assert_eq!(p.len(), n, "generator degree mismatch");
            if !is_identity(&p) {
                proper.push(p);
            }
        }
        PermGroup {
            n,
            gens: proper,
            chain: std::sync::OnceLock::new(),
            order_hint: None,
        }
    }

    /// Like [`PermGroup::new`] when the order is already known exactly (for
    /// example from an individualization-refinement search tree); the
    /// stabilizer chain is then built only if a membership or enumeration
    /// query needs it.
    pub fn with_known_order(n: usize, gens: Vec<Perm>, order: u128) -> Self {
        let mut g = PermGroup::new(n, gens);
        g.order_hint = Some(order);
        g
    }

    fn levels(&self) -> &Vec<Level> {
        self.chain
            .get_or_init(|| Self::schreier_sims(self.n, &self.gens))
    }

    pub fn degree(&self) -> usize {
        self.n
    }
    /// The generating set the group was built from.
    pub fn generators(&self) -> &[Perm] {
        &self.gens
    }
    pub fn base(&self) -> Vec<u32> {
        self.levels().iter().map(|l| l.base).collect()
    }
    /// Group order, saturating at `u128::MAX`.
    pub fn order(&self) -> u128 {
        self.order_hint.unwrap_or_else(|| {
            self.levels()
                .iter()
                .fold(1u128, |a, l| a.saturating_mul(l.orbit.len() as u128))
        })
    }
    pub fn is_trivial(&self) -> bool {
        self.gens.is_empty()
    }

    /// Sift `h` through levels `from..`; returns the residue and the level of failure.
    fn sift_levels(levels: &[Level], mut h: Perm, from: usize) -> (Perm, usize) {
        for l in from..levels.len() {
            let lv = &levels[l];
            let g = h[lv.base as usize];
            if !lv.contains(g) {
                return (h, l);
            }
            // h <- h * u_g^{-1}: walk the tree from g down to the base point.
            let mut cur = g;
            while cur != lv.base {
                let p = lv.par[cur as usize];
                let s = &lv.gens[lv.via[cur as usize] as usize];
                // u_cur = u_p * s, so u_cur^{-1} = s^{-1} * u_p^{-1}; peel s^{-1} first.
                h = mul(&h, &inverse(s));
                cur = p;
            }
        }
        (h, levels.len())
    }

    pub fn contains(&self, p: &[u32]) -> bool {
        if p.len() != self.n {
            return false;
        }
        let (r, _) = Self::sift_levels(self.levels(), p.to_vec(), 0);
        is_identity(&r)
    }

    fn schreier_sims(n: usize, gens: &[Perm]) -> Vec<Level> {
        let mut levels: Vec<Level> = Vec::new();
        // Choose a base so that every generator moves a base point.
        let mut base: Vec<u32> = Vec::new();
        for g in gens {
            if base.iter().all(|&b| g[b as usize] == b) {
                base.push(first_moved(g).unwrap() as u32);
            }
        }
        for &b in &base {
            levels.push(Level {
                base: b,
                gens: vec![],
                orbit: vec![],
                par: vec![],
                via: vec![],
            });
        }
        for g in gens {
            let top = base.iter().position(|&b| g[b as usize] != b).unwrap();
            for lv in levels.iter_mut().take(top + 1) {
                lv.gens.push(g.clone());
            }
        }
        for lv in levels.iter_mut() {
            lv.recompute(n);
        }
        let mut i = levels.len();
        while i > 0 {
            i -= 1;
            let (u, ui) = levels[i].reps(n);
            let orbit = levels[i].orbit.clone();
            let mut idx = vec![0usize; n];
            for (k, &p) in orbit.iter().enumerate() {
                idx[p as usize] = k;
            }
            let ngens = levels[i].gens.len();
            let mut bad: Option<(Perm, usize)> = None;
            'scan: for (k, _) in orbit.iter().enumerate() {
                for gi in 0..ngens {
                    let s = levels[i].gens[gi].clone();
                    let img = s[orbit[k] as usize];
                    let t = idx[img as usize];
                    let h = mul(&mul(&u[k], &s), &ui[t]);
                    if is_identity(&h) {
                        continue;
                    }
                    let (res, j) = Self::sift_levels(&levels, h, i + 1);
                    if !is_identity(&res) {
                        bad = Some((res, j));
                        break 'scan;
                    }
                }
            }
            if let Some((res, j)) = bad {
                if j == levels.len() {
                    let b = first_moved(&res).unwrap() as u32;
                    levels.push(Level {
                        base: b,
                        gens: vec![],
                        orbit: vec![],
                        par: vec![],
                        via: vec![],
                    });
                }
                for l in 0..=j.min(levels.len() - 1) {
                    levels[l].gens.push(res.clone());
                    levels[l].recompute(n);
                }
                i = j + 1;
            }
        }
        levels
    }

    pub fn orbits(&self) -> Vec<Vec<usize>> {
        let mut uf: Vec<usize> = (0..self.n).collect();
        fn find(uf: &mut [usize], mut a: usize) -> usize {
            while uf[a] != a {
                uf[a] = uf[uf[a]];
                a = uf[a];
            }
            a
        }
        for g in &self.gens {
            for (a, &b) in g.iter().enumerate() {
                let (ra, rb) = (find(&mut uf, a), find(&mut uf, b as usize));
                if ra != rb {
                    uf[ra.max(rb)] = ra.min(rb);
                }
            }
        }
        let mut map = std::collections::BTreeMap::<usize, Vec<usize>>::new();
        for a in 0..self.n {
            let r = find(&mut uf, a);
            map.entry(r).or_default().push(a);
        }
        map.into_values().collect()
    }

    /// Orbit id of every point (ids are consecutive, ordered by smallest member).
    pub fn orbit_ids(&self) -> Vec<usize> {
        let mut id = vec![0; self.n];
        for (i, o) in self.orbits().iter().enumerate() {
            for &x in o {
                id[x] = i;
            }
        }
        id
    }

    /// All elements, or `None` if the order exceeds `limit`.
    pub fn elements(&self, limit: usize) -> Option<Vec<Perm>> {
        if self.order() > limit as u128 {
            return None;
        }
        let mut list = vec![identity(self.n)];
        let levels = self.levels();
        for l in (0..levels.len()).rev() {
            let (u, _) = levels[l].reps(self.n);
            let mut next = Vec::with_capacity(list.len() * u.len());
            for x in &list {
                for a in &u {
                    next.push(mul(x, a));
                }
            }
            list = next;
        }
        Some(list)
    }

    /// Point stabilizer via Schreier generators (new group, own base).
    pub fn stabilizer(&self, pt: usize) -> PermGroup {
        let n = self.n;
        let mut par = vec![NONE; n];
        let mut via = vec![NONE; n];
        let mut orbit = vec![pt as u32];
        par[pt] = pt as u32;
        let mut i = 0;
        while i < orbit.len() {
            let p = orbit[i];
            i += 1;
            for (gi, g) in self.gens.iter().enumerate() {
                let q = g[p as usize];
                if par[q as usize] == NONE {
                    par[q as usize] = p;
                    via[q as usize] = gi as u32;
                    orbit.push(q);
                }
            }
        }
        let mut idx = vec![0usize; n];
        for (k, &p) in orbit.iter().enumerate() {
            idx[p as usize] = k;
        }
        let mut u: Vec<Perm> = Vec::with_capacity(orbit.len());
        for (k, &p) in orbit.iter().enumerate() {
            if k == 0 {
                u.push(identity(n));
            } else {
                u.push(mul(
                    &u[idx[par[p as usize] as usize]],
                    &self.gens[via[p as usize] as usize],
                ));
            }
        }
        // |G_pt| = |G| / |pt^G|: stop as soon as the Schreier generators reach it
        let target = self.order() / orbit.len() as u128;
        let mut sgens: Vec<Perm> = Vec::new();
        let mut cur = PermGroup::trivial(n);
        'outer: for (k, &p) in orbit.iter().enumerate() {
            for s in &self.gens {
                if cur.order() == target {
                    break 'outer;
                }
                let t = idx[s[p as usize] as usize];
                let h = mul(&mul(&u[k], s), &inverse(&u[t]));
                if !is_identity(&h) && !cur.contains(&h) {
                    sgens.push(h);
                    cur = PermGroup::new(n, sgens.clone());
                }
            }
        }
        debug_assert_eq!(cur.order(), target);
        PermGroup::with_known_order(n, cur.gens, target)
    }
}

/// Enumerate the subgroup generated by `gens` as a closed set of permutations
/// (breadth-first); for small groups such as `Aut(Y)` with `Y` a probe.
pub fn closure(n: usize, gens: &[Perm], limit: usize) -> Option<Vec<Perm>> {
    let mut seen = std::collections::HashSet::new();
    let id = identity(n);
    let mut list = vec![id.clone()];
    seen.insert(id);
    let mut i = 0;
    while i < list.len() {
        for g in gens {
            let p = mul(&list[i], g);
            if seen.insert(p.clone()) {
                if list.len() >= limit {
                    return None;
                }
                list.push(p);
            }
        }
        i += 1;
    }
    Some(list)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym_gens(n: usize) -> Vec<Perm> {
        let mut c: Perm = (1..n as u32).collect();
        c.push(0);
        let mut t = identity(n);
        t.swap(0, 1);
        vec![c, t]
    }

    #[test]
    fn symmetric_group_orders() {
        for (n, f) in [(3, 6u128), (5, 120), (8, 40320)] {
            let g = PermGroup::new(n, sym_gens(n));
            assert_eq!(g.order(), f);
            assert_eq!(g.elements(100_000).unwrap().len() as u128, f);
        }
        let g = PermGroup::new(7, sym_gens(7));
        assert!(g.contains(&[6, 5, 4, 3, 2, 1, 0]));
        let s = g.stabilizer(2);
        assert_eq!(s.order(), 720);
        assert!(s.contains(&[1, 0, 2, 3, 4, 5, 6]));
        assert!(!s.contains(&[0, 1, 3, 2, 4, 5, 6]));
    }

    #[test]
    fn cyclic_and_dihedral() {
        let r: Perm = vec![1, 2, 3, 4, 5, 0];
        let s: Perm = vec![0, 5, 4, 3, 2, 1];
        let d = PermGroup::new(6, vec![r.clone(), s]);
        assert_eq!(d.order(), 12);
        assert_eq!(PermGroup::new(6, vec![r]).order(), 6);
        assert_eq!(d.orbits().len(), 1);
        assert_eq!(closure(6, d.generators(), 100).unwrap().len(), 12);
    }

    #[test]
    fn product_of_groups() {
        // S4 x S3 acting on 7 points.
        let mut gens = sym_gens(4)
            .into_iter()
            .map(|mut p| {
                p.extend(4..7);
                p
            })
            .collect::<Vec<_>>();
        for p in sym_gens(3) {
            let mut q: Perm = (0..4).collect();
            q.extend(p.iter().map(|x| x + 4));
            gens.push(q);
        }
        assert_eq!(PermGroup::new(7, gens).order(), 24 * 6);
    }
}
