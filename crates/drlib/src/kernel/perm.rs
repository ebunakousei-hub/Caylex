//! Compatibility permutations and groups backed by the Caylex BSGS engine.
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

use caylex_bsgs::PermutationGroup as CaylexGroup;
use caylex_permutation::Permutation as CaylexPermutation;
use std::sync::OnceLock;

#[derive(Clone, Debug)]
pub struct PermGroup {
    n: usize,
    gens: Vec<Perm>,
    engine: OnceLock<CaylexGroup>,
    // Compatibility presentation only. Saturated values are never divided to
    // infer subgroup orders; the engine retains arbitrary-precision orders.
    order_hint: Option<u128>,
}
impl PermGroup {
    pub fn trivial(n: usize) -> Self {
        Self {
            n,
            gens: vec![],
            engine: OnceLock::new(),
            order_hint: Some(1),
        }
    }
    pub fn new(n: usize, gens: Vec<Perm>) -> Self {
        let gens = gens
            .into_iter()
            .filter(|p| {
                assert_eq!(p.len(), n, "generator degree mismatch");
                assert!(
                    CaylexPermutation::new(p.clone()).is_ok(),
                    "invalid generator images"
                );
                !is_identity(p)
            })
            .collect();
        Self {
            n,
            gens,
            engine: OnceLock::new(),
            order_hint: None,
        }
    }
    pub fn with_known_order(n: usize, gens: Vec<Perm>, order: u128) -> Self {
        let mut group = Self::new(n, gens);
        group.order_hint = Some(order);
        group
    }
    pub(crate) fn engine(&self) -> &CaylexGroup {
        self.engine.get_or_init(|| {
            let generators = self
                .gens
                .iter()
                .map(|p| CaylexPermutation::new(p.clone()).expect("validated generator"))
                .collect();
            CaylexGroup::new(self.n, generators).expect("validated group")
        })
    }
    pub(crate) fn from_engine(group: CaylexGroup) -> Self {
        let n = group.degree();
        let gens = group.generators().map(|p| p.images().to_vec()).collect();
        let order_hint = Some(group.order().to_u128().unwrap_or(u128::MAX));
        let engine = OnceLock::from(group);
        Self {
            n,
            gens,
            engine,
            order_hint,
        }
    }
    pub fn degree(&self) -> usize {
        self.n
    }
    pub fn generators(&self) -> &[Perm] {
        &self.gens
    }
    pub fn base(&self) -> Vec<u32> {
        self.engine().base().to_vec()
    }
    /// Legacy presentation, saturating at u128::MAX. Internal orders are exact.
    pub fn order(&self) -> u128 {
        self.order_hint
            .unwrap_or_else(|| self.engine().order().to_u128().unwrap_or(u128::MAX))
    }
    pub fn is_trivial(&self) -> bool {
        self.gens.is_empty()
    }
    pub fn contains(&self, p: &[u32]) -> bool {
        if p.len() != self.n {
            return false;
        }
        let Ok(p) = CaylexPermutation::new(p.to_vec()) else {
            return false;
        };
        self.engine().contains(&p).expect("matching degrees")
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

    pub fn elements(&self, limit: usize) -> Option<Vec<Perm>> {
        if self.order() > limit as u128 {
            return None;
        }
        self.engine()
            .elements(limit)
            .expect("valid group")
            .map(|elements| elements.into_iter().map(|p| p.images().to_vec()).collect())
    }
    pub fn stabilizer(&self, pt: usize) -> Self {
        assert!(pt < self.n, "stabilizer point outside domain");
        Self::from_engine(
            self.engine()
                .point_stabilizer(pt as u32)
                .expect("validated point"),
        )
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
