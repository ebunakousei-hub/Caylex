//! Targeted search by coset construction (port of the mathematics of
//! `drlib/lib/coset.g`, `groups.g`, `c/drcoset.c`, `c/drtuple.h`).
//!
//! **Completeness argument** (from `coset.g`).  Let `B` realize `(Y, H, pi)`,
//! `A = Aut(B)`, `S0` a copy, `f0 : Y -> S0`, `K = A_{S0}` and `phi : K -> H`
//! its (surjective) action on `S0`.  For each block `beta` of `pi` pick
//! `y_beta` and let `P_beta = A_{f0(y_beta)}`.  Then
//! 1. `V(B) = ⊔_beta P_beta \ A` (right cosets);
//! 2. `f0(y) = P_beta t_y`, compatible with `K`: `f0(y)^k = f0(y^phi(k))`, and for
//!    each `H`-orbit `O` with representative `y_O`:
//!    `K ∩ t^{-1} P_beta t = phi^{-1}(H_{y_O})`;
//! 3. `E(B)` is a union of `A`-orbitals containing the orbitals of `f0(E(Y))`,
//!    avoiding those of `f0(non-edges)`; the remaining *free* orbitals are arbitrary.
//!
//! Conversely every `(G, K, phi, P_beta, t_O, free orbitals)` yields a graph by
//! the same recipe, and with `G = Aut(B)` every realization occurs.  Searching
//! small groups `G` first is therefore a systematic search over realizations
//! with small automorphism group.
//!
//! Differences from drlib: the group list is supplied by the caller or by
//! [`default_groups`](super::groups::default_groups) (GAP's SmallGroups library is not available); subgroup
//! tables, epimorphisms `K -> H` and double cosets are computed here directly
//! from element/multiplication tables (`|G| <= 1024`).  Every candidate graph is
//! decided exactly by [`analyse`], so a reported hit is a verified realization.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use anyhow::{Result, ensure};

use super::analyse::{AnalyseOpts, analyse};
use super::aut::{automorphism_group, automorphism_group_layers, canonical_form_with_aut};
use super::copies::Probe;
use super::dpll::{self, FreeOrbitals, Side, set_orbit};
use super::gprofile::{g_profile_ok, vertex_orbits};
use super::graph::Graph;
use super::perm::{Perm, PermGroup, identity, mul};
use super::types::{Mode, Type, types_match};

// ------------------------------------------------------------------ finite group tables

#[derive(Clone, Debug)]
pub struct FinGroup {
    pub name: String,
    pub deg: usize,
    pub elems: Vec<Perm>,
    mulx: Vec<u16>,
    invx: Vec<u16>,
    pub id: usize,
    pub gens: Vec<usize>,
}

impl FinGroup {
    pub fn from_perm_gens(name: &str, deg: usize, gens: &[Perm], cap: usize) -> Result<FinGroup> {
        let g = PermGroup::new(deg, gens.to_vec());
        let mut elems = g
            .elements(cap)
            .ok_or_else(|| anyhow::anyhow!("group {name} has more than {cap} elements"))?;
        elems.sort();
        let m = elems.len();
        let index: HashMap<&Perm, usize> = elems.iter().enumerate().map(|(i, e)| (e, i)).collect();
        let mut mulx = vec![0u16; m * m];
        for a in 0..m {
            for b in 0..m {
                mulx[a * m + b] = index[&mul(&elems[a], &elems[b])] as u16;
            }
        }
        let id = index[&identity(deg)];
        let mut invx = vec![0u16; m];
        for a in 0..m {
            for b in 0..m {
                if mulx[a * m + b] as usize == id {
                    invx[a] = b as u16;
                }
            }
        }
        let gi = gens
            .iter()
            .filter(|p| !super::perm::is_identity(p))
            .map(|p| index[p])
            .collect();
        Ok(FinGroup {
            name: name.to_string(),
            deg,
            elems,
            mulx,
            invx,
            id,
            gens: gi,
        })
    }
    pub fn order(&self) -> usize {
        self.elems.len()
    }
    #[inline]
    pub fn mul(&self, a: usize, b: usize) -> usize {
        self.mulx[a * self.elems.len() + b] as usize
    }
    #[inline]
    pub fn inv(&self, a: usize) -> usize {
        self.invx[a] as usize
    }
    pub fn closure(&self, gens: &[usize]) -> Vec<usize> {
        let mut inn = vec![false; self.order()];
        inn[self.id] = true;
        let mut list = vec![self.id];
        let mut i = 0;
        while i < list.len() {
            for &g in gens {
                let x = self.mul(list[i], g);
                if !inn[x] {
                    inn[x] = true;
                    list.push(x);
                }
            }
            i += 1;
        }
        list.sort_unstable();
        list
    }
    pub fn elem_order(&self, a: usize) -> usize {
        let (mut x, mut o) = (a, 1);
        while x != self.id {
            x = self.mul(x, a);
            o += 1;
        }
        o
    }
}

#[derive(Clone, Debug)]
pub struct Subgroup {
    pub elems: Vec<usize>,
    pub bits: Vec<u64>,
    pub gens: Vec<usize>,
}

fn bits_of(m: usize, els: &[usize]) -> Vec<u64> {
    let mut b = vec![0u64; m.div_ceil(64)];
    for &e in els {
        b[e >> 6] |= 1 << (e & 63);
    }
    b
}

/// All subgroups of `g` (as sorted element lists) with a generating set each.
pub fn all_subgroups(g: &FinGroup, max: usize) -> Result<Vec<Subgroup>> {
    let m = g.order();
    let mut cyc: Vec<Subgroup> = Vec::new();
    let mut seen: HashSet<Vec<u64>> = HashSet::new();
    for a in 0..m {
        let els = g.closure(&[a]);
        let bits = bits_of(m, &els);
        if seen.insert(bits.clone()) {
            cyc.push(Subgroup {
                elems: els,
                bits,
                gens: if a == g.id { vec![] } else { vec![a] },
            });
        }
    }
    let mut subs: Vec<Subgroup> = vec![cyc.iter().find(|c| c.elems.len() == 1).unwrap().clone()];
    let mut all: HashSet<Vec<u64>> = HashSet::new();
    all.insert(subs[0].bits.clone());
    let mut i = 0;
    while i < subs.len() {
        for c in &cyc {
            if c.elems
                .iter()
                .all(|&e| subs[i].bits[e >> 6] >> (e & 63) & 1 == 1)
            {
                continue;
            }
            let mut gens = subs[i].gens.clone();
            gens.extend(&c.gens);
            let els = g.closure(&gens);
            let bits = bits_of(m, &els);
            if all.insert(bits.clone()) {
                ensure!(subs.len() < max, "more than {max} subgroups in {}", g.name);
                subs.push(Subgroup {
                    elems: els,
                    bits,
                    gens,
                });
            }
        }
        i += 1;
    }
    subs.sort_by_key(|s| (s.elems.len(), s.bits.clone()));
    Ok(subs)
}

/// Representatives of the `G`-conjugacy classes of subgroups.
pub fn subgroup_class_reps(g: &FinGroup, subs: &[Subgroup]) -> Vec<usize> {
    let m = g.order();
    let index: HashMap<&Vec<u64>, usize> =
        subs.iter().enumerate().map(|(i, s)| (&s.bits, i)).collect();
    let mut done = vec![false; subs.len()];
    let mut reps = Vec::new();
    for i in 0..subs.len() {
        if done[i] {
            continue;
        }
        reps.push(i);
        for c in 0..m {
            let ci = g.inv(c);
            let conj: Vec<usize> = subs[i]
                .elems
                .iter()
                .map(|&e| g.mul(g.mul(ci, e), c))
                .collect();
            done[index[&bits_of(m, &conj)]] = true;
        }
    }
    reps
}

/// `DR_CyclicDegree`: the smallest degree of a faithful permutation
/// representation of the cyclic group of order `o` (sum of its prime-power factors).
pub fn cyclic_degree(o: usize) -> usize {
    let (mut o, mut s, mut p) = (o, 0, 2);
    while o > 1 {
        if o % p == 0 {
            let mut q = 1;
            while o % p == 0 {
                o /= p;
                q *= p;
            }
            s += q;
        }
        p += 1;
    }
    s
}

/// `DR_DegreeLowerBound`: no faithful action of `g` on fewer points exists
/// (an element of order `o` needs `cyclic_degree(o)` points).
pub fn degree_lower_bound(g: &FinGroup) -> usize {
    (0..g.order())
        .map(|a| cyclic_degree(g.elem_order(a)))
        .max()
        .unwrap_or(0)
}

pub fn is_abelian(g: &FinGroup) -> bool {
    g.gens
        .iter()
        .all(|&a| g.gens.iter().all(|&b| g.mul(a, b) == g.mul(b, a)))
}

/// Is `s` normal in `g`?
pub fn is_normal(g: &FinGroup, s: &Subgroup) -> bool {
    g.gens.iter().all(|&x| {
        let xi = g.inv(x);
        s.gens.iter().all(|&e| {
            let c = g.mul(g.mul(xi, e), x);
            s.bits[c >> 6] >> (c & 63) & 1 == 1
        })
    })
}

/// `DR_NonNormalBlocks`: blocks `beta` of `pi` such that some `h in H` fixes a
/// point of `beta` and moves another.  In a realization where `G` is transitive
/// on the copies, the point stabilizer of such a block is not normal in `G`
/// (`h` is induced by `g in G_{f0(y)} \ G_{f0(z)}`, and `G_{f0(z)}` is a
/// conjugate of `G_{f0(y)}`).
pub fn non_normal_blocks(t: &Type) -> Vec<usize> {
    let hel = t.h.elements(usize::MAX).unwrap();
    t.blocks()
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            hel.iter().any(|h| {
                b.iter().any(|&y| h[y] as usize == y) && b.iter().any(|&z| h[z] as usize != z)
            })
        })
        .map(|(i, _)| i)
        .collect()
}

/// `DR_GroupQuickOK`: cheap reasons why `g` cannot give a host for `t` with at
/// most `max_vertices` vertices: `|H|` must divide `|G|`, `g` must act
/// faithfully on at most `max_vertices` points, and (with `non_normal`) an
/// abelian group has no non-normal subgroup for the blocks that need one.
pub fn group_quick_ok(g: &FinGroup, t: &Type, max_vertices: usize, non_normal: bool) -> bool {
    if g.order() as u128 % t.h.order() != 0 {
        return false;
    }
    if non_normal && !non_normal_blocks(t).is_empty() && is_abelian(g) {
        return false;
    }
    degree_lower_bound(g) <= max_vertices
}

/// Right cosets `P g`: (coset index of each element, number of cosets, representatives).
pub fn right_cosets(g: &FinGroup, p: &Subgroup) -> (Vec<u32>, Vec<usize>) {
    let m = g.order();
    let mut of = vec![u32::MAX; m];
    let mut reps = Vec::new();
    for x in 0..m {
        if of[x] != u32::MAX {
            continue;
        }
        let c = reps.len() as u32;
        reps.push(x);
        for &q in &p.elems {
            of[g.mul(q, x)] = c;
        }
    }
    (of, reps)
}

// ------------------------------------------------------------------ epimorphisms

/// All surjective homomorphisms `K -> H` (as image indices into `hel`, one per
/// element of `k.elems`).  `limit` bounds the number returned.
pub fn epimorphisms(g: &FinGroup, k: &Subgroup, hel: &[Perm], limit: usize) -> Vec<Vec<usize>> {
    let hidx: HashMap<&Perm, usize> = hel.iter().enumerate().map(|(i, e)| (e, i)).collect();
    let deg = hel[0].len();
    let hid = hidx[&identity(deg)];
    let horder: Vec<usize> = hel
        .iter()
        .map(|h| {
            let (mut x, mut o) = (h.clone(), 1);
            while !super::perm::is_identity(&x) {
                x = mul(&x, h);
                o += 1;
            }
            o
        })
        .collect();
    let mut kpos = vec![usize::MAX; g.order()];
    for (i, &e) in k.elems.iter().enumerate() {
        kpos[e] = i;
    }
    let gens = &k.gens;
    let gorder: Vec<usize> = gens.iter().map(|&x| g.elem_order(x)).collect();
    let mut out = Vec::new();
    let mut chosen: Vec<usize> = Vec::new();

    // consistency of the partial map on <g_1..g_j>
    fn bfs(
        g: &FinGroup,
        k: &Subgroup,
        kpos: &[usize],
        gens: &[usize],
        imgs: &[usize],
        hel: &[Perm],
        hidx: &HashMap<&Perm, usize>,
        hid: usize,
    ) -> Option<Vec<usize>> {
        let mut phi = vec![usize::MAX; k.elems.len()];
        phi[kpos[g.id]] = hid;
        let mut queue = vec![g.id];
        let mut qi = 0;
        while qi < queue.len() {
            let x = queue[qi];
            qi += 1;
            for (gi, &gg) in gens.iter().enumerate() {
                let y = g.mul(x, gg);
                let target = hidx[&mul(&hel[phi[kpos[x]]], &hel[imgs[gi]])];
                let py = &mut phi[kpos[y]];
                if *py == usize::MAX {
                    *py = target;
                    queue.push(y);
                } else if *py != target {
                    return None;
                }
            }
        }
        Some(phi)
    }

    #[allow(clippy::too_many_arguments)]
    fn rec(
        g: &FinGroup,
        k: &Subgroup,
        kpos: &[usize],
        gens: &[usize],
        gorder: &[usize],
        hel: &[Perm],
        hidx: &HashMap<&Perm, usize>,
        horder: &[usize],
        hid: usize,
        chosen: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
        limit: usize,
    ) {
        if out.len() >= limit {
            return;
        }
        let j = chosen.len();
        if j == gens.len() {
            let phi = bfs(g, k, kpos, gens, chosen, hel, hidx, hid).unwrap();
            let mut seen = vec![false; hel.len()];
            for &p in &phi {
                seen[p] = true;
            }
            if seen.iter().all(|&s| s) {
                out.push(phi);
            }
            return;
        }
        for h in 0..hel.len() {
            if gorder[j] % horder[h] != 0 {
                continue;
            }
            chosen.push(h);
            if bfs(g, k, kpos, &gens[..=j], chosen, hel, hidx, hid).is_some() {
                rec(
                    g, k, kpos, gens, gorder, hel, hidx, horder, hid, chosen, out, limit,
                );
            }
            chosen.pop();
        }
    }
    rec(
        g,
        k,
        &kpos,
        gens,
        &gorder,
        hel,
        &hidx,
        &horder,
        hid,
        &mut chosen,
        &mut out,
        limit,
    );
    out
}

/// Elements `a` of `Aut(Y)` that preserve the partition `pi` and normalize `H`:
/// relabelling the probe by such an `a` fixes the type, so `phi` and
/// `a^-1 phi a` give isomorphic constructions.
pub fn type_symmetries(p: &Probe, t: &Type) -> Vec<Perm> {
    let Some(elems) = p.aut_elems.as_ref() else {
        return vec![];
    };
    let k = p.k;
    elems
        .iter()
        .filter(|a| {
            let pres = (0..k).all(|y| {
                (0..k).all(|z| (t.pi[y] == t.pi[z]) == (t.pi[a[y] as usize] == t.pi[a[z] as usize]))
            });
            pres && t
                .h
                .generators()
                .iter()
                .all(|h| t.h.contains(&super::perm::conj(h, a)))
        })
        .cloned()
        .collect()
}

/// Keep one epimorphism from each orbit of the equivalences
/// `phi ~ phi o inn(n)` (`n` in `N_G(K)`) and `phi ~ c_a o phi` (`a` in `nsym`).
/// Every discarded `phi` yields graphs isomorphic to those of its representative.
pub fn reduce_epis(
    g: &FinGroup,
    k: &Subgroup,
    hel: &[Perm],
    phis: Vec<Vec<usize>>,
    nsym: &[Perm],
    autos: Option<&[Vec<usize>]>,
) -> Vec<Vec<usize>> {
    if phis.len() <= 1 {
        return phis;
    }
    let m = g.order();
    let kpos: HashMap<usize, usize> = k.elems.iter().enumerate().map(|(i, &e)| (e, i)).collect();
    // maps of G fixing K: inner conjugations, or all of Aut(G) when known
    let stabilizing: Vec<Vec<usize>> = match autos {
        Some(al) => al
            .iter()
            .filter(|a| k.elems.iter().all(|&e| kpos.contains_key(&a[e])))
            .cloned()
            .collect(),
        None => (0..m)
            .filter(|&n| {
                let ni = g.inv(n);
                k.elems
                    .iter()
                    .all(|&e| kpos.contains_key(&g.mul(g.mul(ni, e), n)))
            })
            .map(|n| {
                let ni = g.inv(n);
                (0..m).map(|e| g.mul(g.mul(n, e), ni)).collect()
            })
            .collect(),
    };
    let hidx: HashMap<&Perm, usize> = hel.iter().enumerate().map(|(i, e)| (e, i)).collect();
    let pidx: HashMap<&Vec<usize>, usize> = phis.iter().enumerate().map(|(i, e)| (e, i)).collect();
    let mut uf: Vec<usize> = (0..phis.len()).collect();
    fn find(uf: &mut [usize], mut x: usize) -> usize {
        while uf[x] != x {
            uf[x] = uf[uf[x]];
            x = uf[x];
        }
        x
    }
    let union = |uf: &mut Vec<usize>, a: usize, b: usize| {
        let (ra, rb) = (find(uf, a), find(uf, b));
        if ra != rb {
            uf[ra.max(rb)] = ra.min(rb);
        }
    };
    // conjugation maps of H by the type symmetries, as index permutations of hel
    let hmaps: Vec<Vec<usize>> = nsym
        .iter()
        .map(|a| hel.iter().map(|h| hidx[&super::perm::conj(h, a)]).collect())
        .collect();
    for (i, phi) in phis.iter().enumerate() {
        for a in &stabilizing {
            let img: Vec<usize> = k.elems.iter().map(|&e| phi[kpos[&a[e]]]).collect();
            if let Some(&j) = pidx.get(&img) {
                union(&mut uf, i, j);
            }
        }
        for hm in &hmaps {
            let img: Vec<usize> = phi.iter().map(|&x| hm[x]).collect();
            if let Some(&j) = pidx.get(&img) {
                union(&mut uf, i, j);
            }
        }
    }
    let mut keep = vec![];
    for (i, phi) in phis.into_iter().enumerate() {
        if find(&mut uf, i) == i {
            keep.push(phi);
        }
    }
    keep
}

/// `Aut(G)` as maps on element indices (all surjective endomorphisms of `G`),
/// for groups with at most `cap` elements; `None` if larger.
pub fn aut_maps(g: &FinGroup, cap: usize) -> Option<Vec<Vec<usize>>> {
    let m = g.order();
    if m > cap {
        return None;
    }
    let all: Vec<usize> = (0..m).collect();
    let whole = Subgroup {
        bits: bits_of(m, &all),
        elems: all,
        gens: g.gens.clone(),
    };
    Some(epimorphisms(g, &whole, &g.elems, 1_000_000))
}

/// Indices (into `classes`) of one `G`-class of subgroups per `Aut(G)`-orbit.
/// Automorphic subgroups give isomorphic constructions, so only these `K` need
/// be searched.
pub fn reduce_k_classes(
    g: &FinGroup,
    subs: &[Subgroup],
    classes: &[usize],
    autos: Option<&[Vec<usize>]>,
) -> Vec<usize> {
    let all: Vec<usize> = (0..classes.len()).collect();
    let Some(autos) = autos else { return all };
    let m = g.order();
    let index: HashMap<&Vec<u64>, usize> =
        subs.iter().enumerate().map(|(i, s)| (&s.bits, i)).collect();
    let mut class_of = vec![usize::MAX; subs.len()];
    for (ci, &rep) in classes.iter().enumerate() {
        for c in 0..m {
            let ci_inv = g.inv(c);
            let conj: Vec<usize> = subs[rep]
                .elems
                .iter()
                .map(|&e| g.mul(g.mul(ci_inv, e), c))
                .collect();
            class_of[index[&bits_of(m, &conj)]] = ci;
        }
    }
    let mut uf: Vec<usize> = all.clone();
    fn find(uf: &mut [usize], mut x: usize) -> usize {
        while uf[x] != x {
            uf[x] = uf[uf[x]];
            x = uf[x];
        }
        x
    }
    for ci in 0..classes.len() {
        for a in autos {
            let img: Vec<usize> = subs[classes[ci]].elems.iter().map(|&e| a[e]).collect();
            let cj = class_of[index[&bits_of(m, &img)]];
            let (x, y) = (find(&mut uf, ci), find(&mut uf, cj));
            if x != y {
                uf[x.max(y)] = x.min(y);
            }
        }
    }
    all.into_iter()
        .filter(|&ci| find(&mut uf, ci) == ci)
        .collect()
}

// ------------------------------------------------------------------ search

#[derive(Clone)]
pub struct CosetOpts {
    pub mode: Mode,
    /// Maximum number of host vertices.
    pub max_vertices: usize,
    /// Free orbitals added to the mandatory ones: `min_extra..=max_extra`.
    pub min_extra: usize,
    pub max_extra: usize,
    /// Also try "all free orbitals except a few".
    pub co_extra: bool,
    pub stop_at_first: bool,
    pub max_subgroups: usize,
    pub max_epis: usize,
    pub deadline: Option<Instant>,
    /// Upper bound on analysed candidate graphs.
    pub max_candidates: u64,
    /// drlib's `extraMode = "kill"`: free orbitals are added only in
    /// combinations that destroy every destroyable extra copy of the probe
    /// (the bare union of mandatory orbitals is always tried first).
    pub kill: bool,
    /// Random sampling (`DR_RandomTargetSearch`): `(subsets per configuration, inclusion percent)`.
    pub random: Option<(usize, u32)>,
    /// Largest `|K|/|H|` sampled by the random search.
    pub max_kernel: usize,
    /// Merge epimorphisms equivalent under `N_G(K)` and the type symmetries.
    pub reduce_phi: bool,
    /// Search only one `K` per `Aut(G)`-orbit of subgroup classes (groups up to `aut_cap` elements).
    pub reduce_aut: bool,
    pub aut_cap: usize,
    /// 2-closure admissibility: reject actions whose 2-closure merges vertex
    /// orbits (modes with `pi`) or whose set stabilizer acts on `S0` by more than `H`.
    pub closure: bool,
    /// Additionally require `|2-closure(G)| = |G|` (exhaustive search for `G = Aut(B)`).
    pub exact_closure: bool,
    /// `DR_GProfileOK`: before the exact analysis, reject candidates by (C1) and
    /// the (degree, copies-through) profile of the copies, computed on `G`-orbits.
    pub profile: bool,
    /// drlib's `exact` treatment of the free orbitals: keep only hosts on whose
    /// copies `G` is transitive (all realizations with `Aut(B) = G` stay) and
    /// find them by DPLL with learned clauses instead of enumerating subsets.
    pub dpll: bool,
    /// `nonNormal` (drlib `exact`): the point stabilizer of a block from
    /// [`non_normal_blocks`] must not be normal in `G`, and abelian groups are
    /// skipped for such types.  Valid for hosts where `G` is transitive on the copies.
    pub non_normal: bool,
    /// `spectatorOrbits`: extra `G`-orbits that contain no probe vertex.
    pub spectators: usize,
    /// `minVertices`: smallest host order.
    pub min_vertices: usize,
    /// `maxStabExt`: largest `|P_beta| / |Q_beta|` with `Q_beta = phi^{-1}(H_y)` (`y` in `beta`).
    pub max_stab_ext: Option<usize>,
}

impl CosetOpts {
    /// drlib's `exact = true`: DPLL over copy-clean hosts, non-normal
    /// stabilizers, and the exact 2-closure test (`G = Aut(B)` hosts only).
    pub fn exact(self) -> Self {
        CosetOpts {
            dpll: true,
            non_normal: true,
            exact_closure: true,
            ..self
        }
    }
}

impl Default for CosetOpts {
    fn default() -> Self {
        CosetOpts {
            mode: Mode::Dr1Plus,
            max_vertices: 40,
            min_extra: 0,
            max_extra: 1,
            co_extra: true,
            stop_at_first: true,
            max_subgroups: 20000,
            max_epis: 5000,
            deadline: None,
            max_candidates: u64::MAX,
            kill: true,
            random: None,
            max_kernel: 2,
            reduce_phi: true,
            reduce_aut: true,
            aut_cap: 96,
            closure: true,
            exact_closure: false,
            profile: true,
            dpll: false,
            non_normal: false,
            spectators: 0,
            min_vertices: 0,
            max_stab_ext: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Found {
    pub graph6: String,
    pub n: usize,
    pub aut_order: u128,
    pub group: String,
    pub extra_orbitals: usize,
}

#[derive(Clone, Debug, Default)]
pub struct CosetStats {
    pub configs: u64,
    pub graphs: u64,
    pub duplicates: u64,
    pub analysed: u64,
    pub unfaithful: u64,
    pub unkillable: u64,
    pub epis_raw: u64,
    pub k_raw: u64,
    pub closure_rejected: u64,
    pub closure_s0_rejected: u64,
    pub k_used: u64,
    pub epis_used: u64,
    pub samples: u64,
    /// Candidates rejected by the orbit profile pre-check (`DR_GProfileOK`).
    pub profile_rejected: u64,
    /// DPLL (`dpll`): hosts enumerated, clauses learned, copy-clean hosts tried.
    pub dpll_evaluations: u64,
    pub dpll_learned: u64,
    pub dpll_clean: u64,
    /// Groups skipped by [`group_quick_ok`].
    pub groups_skipped: u64,
    /// Stabilizer choices skipped by `non_normal`.
    pub normal_skipped: u64,
    pub timed_out: bool,
}

#[derive(Default)]
pub struct CosetOutcome {
    pub found: Vec<Found>,
    pub stats: CosetStats,
}

/// xorshift64* generator (deterministic given the seed).
#[derive(Clone)]
pub struct Rng(u64);
impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1)
    }
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

struct OrbitInfo {
    members: Vec<usize>,
    /// `phi^{-1}(H_{y_O})` as a bitset over the elements of `G`.
    pre: Vec<u64>,
    /// For each member, an index into `hel` of some `h` with `y_O^h = member`.
    hmap: Vec<usize>,
}

/// Everything about the `G`-set `⊔ P_beta \ G` that does not depend on the point choice.
struct ChoiceData {
    gens_act: Vec<Perm>,
    kid: Vec<usize>,
    norb: usize,
    /// One graph per orbital (the colour classes of the complete graph), when the closure is used.
    layers: Option<Vec<Graph>>,
}

fn pair_idx(a: usize, b: usize) -> usize {
    let (a, b) = if a < b { (a, b) } else { (b, a) };
    b * (b - 1) / 2 + a
}

struct Search<'a> {
    p: &'a Probe,
    t: &'a Type,
    opts: &'a CosetOpts,
    g: &'a FinGroup,
    seen: HashSet<Vec<u64>>,
    out: CosetOutcome,
    done: bool,
    rng: Option<Rng>,
    choice_cache: HashMap<Vec<usize>, Option<std::rc::Rc<ChoiceData>>>,
    /// `non_normal`: is the subgroup class `ci` normal, and the blocks needing a non-normal stabilizer.
    normal: Vec<bool>,
    nn_blocks: Vec<usize>,
}

impl<'a> Search<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        p: &'a Probe,
        t: &'a Type,
        opts: &'a CosetOpts,
        g: &'a FinGroup,
        out: CosetOutcome,
        rng: Option<Rng>,
        subs: &[Subgroup],
        classes: &[usize],
    ) -> Self {
        let (normal, nn_blocks) = if opts.non_normal {
            (
                classes.iter().map(|&i| is_normal(g, &subs[i])).collect(),
                non_normal_blocks(t),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        Search {
            p,
            t,
            opts,
            g,
            seen: HashSet::new(),
            out,
            done: false,
            rng,
            choice_cache: HashMap::new(),
            normal,
            nn_blocks,
        }
    }
}

/// Search for a host realizing `t` with a group `G` acting (`G <= Aut(B)`).
pub fn coset_search(
    p: &Probe,
    t: &Type,
    g: &FinGroup,
    opts: &CosetOpts,
    out: &mut CosetOutcome,
) -> Result<()> {
    ensure!(
        t.h.degree() == p.k,
        "type degree differs from the probe order"
    );
    if !group_quick_ok(g, t, opts.max_vertices, opts.non_normal) {
        out.stats.groups_skipped += 1;
        return Ok(());
    }
    let subs = all_subgroups(g, opts.max_subgroups)?;
    let classes = subgroup_class_reps(g, &subs);
    let hel = t.h.elements(usize::MAX).unwrap();
    let mut s = Search::new(p, t, opts, g, std::mem::take(out), None, &subs, &classes);
    let horder = hel.len();
    let nsym = type_symmetries(p, t);
    let autos = if opts.reduce_aut {
        aut_maps(g, opts.aut_cap)
    } else {
        None
    };
    let k_reps: Vec<usize> = reduce_k_classes(g, &subs, &classes, autos.as_deref());
    s.out.stats.k_raw += classes.len() as u64;
    s.out.stats.k_used += k_reps.len() as u64;
    for &kc in &k_reps {
        let ki = classes[kc];
        if s.done {
            break;
        }
        let k = &subs[ki];
        if k.elems.len() % horder != 0 {
            continue;
        }
        let raw = epimorphisms(g, k, &hel, opts.max_epis);
        let phis = if opts.reduce_phi {
            reduce_epis(g, k, &hel, raw.clone(), &nsym, autos.as_deref())
        } else {
            raw.clone()
        };
        s.out.stats.epis_raw += raw.len() as u64;
        s.out.stats.epis_used += phis.len() as u64;
        for phi in phis {
            if s.done {
                break;
            }
            s.with_phi(&subs, &classes, k, &hel, &phi)?;
        }
    }
    *out = s.out;
    Ok(())
}

impl Search<'_> {
    fn timeout(&mut self) -> bool {
        if let Some(d) = self.opts.deadline {
            if Instant::now() > d {
                self.out.stats.timed_out = true;
                self.done = true;
            }
        }
        self.done
    }

    fn with_phi(
        &mut self,
        subs: &[Subgroup],
        classes: &[usize],
        k: &Subgroup,
        hel: &[Perm],
        phi: &[usize],
    ) -> Result<()> {
        let g = self.g;
        let kpos: HashMap<usize, usize> =
            k.elems.iter().enumerate().map(|(i, &e)| (e, i)).collect();
        // a preimage in K of every element of H
        let mut section = vec![usize::MAX; hel.len()];
        for (i, &e) in k.elems.iter().enumerate() {
            if section[phi[i]] == usize::MAX {
                section[phi[i]] = e;
            }
        }
        let mut blocks = self.t.blocks();
        // spectator orbits: blocks without probe vertices
        blocks.extend((0..self.opts.spectators).map(|_| Vec::new()));
        let horbits = self.t.h.orbits();
        // per block: its H-orbits (representative y_O, stabiliser pre-image in K, members)
        let m = g.order();
        let mut block_orbits: Vec<Vec<OrbitInfo>> = Vec::new();
        for b in &blocks {
            let mut infos = Vec::new();
            for o in horbits.iter().filter(|o| b.contains(&o[0])) {
                let rep = o[0];
                let pre_els: Vec<usize> = k
                    .elems
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| hel[phi[*i]][rep] as usize == rep)
                    .map(|(_, &e)| e)
                    .collect();
                let hmap = o
                    .iter()
                    .map(|&y| (0..hel.len()).find(|&h| hel[h][rep] as usize == y).unwrap())
                    .collect();
                infos.push(OrbitInfo {
                    members: o.clone(),
                    pre: bits_of(m, &pre_els),
                    hmap,
                });
            }
            block_orbits.push(infos);
        }
        // choose P_beta for each block (class representatives), then t_O for each H-orbit
        let mut choice_p = vec![0usize; blocks.len()];
        self.choose_p(
            subs,
            classes,
            k,
            &kpos,
            &section,
            &blocks,
            &block_orbits,
            &mut choice_p,
            0,
            hel,
            phi,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn choose_p(
        &mut self,
        subs: &[Subgroup],
        classes: &[usize],
        k: &Subgroup,
        kpos: &HashMap<usize, usize>,
        section: &[usize],
        blocks: &[Vec<usize>],
        bo: &[Vec<OrbitInfo>],
        choice: &mut Vec<usize>,
        b: usize,
        hel: &[Perm],
        phi: &[usize],
    ) -> Result<()> {
        if self.timeout() {
            return Ok(());
        }
        let g = self.g;
        if b == blocks.len() {
            let n: usize = choice
                .iter()
                .map(|&ci| g.order() / subs[classes[ci]].elems.len())
                .sum();
            if n > self.opts.max_vertices
                || n < self.opts.min_vertices
                || n < self.p.k.min(self.t.blocks().len())
            {
                return Ok(());
            }
            return self.choose_t(subs, classes, k, section, blocks, bo, choice, hel, phi);
        }
        let order: Vec<usize> = match &mut self.rng {
            Some(r) => vec![r.below(classes.len())],
            None => (0..classes.len()).collect(),
        };
        for ci in order {
            let psize = subs[classes[ci]].elems.len();
            let used: usize = choice[..b]
                .iter()
                .map(|&c| g.order() / subs[classes[c]].elems.len())
                .sum();
            if used + g.order() / psize > self.opts.max_vertices {
                continue;
            }
            if self.opts.non_normal && self.nn_blocks.contains(&b) && self.normal[ci] {
                self.out.stats.normal_skipped += 1;
                continue;
            }
            // spectator blocks are interchangeable: nondecreasing class order
            if bo[b].is_empty() && b > 0 && bo[b - 1].is_empty() && ci < choice[b - 1] {
                continue;
            }
            if let (Some(cap), Some(first)) = (self.opts.max_stab_ext, bo[b].first()) {
                let q: usize = first.pre.iter().map(|w| w.count_ones() as usize).sum();
                if psize > cap * q {
                    continue;
                }
            }
            choice[b] = ci;
            self.choose_p(
                subs,
                classes,
                k,
                kpos,
                section,
                blocks,
                bo,
                choice,
                b + 1,
                hel,
                phi,
            )?;
            if self.done {
                break;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn choose_t(
        &mut self,
        subs: &[Subgroup],
        classes: &[usize],
        k: &Subgroup,
        section: &[usize],
        blocks: &[Vec<usize>],
        bo: &[Vec<OrbitInfo>],
        choice: &[usize],
        hel: &[Perm],
        phi: &[usize],
    ) -> Result<()> {
        let g = self.g;
        let _ = phi;
        // coset spaces and admissible double-coset representatives for each H-orbit
        let cos: Vec<(Vec<u32>, Vec<usize>)> = choice
            .iter()
            .map(|&ci| right_cosets(g, &subs[classes[ci]]))
            .collect();
        let mut offs = vec![0usize; blocks.len() + 1];
        for b in 0..blocks.len() {
            offs[b + 1] = offs[b] + cos[b].1.len();
        }
        // candidate t for each (block, orbit)
        let mut cand: Vec<(usize, usize, Vec<usize>)> = Vec::new(); // (block, orbit idx, t list)
        for b in 0..blocks.len() {
            let pb = &subs[classes[choice[b]]];
            for (oi, info) in bo[b].iter().enumerate() {
                let mut ts = Vec::new();
                let mut covered = vec![false; g.order()];
                for t in 0..g.order() {
                    if covered[t] {
                        continue;
                    }
                    for &q in &pb.elems {
                        let qt = g.mul(q, t);
                        for &kk in &k.elems {
                            covered[g.mul(qt, kk)] = true;
                        }
                    }
                    // K ∩ t^-1 P t = {k : P t k = P t}
                    let ct = cos[b].0[t];
                    let stab: Vec<usize> = k
                        .elems
                        .iter()
                        .copied()
                        .filter(|&kk| cos[b].0[g.mul(t, kk)] == ct)
                        .collect();
                    if bits_of(g.order(), &stab) == info.pre {
                        ts.push(t);
                    }
                }
                if ts.is_empty() {
                    return Ok(());
                }
                cand.push((b, oi, ts));
            }
        }
        let mut pick = vec![0usize; cand.len()];
        self.pick_t(
            subs, classes, section, blocks, bo, choice, &cos, &offs, &cand, &mut pick, 0, hel,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn pick_t(
        &mut self,
        subs: &[Subgroup],
        classes: &[usize],
        section: &[usize],
        blocks: &[Vec<usize>],
        bo: &[Vec<OrbitInfo>],
        choice: &[usize],
        cos: &[(Vec<u32>, Vec<usize>)],
        offs: &[usize],
        cand: &[(usize, usize, Vec<usize>)],
        pick: &mut Vec<usize>,
        i: usize,
        hel: &[Perm],
    ) -> Result<()> {
        if self.timeout() {
            return Ok(());
        }
        if i == cand.len() {
            return self.build(
                subs, classes, section, blocks, bo, choice, cos, offs, cand, pick, hel,
            );
        }
        let order: Vec<usize> = match &mut self.rng {
            Some(r) => vec![r.below(cand[i].2.len())],
            None => (0..cand[i].2.len()).collect(),
        };
        for ti in order {
            pick[i] = ti;
            self.pick_t(
                subs,
                classes,
                section,
                blocks,
                bo,
                choice,
                cos,
                offs,
                cand,
                pick,
                i + 1,
                hel,
            )?;
            if self.done {
                break;
            }
        }
        Ok(())
    }

    /// Assemble `f0`, the action of `G` on the cosets, the orbitals, and try graphs.
    #[allow(clippy::too_many_arguments)]
    fn build(
        &mut self,
        _subs: &[Subgroup],
        _classes: &[usize],
        section: &[usize],
        blocks: &[Vec<usize>],
        bo: &[Vec<OrbitInfo>],
        choice: &[usize],
        cos: &[(Vec<u32>, Vec<usize>)],
        offs: &[usize],
        cand: &[(usize, usize, Vec<usize>)],
        pick: &[usize],
        hel: &[Perm],
    ) -> Result<()> {
        let g = self.g;
        let k = self.p.k;
        self.out.stats.configs += 1;
        let n = *offs.last().unwrap();
        let mut f0 = vec![usize::MAX; k];
        for (ci, (b, oi, ts)) in cand.iter().enumerate() {
            let t = ts[pick[ci]];
            let info = &bo[*b][*oi];
            for (mi, &y) in info.members.iter().enumerate() {
                let kk = section[info.hmap[mi]];
                f0[y] = offs[*b] + cos[*b].0[g.mul(t, kk)] as usize;
            }
        }
        let _ = (blocks, hel);
        // distinct points
        let mut pts = f0.clone();
        pts.sort_unstable();
        pts.dedup();
        if pts.len() != k {
            return Ok(());
        }
        let Some(cd) = self.choice_data(choice, cos, offs) else {
            return Ok(());
        };
        let (gens_act, kid, norb) = (&cd.gens_act, &cd.kid, cd.norb);
        let idx = pair_idx;
        let mut must = std::collections::BTreeSet::new();
        let mut forb = std::collections::BTreeSet::new();
        for y in 0..k {
            for z in y + 1..k {
                let id = kid[idx(f0[y], f0[z])];
                if self.p.y.has_edge(y, z) {
                    must.insert(id);
                } else {
                    forb.insert(id);
                }
            }
        }
        if must.intersection(&forb).next().is_some() {
            return Ok(());
        }
        if self.opts.closure {
            if let Some(layers) = &cd.layers {
                let mut colors = vec![2u32; n];
                for &v in &f0 {
                    colors[v] = 1;
                }
                let st = automorphism_group_layers(layers, Some(&colors));
                let pos: HashMap<u32, usize> =
                    f0.iter().enumerate().map(|(y, &v)| (v as u32, y)).collect();
                let on_s0: Vec<Perm> = st
                    .generators()
                    .iter()
                    .map(|sg| (0..k).map(|y| pos[&sg[f0[y]]] as u32).collect())
                    .collect();
                if PermGroup::new(k, on_s0).order() > self.t.h.order() {
                    self.out.stats.closure_s0_rejected += 1;
                    return Ok(());
                }
            }
        }
        let free: Vec<usize> = (0..norb)
            .filter(|i| !must.contains(i) && !forb.contains(i))
            .collect();
        let pair_list: Vec<(usize, usize)> =
            (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        let build_graph = |orbs: &HashSet<usize>| {
            let mut gr = Graph::empty(n);
            for &(a, b) in &pair_list {
                if orbs.contains(&kid[idx(a, b)]) {
                    gr.add_edge(a, b);
                }
            }
            gr
        };
        let base: HashSet<usize> = must.iter().copied().collect();
        // the bare union of mandatory orbitals is always tried first
        if self.opts.min_extra == 0 && !base.is_empty() {
            let gr = build_graph(&base);
            if self.try_graph(&gr, 0, gens_act)? {
                self.done = true;
                return Ok(());
            }
        }
        // exact mode: copy-clean free-orbital sets by DPLL with learned clauses
        if self.opts.dpll && self.opts.random.is_none() {
            return self.dpll_free(n, kid, &free, &build_graph(&base), &f0, gens_act);
        }
        // `kill` mode: key sets of free orbitals, one per destroyable extra copy
        let mut bad: Vec<Vec<usize>> = Vec::new();
        if self.opts.kill && !base.is_empty() {
            let b0 = build_graph(&base);
            let bw0 = self.p.work_graph(&b0);
            let copies = super::copies::all_copies(self.p, &bw0);
            // the G-orbit of S0
            let mut s0: Vec<u32> = f0.iter().map(|&x| x as u32).collect();
            s0.sort_unstable();
            let mut orbit: HashSet<Vec<u32>> = HashSet::new();
            orbit.insert(s0.clone());
            let mut queue = vec![s0];
            while let Some(sx) = queue.pop() {
                for ga in gens_act.iter() {
                    let mut im: Vec<u32> = sx.iter().map(|&x| ga[x as usize]).collect();
                    im.sort_unstable();
                    if orbit.insert(im.clone()) {
                        queue.push(im);
                    }
                }
            }
            let free_set: HashSet<usize> = free.iter().copied().collect();
            let mut keyset: std::collections::BTreeSet<Vec<usize>> = Default::default();
            for (set, _) in copies {
                let key: Vec<u32> = set.iter().map(|&x| x as u32).collect();
                if orbit.contains(&key) {
                    continue;
                }
                let mut keys = std::collections::BTreeSet::new();
                for (i, &a) in set.iter().enumerate() {
                    for &b in &set[i + 1..] {
                        let id = kid[idx(a, b)];
                        if !b0.has_edge(a, b) && free_set.contains(&id) {
                            keys.insert(id);
                        }
                    }
                }
                if keys.is_empty() {
                    self.out.stats.unkillable += 1;
                    return Ok(());
                }
                keyset.insert(keys.into_iter().collect());
            }
            bad = keyset.into_iter().collect();
        }
        // candidates: must + X for |X| in min..=max, complements of small sets, or random subsets
        let mut tried_sets: Vec<Vec<usize>> = Vec::new();
        if let (Some((trials, percent)), Some(rng)) = (self.opts.random, self.rng.as_mut()) {
            for _ in 0..trials {
                tried_sets.push(
                    free.iter()
                        .copied()
                        .filter(|_| rng.below(100) < percent as usize)
                        .collect(),
                );
            }
        } else {
            let lo = self.opts.min_extra.max(1);
            let hi = self.opts.max_extra.min(free.len());
            for j in lo..=hi {
                combos(&free, j, &mut |x| tried_sets.push(x.to_vec()));
            }
            if self.opts.co_extra && free.len() > hi {
                for j in 0..=hi.min(free.len() - 1) {
                    if free.len() - j <= hi {
                        continue;
                    }
                    combos(&free, j, &mut |x| {
                        tried_sets.push(free.iter().copied().filter(|f| !x.contains(f)).collect());
                    });
                }
            }
        }
        for x in tried_sets {
            if self.timeout() {
                break;
            }
            if x.is_empty() || !bad.iter().all(|keys| keys.iter().any(|k| x.contains(k))) {
                continue;
            }
            let mut orbs = base.clone();
            orbs.extend(x.iter().copied());
            let gr = build_graph(&orbs);
            if self.try_graph(&gr, x.len(), gens_act)? {
                self.done = true;
                break;
            }
        }
        Ok(())
    }

    /// drlib's `exact`-mode treatment of the free orbitals (`drcoset.c`): only
    /// hosts on whose copies `G` is transitive are tried, and they are found by
    /// DPLL with clauses learned from extra copies ([`super::dpll`]).  Ranges as
    /// in the plain enumeration: add `max(min_extra,1)..=max_extra` free
    /// orbitals, and (with `co_extra`) remove `min_extra..` of them while more
    /// than `max_extra` stay.
    fn dpll_free(
        &mut self,
        n: usize,
        kid: &[usize],
        free: &[usize],
        b0: &Graph,
        f0: &[usize],
        gens: &[Perm],
    ) -> Result<()> {
        let nf = free.len();
        if nf == 0 {
            return Ok(());
        }
        let var_of: HashMap<usize, usize> = free.iter().enumerate().map(|(v, &o)| (o, v)).collect();
        let mut var_pairs = vec![Vec::new(); nf];
        let mut pair_var = vec![None; n * (n - 1) / 2];
        for b in 1..n {
            for a in 0..b {
                if let Some(&v) = var_of.get(&kid[pair_idx(a, b)]) {
                    var_pairs[v].push((a, b));
                    pair_var[pair_idx(a, b)] = Some(v);
                }
            }
        }
        let pr = FreeOrbitals {
            probe: self.p,
            n,
            b0,
            var_pairs,
            pair_var,
            reps: vertex_orbits(n, gens).1,
            s0_orbit: set_orbit(f0, gens),
        };
        let (lo, hi) = (self.opts.min_extra, self.opts.max_extra);
        let jlo = lo.max(1);
        let mut runs = Vec::new();
        if hi >= nf {
            // every size is reachable from the add side; sparse probes start from Bmax (as drcoset.c)
            let k = self.p.k;
            if 2 * self.p.y.edge_count() < k * (k - 1) / 2 {
                runs.push((Side::Remove, 0, nf.saturating_sub(jlo)));
            } else {
                runs.push((Side::Add, jlo, nf));
            }
        } else {
            runs.push((Side::Add, jlo, hi));
            if self.opts.co_extra {
                runs.push((Side::Remove, lo, hi.min(nf - hi - 1)));
            }
        }
        for (side, a, b) in runs {
            let mut hit = false;
            let deadline = self.opts.deadline;
            let (out, st) = dpll::solve(&pr, side, a, b, deadline, &mut |g, extra| {
                hit = self.try_graph(g, extra, gens)?;
                Ok(hit || self.done)
            })?;
            self.out.stats.dpll_evaluations += st.evaluations;
            self.out.stats.dpll_learned += st.learned;
            self.out.stats.dpll_clean += st.clean;
            if hit {
                self.done = true;
            }
            match out {
                dpll::Outcome::Unkillable => {
                    self.out.stats.unkillable += 1;
                    return Ok(());
                }
                dpll::Outcome::Stopped => {
                    self.timeout();
                    return Ok(());
                }
                dpll::Outcome::Done => {}
            }
            if self.done {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Action of `G` on the cosets, its orbitals and the 2-closure checks for
    /// the chosen subgroup classes (cached per choice).  `None` if the action is
    /// unfaithful or the 2-closure test rejects it.
    fn choice_data(
        &mut self,
        choice: &[usize],
        cos: &[(Vec<u32>, Vec<usize>)],
        offs: &[usize],
    ) -> Option<std::rc::Rc<ChoiceData>> {
        if let Some(c) = self.choice_cache.get(choice) {
            return c.clone();
        }
        let g = self.g;
        let n = *offs.last().unwrap();
        let mut gens_act: Vec<Perm> = Vec::new();
        for &gg in &g.gens {
            let mut a = vec![0u32; n];
            for b in 0..cos.len() {
                for (ci, &rep) in cos[b].1.iter().enumerate() {
                    a[offs[b] + ci] = (offs[b] + cos[b].0[g.mul(rep, gg)] as usize) as u32;
                }
            }
            gens_act.push(a);
        }
        let result = (|| {
            if PermGroup::new(n, gens_act.clone()).order() != g.order() as u128 {
                self.out.stats.unfaithful += 1;
                return None;
            }
            let npairs = n * (n - 1) / 2;
            let mut uf: Vec<usize> = (0..npairs).collect();
            fn find(uf: &mut [usize], mut x: usize) -> usize {
                while uf[x] != x {
                    uf[x] = uf[uf[x]];
                    x = uf[x];
                }
                x
            }
            for a in 0..n {
                for b in a + 1..n {
                    for ga in &gens_act {
                        let (x, y) = (
                            find(&mut uf, pair_idx(a, b)),
                            find(&mut uf, pair_idx(ga[a] as usize, ga[b] as usize)),
                        );
                        if x != y {
                            uf[x.max(y)] = x.min(y);
                        }
                    }
                }
            }
            let mut oid: HashMap<usize, usize> = HashMap::new();
            let mut kid = vec![0usize; npairs];
            for a in 0..n {
                for b in a + 1..n {
                    let r = find(&mut uf, pair_idx(a, b));
                    let next = oid.len();
                    kid[pair_idx(a, b)] = *oid.entry(r).or_insert(next);
                }
            }
            let norb = oid.len();
            let mut layers = None;
            if self.opts.closure && n >= 2 {
                let mut ls: Vec<Graph> = (0..norb).map(|_| Graph::empty(n)).collect();
                for a in 0..n {
                    for b in a + 1..n {
                        ls[kid[pair_idx(a, b)]].add_edge(a, b);
                    }
                }
                let x = automorphism_group_layers(&ls, None);
                // (a) the 2-closure must not merge vertex orbits (the target has `blocks` of them)
                if self.opts.mode.match_pi() && x.orbits().len() != cos.len() {
                    self.out.stats.closure_rejected += 1;
                    return None;
                }
                // (c) exact: the group must be 2-closed
                if self.opts.exact_closure && x.order() != g.order() as u128 {
                    self.out.stats.closure_rejected += 1;
                    return None;
                }
                layers = Some(ls);
            }
            Some(std::rc::Rc::new(ChoiceData {
                gens_act: gens_act.clone(),
                kid,
                norb,
                layers,
            }))
        })();
        self.choice_cache.insert(choice.to_vec(), result.clone());
        result
    }

    /// Decide one candidate host `gr`; `gens` generate the acting group `G <= Aut(gr)`.
    fn try_graph(&mut self, gr: &Graph, extra: usize, gens: &[Perm]) -> Result<bool> {
        self.out.stats.graphs += 1;
        let bw = self.p.work_graph(gr);
        if !bw.is_connected() && !gr.is_connected() {
            return Ok(false);
        }
        // necessary conditions on G-orbits before canonical form and analysis
        if self.opts.profile && !g_profile_ok(self.p, &bw, gens, self.opts.mode.c1()) {
            self.out.stats.profile_rejected += 1;
            return Ok(false);
        }
        // Aut(B) = Aut(complement B): computed once for the canonical form and the analysis
        let aut = automorphism_group(&bw, None);
        let (canon, _) = canonical_form_with_aut(gr, None, &aut);
        if !self.seen.insert(canon.code()) {
            self.out.stats.duplicates += 1;
            return Ok(false);
        }
        if self.out.stats.analysed >= self.opts.max_candidates {
            self.done = true;
            return Ok(false);
        }
        self.out.stats.analysed += 1;
        let an = analyse(self.p, gr, &AnalyseOpts { aut: Some(aut) });
        if !an.realization(self.opts.mode) {
            return Ok(false);
        }
        if !types_match(self.p, an.ty.as_ref().unwrap(), self.t, self.opts.mode)? {
            return Ok(false);
        }
        self.out.found.push(Found {
            graph6: gr.to_graph6(),
            n: gr.n(),
            aut_order: an.aut_size,
            group: self.g.name.clone(),
            extra_orbitals: extra,
        });
        Ok(self.opts.stop_at_first)
    }
}

/// Per-group tables reused by repeated random sampling.
pub struct GroupCache {
    pub subs: Vec<Subgroup>,
    pub classes: Vec<usize>,
    pub k_reps: Vec<usize>,
    pub autos: Option<Vec<Vec<usize>>>,
    epis: HashMap<usize, Vec<Vec<usize>>>,
}

impl GroupCache {
    pub fn new(
        g: &FinGroup,
        max_subgroups: usize,
        reduce_aut: bool,
        aut_cap: usize,
    ) -> Result<GroupCache> {
        let subs = all_subgroups(g, max_subgroups)?;
        let classes = subgroup_class_reps(g, &subs);
        let autos = if reduce_aut {
            aut_maps(g, aut_cap)
        } else {
            None
        };
        let k_reps = reduce_k_classes(g, &subs, &classes, autos.as_deref());
        Ok(GroupCache {
            subs,
            classes,
            k_reps,
            autos,
            epis: HashMap::new(),
        })
    }
}

/// One random configuration for the group `g` (`DR_RandomTargetSearch` step):
/// random `K`, `phi`, `P_beta`, `t_O` and random free orbitals.
pub fn coset_sample(
    p: &Probe,
    t: &Type,
    g: &FinGroup,
    cache: &mut GroupCache,
    opts: &CosetOpts,
    rng: &mut Rng,
    out: &mut CosetOutcome,
) -> Result<()> {
    let hel = t.h.elements(usize::MAX).unwrap();
    let h = hel.len();
    let ks: Vec<usize> = cache
        .k_reps
        .iter()
        .copied()
        .filter(|&ci| {
            let sz = cache.subs[cache.classes[ci]].elems.len();
            sz % h == 0 && sz / h <= opts.max_kernel
        })
        .collect();
    if ks.is_empty() {
        return Ok(());
    }
    let ci = ks[rng.below(ks.len())];
    if !cache.epis.contains_key(&ci) {
        let k = &cache.subs[cache.classes[ci]];
        let e = epimorphisms(g, k, &hel, opts.max_epis);
        let e = if opts.reduce_phi {
            reduce_epis(
                g,
                k,
                &hel,
                e,
                &type_symmetries(p, t),
                cache.autos.as_deref(),
            )
        } else {
            e
        };
        cache.epis.insert(ci, e);
    }
    let phis = &cache.epis[&ci];
    if phis.is_empty() {
        return Ok(());
    }
    let phi = phis[rng.below(phis.len())].clone();
    let mut s = Search::new(
        p,
        t,
        opts,
        g,
        std::mem::take(out),
        Some(rng.clone()),
        &cache.subs,
        &cache.classes,
    );
    s.out.stats.samples += 1;
    let k = cache.subs[cache.classes[ci]].clone();
    let r = s.with_phi(&cache.subs, &cache.classes, &k, &hel, &phi);
    *rng = s.rng.take().unwrap();
    *out = s.out;
    r
}

fn combos(items: &[usize], j: usize, f: &mut dyn FnMut(&[usize])) {
    fn rec(
        items: &[usize],
        j: usize,
        start: usize,
        cur: &mut Vec<usize>,
        f: &mut dyn FnMut(&[usize]),
    ) {
        if cur.len() == j {
            f(cur);
            return;
        }
        for i in start..items.len() {
            cur.push(items[i]);
            rec(items, j, i + 1, cur, f);
            cur.pop();
        }
    }
    rec(items, j, 0, &mut Vec::new(), f);
}
