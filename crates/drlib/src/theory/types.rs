//! Realization types `(Y, H, pi)` (port of `drlib/lib/types.g`).
//!
//! A type is a subgroup `H <= Aut(Y)` together with a partition `pi` of `V(Y)`
//! into unions of `H`-orbits.  Types are identified up to simultaneous
//! conjugation by `Aut(Y)`; the canonical key below is the same string that
//! drcore.h's `dr_typekey` produces, so keys can be compared across the two
//! implementations.

use std::collections::{BTreeMap, HashMap, HashSet};

use anyhow::{Result, bail, ensure};

use super::copies::Probe;
use super::perm::{Perm, PermGroup, conj, identity, inverse, mul};

#[derive(Clone, Debug)]
pub struct Type {
    pub h: PermGroup,
    /// Block label of each probe position; labels are numbered by first occurrence.
    pub pi: Vec<u8>,
}

/// Renumber labels by first occurrence.
pub fn normalize_labels(pi: &[u8]) -> Vec<u8> {
    let mut map = HashMap::new();
    pi.iter()
        .map(|&b| {
            let next = map.len() as u8;
            *map.entry(b).or_insert(next)
        })
        .collect()
}

impl Type {
    pub fn new(h: PermGroup, pi: &[u8]) -> Type {
        Type {
            h,
            pi: normalize_labels(pi),
        }
    }
    /// Saturated type: `pi` is the orbit partition of `H`.
    pub fn saturated(h: PermGroup) -> Type {
        let ids = h.orbit_ids();
        let pi: Vec<u8> = ids.iter().map(|&i| i as u8).collect();
        Type::new(h, &pi)
    }
    pub fn blocks(&self) -> Vec<Vec<usize>> {
        let nb = self.pi.iter().copied().max().map_or(0, |m| m as usize + 1);
        let mut b = vec![vec![]; nb];
        for (y, &l) in self.pi.iter().enumerate() {
            b[l as usize].push(y);
        }
        b
    }
    pub fn is_saturated(&self) -> bool {
        let ids = self.h.orbit_ids();
        normalize_labels(&ids.iter().map(|&i| i as u8).collect::<Vec<_>>()) == self.pi
    }
    pub fn describe(&self) -> String {
        let gens: Vec<String> = self.h.generators().iter().map(|g| perm_cycles(g)).collect();
        let blocks: Vec<String> = self
            .blocks()
            .iter()
            .map(|b| {
                format!(
                    "{{{}}}",
                    b.iter()
                        .map(|y| (y + 1).to_string())
                        .collect::<Vec<_>>()
                        .join(",")
                )
            })
            .collect();
        format!(
            "|H|={} H=<{}> pi={}",
            self.h.order(),
            if gens.is_empty() {
                "()".into()
            } else {
                gens.join(",")
            },
            blocks.join("|")
        )
    }
}

/// Cycle notation with 1-based points, GAP style.
pub fn perm_cycles(p: &[u32]) -> String {
    let n = p.len();
    let mut seen = vec![false; n];
    let mut s = String::new();
    for i in 0..n {
        if seen[i] || p[i] as usize == i {
            continue;
        }
        s.push('(');
        let mut j = i;
        let mut first = true;
        while !seen[j] {
            seen[j] = true;
            if !first {
                s.push(',');
            }
            first = false;
            s.push_str(&(j + 1).to_string());
            j = p[j] as usize;
        }
        s.push(')');
    }
    if s.is_empty() { "()".into() } else { s }
}

/// Realization mode: whether `(C1)` coverage is required and whether `pi` is compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    Dr1Plus,
    Dr1,
    Dr0Plus,
    Dr0,
}
impl Mode {
    pub fn c1(self) -> bool {
        matches!(self, Mode::Dr1Plus | Mode::Dr1)
    }
    pub fn match_pi(self) -> bool {
        matches!(self, Mode::Dr1Plus | Mode::Dr0Plus)
    }
    pub fn parse(s: &str) -> Result<Mode> {
        Ok(match s {
            "DR1+" | "DR*1" | "R1+" => Mode::Dr1Plus,
            "DR1" | "R1" => Mode::Dr1,
            "DR0+" | "DR*0" | "R+" => Mode::Dr0Plus,
            "DR0" | "R" => Mode::Dr0,
            _ => bail!("unknown realization mode {s}"),
        })
    }
}

fn aut_elems(p: &Probe) -> Result<&[Perm]> {
    p.aut_elems
        .as_deref()
        .ok_or_else(|| anyhow::anyhow!("|Aut(Y)| exceeds the explicit-enumeration cap"))
}

/// Canonical key of a type: minimum over `a in Aut(Y)` of `pi^a : H^a`
/// (same format as drcore.h's `dr_typekey`).
pub fn type_key(p: &Probe, t: &Type) -> Result<String> {
    let k = p.k;
    let h_elems = t.h.elements(usize::MAX).unwrap();
    let mut best: Option<String> = None;
    for a in aut_elems(p)? {
        let ai = inverse(a);
        let mut lab = HashMap::new();
        let mut cur = String::with_capacity(k + 1 + h_elems.len() * (k + 1));
        for y in 0..k {
            let b = t.pi[a[y] as usize];
            let next = lab.len();
            let l = *lab.entry(b).or_insert(next);
            cur.push((b'a' + l as u8) as char);
        }
        cur.push(':');
        cur.push_str(&h_key(&h_elems, a, &ai, k));
        if best.as_ref().is_none_or(|b| cur < *b) {
            best = Some(cur);
        }
    }
    Ok(best.unwrap())
}

/// Key of `H` alone (for modes that ignore `pi`): `*:` + min conjugate.
pub fn h_type_key(p: &Probe, h: &PermGroup) -> Result<String> {
    let k = p.k;
    let h_elems = h.elements(usize::MAX).unwrap();
    let mut best: Option<String> = None;
    for a in aut_elems(p)? {
        let ai = inverse(a);
        let cur = format!("*:{}", h_key(&h_elems, a, &ai, k));
        if best.as_ref().is_none_or(|b| cur < *b) {
            best = Some(cur);
        }
    }
    Ok(best.unwrap())
}

/// Key of `H^a` (sorted element strings); shared with the joint keys of [`crate::joint`].
pub(crate) fn h_key(h_elems: &[Perm], a: &[u32], ai: &[u32], k: usize) -> String {
    let mut strs: Vec<Vec<u8>> = h_elems
        .iter()
        .map(|h| {
            (0..k)
                .map(|y| b'0' + ai[h[a[y] as usize] as usize] as u8)
                .collect()
        })
        .collect();
    strs.sort_unstable();
    let mut out = String::new();
    for (i, s) in strs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(std::str::from_utf8(s).unwrap());
    }
    out
}

/// Are two types equal in the given mode (simultaneous / `H`-only conjugacy)?
pub fn types_match(p: &Probe, a: &Type, b: &Type, mode: Mode) -> Result<bool> {
    if mode.match_pi() {
        Ok(type_key(p, a)? == type_key(p, b)?)
    } else {
        Ok(h_type_key(p, &a.h)? == h_type_key(p, &b.h)?)
    }
}

/// Is `t` an admissible type: `H <= Aut(Y)` and `pi` a union of `H`-orbits?
pub fn is_admissible(p: &Probe, t: &Type) -> bool {
    t.h.degree() == p.k
        && t.pi.len() == p.k
        && t.h.generators().iter().all(|g| p.aut.contains(g))
        && t.h
            .generators()
            .iter()
            .all(|g| (0..p.k).all(|y| t.pi[y] == t.pi[g[y] as usize]))
}

// ------------------------------------------------------------------ enumeration

/// Representatives of conjugacy classes of subgroups of `Aut(Y)` as generator lists.
///
/// Works on the explicit element list with a multiplication table; intended for
/// the small automorphism groups of probes (`|Aut| <= 2000`).
pub fn subgroup_classes(p: &Probe) -> Result<Vec<PermGroup>> {
    let elems = aut_elems(p)?;
    let m = elems.len();
    ensure!(
        m <= 2000,
        "|Aut(Y)| = {m} is too large for subgroup enumeration"
    );
    let index: HashMap<&Perm, usize> = elems.iter().enumerate().map(|(i, e)| (e, i)).collect();
    let mut table = vec![0u16; m * m];
    for a in 0..m {
        for b in 0..m {
            table[a * m + b] = index[&mul(&elems[a], &elems[b])] as u16;
        }
    }
    let id = index[&identity(p.k)];
    let mut invs = vec![0usize; m];
    for a in 0..m {
        for b in 0..m {
            if table[a * m + b] as usize == id {
                invs[a] = b;
            }
        }
    }
    let words = m.div_ceil(64);
    let to_set = |els: &[usize]| {
        let mut s = vec![0u64; words];
        for &e in els {
            s[e >> 6] |= 1 << (e & 63);
        }
        s
    };
    let close = |gens: &[usize]| -> Vec<usize> {
        let mut inn = vec![false; m];
        inn[id] = true;
        let mut list = vec![id];
        let mut i = 0;
        while i < list.len() {
            for &g in gens {
                let x = table[list[i] * m + g] as usize;
                if !inn[x] {
                    inn[x] = true;
                    list.push(x);
                }
            }
            i += 1;
        }
        list.sort_unstable();
        list
    };
    let canon = |els: &[usize]| -> Vec<u64> {
        let mut best: Option<Vec<u64>> = None;
        for c in 0..m {
            let mapped: Vec<usize> = els
                .iter()
                .map(|&e| table[table[invs[c] * m + e] as usize * m + c] as usize)
                .collect();
            let s = to_set(&mapped);
            if best.as_ref().is_none_or(|b| s < *b) {
                best = Some(s);
            }
        }
        best.unwrap()
    };
    let mut classes: BTreeMap<Vec<u64>, Vec<usize>> = BTreeMap::new(); // canon -> generators
    let mut raw_seen: HashSet<Vec<u64>> = HashSet::new();
    let triv = vec![id];
    classes.insert(canon(&triv), vec![]);
    raw_seen.insert(to_set(&triv));
    let mut queue: Vec<(Vec<usize>, Vec<usize>)> = vec![(triv, vec![])]; // (elements, gens)
    while let Some((els, gens)) = queue.pop() {
        let inset = to_set(&els);
        for g in 0..m {
            if inset[g >> 6] >> (g & 63) & 1 == 1 {
                continue;
            }
            let mut ng = gens.clone();
            ng.push(g);
            let t = close(&ng);
            let ts = to_set(&t);
            if !raw_seen.insert(ts) {
                continue;
            }
            let c = canon(&t);
            if let std::collections::btree_map::Entry::Vacant(v) = classes.entry(c) {
                v.insert(ng.clone());
                queue.push((t, ng));
            }
        }
    }
    let mut out: Vec<PermGroup> = classes
        .into_values()
        .map(|g| PermGroup::new(p.k, g.iter().map(|&i| elems[i].clone()).collect()))
        .collect();
    out.sort_by_key(|g| g.order());
    Ok(out)
}

/// Set partitions of `0..n` as restricted growth strings.
pub fn set_partitions(n: usize) -> Vec<Vec<u8>> {
    fn rec(i: usize, n: usize, cur: &mut Vec<u8>, mx: u8, out: &mut Vec<Vec<u8>>) {
        if i == n {
            out.push(cur.clone());
            return;
        }
        for l in 0..=mx {
            cur.push(l);
            rec(i + 1, n, cur, if l == mx { mx + 1 } else { mx }, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    if n == 0 {
        return vec![vec![]];
    }
    rec(0, n, &mut Vec::new(), 0, &mut out);
    out
}

/// All admissible partitions `pi` for a fixed `H`, up to `N_{Aut(Y)}(H)`.
pub fn partitions_for_h(p: &Probe, h: &PermGroup) -> Result<Vec<Type>> {
    let k = p.k;
    let orbits = h.orbits();
    let ids = h.orbit_ids();
    let normalizer: Vec<&Perm> = aut_elems(p)?
        .iter()
        .filter(|a| h.generators().iter().all(|g| h.contains(&conj(g, a))))
        .collect();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for part in set_partitions(orbits.len()) {
        let pi: Vec<u8> = (0..k).map(|y| part[ids[y]]).collect();
        let pi = normalize_labels(&pi);
        // canonical under the normalizer: min over a of pi^a
        let canon = normalizer
            .iter()
            .map(|a| normalize_labels(&(0..k).map(|y| pi[a[y] as usize]).collect::<Vec<_>>()))
            .min()
            .unwrap();
        if seen.insert(canon) {
            out.push(Type { h: h.clone(), pi });
        }
    }
    Ok(out)
}

/// All types of the probe up to simultaneous conjugacy.
pub fn all_types(p: &Probe) -> Result<Vec<Type>> {
    let mut out = Vec::new();
    for h in subgroup_classes(p)? {
        out.extend(partitions_for_h(p, &h)?);
    }
    Ok(out)
}

/// All `H`-types (saturated), one per conjugacy class of subgroups.
pub fn all_h_types(p: &Probe) -> Result<Vec<Type>> {
    Ok(subgroup_classes(p)?
        .into_iter()
        .map(Type::saturated)
        .collect())
}

/// A table of types without duplicates (port of `DR_NewTypeTable` & co.).
#[derive(Default)]
pub struct TypeTable {
    pub entries: Vec<(Type, usize)>,
    index: HashMap<String, usize>,
}
impl TypeTable {
    pub fn add(&mut self, p: &Probe, t: Type, mode: Mode) -> Result<(usize, bool)> {
        let key = if mode.match_pi() {
            type_key(p, &t)?
        } else {
            h_type_key(p, &t.h)?
        };
        if let Some(&i) = self.index.get(&key) {
            self.entries[i].1 += 1;
            return Ok((i, false));
        }
        self.entries.push((t, 1));
        self.index.insert(key, self.entries.len() - 1);
        Ok((self.entries.len() - 1, true))
    }
    pub fn find(&self, p: &Probe, t: &Type, mode: Mode) -> Result<Option<usize>> {
        let key = if mode.match_pi() {
            type_key(p, t)?
        } else {
            h_type_key(p, &t.h)?
        };
        Ok(self.index.get(&key).copied())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Graph;

    #[test]
    fn type_counts_small_probes() {
        // P3: Aut = Z2 (swap leaves). H=1: 5 partitions, 4 up to the swap; H=Z2: 2.
        let p = Probe::new(&Graph::path(3)).unwrap();
        assert_eq!(all_types(&p).unwrap().len(), 4 + 2);
        // K3: Aut = S3 (6 elements, 6 subgroups in 4 classes); count types by hand:
        // H=1: partitions mod S3 acting = 3 (types of set partitions: 1|1|1, 2|1, 3) ; H=Z2: orbits {a,b},{c}: 2; H=Z3: 1 orbit: 1; H=S3: 1.
        let k3 = Probe::new(&Graph::complete(3)).unwrap();
        assert_eq!(subgroup_classes(&k3).unwrap().len(), 4);
        assert_eq!(all_types(&k3).unwrap().len(), 3 + 2 + 1 + 1);
        // 6 + 6 + 7 + 7 = 26: matches the documented count for 3-vertex probes
        let total: usize = ["Bw", "Bo", "BG", "B?"]
            .iter()
            .map(|g| {
                all_types(&Probe::new(&Graph::from_graph6(g).unwrap()).unwrap())
                    .unwrap()
                    .len()
            })
            .sum();
        assert_eq!(total, 26);
    }

    #[test]
    fn key_is_conjugation_invariant() {
        let p = Probe::new(&Graph::cycle(4)).unwrap();
        let ts = all_types(&p).unwrap();
        for t in &ts {
            for a in p.aut_elems.as_ref().unwrap() {
                let h2 = PermGroup::new(4, t.h.generators().iter().map(|g| conj(g, a)).collect());
                let pi2: Vec<u8> = {
                    // pi^a labels: position y gets block of a(y); conjugating H by a matches that
                    let ai = inverse(a);
                    (0..4).map(|y| t.pi[ai[y] as usize]).collect()
                };
                let t2 = Type::new(h2, &pi2);
                assert_eq!(type_key(&p, t).unwrap(), type_key(&p, &t2).unwrap());
            }
        }
        // distinct types have distinct keys
        let keys: HashSet<_> = ts.iter().map(|t| type_key(&p, t).unwrap()).collect();
        assert_eq!(keys.len(), ts.len());
    }
}
