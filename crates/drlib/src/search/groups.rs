//! Group lists and the targeted-search driver (port of `drlib/lib/groups.g`
//! and `DR_TargetSearch` in `coset.g`).
//!
//! GAP's SmallGroups library is not available in Rust, so the candidate groups
//! are (a) [`default_groups`]: cyclic, dihedral, symmetric, alternating, `Q8`
//! and direct products of up to three of these, de-duplicated by cheap
//! invariants, or (b) a JSON list supplied by the caller (for example the
//! automorphism groups observed in earlier scans).

use std::collections::HashSet;

use anyhow::Result;

use super::copies::Probe;
use super::coset::{
    CosetOpts, CosetOutcome, FinGroup, GroupCache, Rng, coset_sample, coset_search,
};
use super::perm::{Perm, PermGroup};
use super::types::Type;

fn shift(p: &[u32], by: usize, deg: usize) -> Perm {
    let mut q: Perm = (0..deg as u32).collect();
    for (i, &x) in p.iter().enumerate() {
        q[i + by] = x + by as u32;
    }
    q
}

fn cyc(n: usize) -> Vec<Perm> {
    if n < 2 {
        return vec![];
    }
    let mut c: Perm = (1..n as u32).collect();
    c.push(0);
    vec![c]
}
fn dihedral(n: usize) -> Vec<Perm> {
    let mut gs = cyc(n);
    gs.push((0..n as u32).map(|i| (n as u32 - i) % n as u32).collect());
    gs
}
fn symmetric(n: usize) -> Vec<Perm> {
    let mut gs = cyc(n);
    let mut t: Perm = (0..n as u32).collect();
    t.swap(0, 1);
    gs.push(t);
    gs
}
fn alternating(n: usize) -> Vec<Perm> {
    (2..n)
        .map(|i| {
            let mut p: Perm = (0..n as u32).collect();
            p[0] = 1;
            p[1] = i as u32;
            p[i] = 0;
            p
        })
        .collect()
}
/// Regular representation of the quaternion group on 8 points.
fn quaternion() -> Vec<Perm> {
    vec![vec![1, 2, 3, 0, 7, 4, 5, 6], vec![4, 5, 6, 7, 2, 3, 0, 1]]
}

type Basic = (String, usize, Vec<Perm>, usize);

fn basics(max_order: usize) -> Vec<Basic> {
    let ord = |gens: &[Perm], deg: usize| PermGroup::new(deg, gens.to_vec()).order() as usize;
    let mut raw: Vec<(String, usize, Vec<Perm>)> = vec![("C1".into(), 1, vec![])];
    for n in 2..=max_order.min(24) {
        raw.push((format!("C{n}"), n, cyc(n)));
    }
    for n in 3..=(max_order / 2).min(12) {
        raw.push((format!("D{}", 2 * n), n, dihedral(n)));
    }
    for n in 3..=6usize {
        if (1..=n).product::<usize>() <= max_order {
            raw.push((format!("S{n}"), n, symmetric(n)));
        }
    }
    for n in 4..=6usize {
        if (1..=n).product::<usize>() / 2 <= max_order {
            raw.push((format!("A{n}"), n, alternating(n)));
        }
    }
    if max_order >= 8 {
        raw.push(("Q8".into(), 8, quaternion()));
    }
    raw.into_iter()
        .map(|(n, d, g)| {
            let o = ord(&g, d);
            (n, d, g, o)
        })
        .collect()
}

fn product(a: &Basic, b: &Basic) -> Basic {
    let deg = a.1 + b.1;
    let mut gens: Vec<Perm> = a.2.iter().map(|p| shift(p, 0, deg)).collect();
    gens.extend(b.2.iter().map(|p| shift(p, a.1, deg)));
    (format!("{}x{}", a.0, b.0), deg, gens, a.3 * b.3)
}

type GroupSignature = (usize, Vec<usize>, usize, usize, usize);

/// Cheap isomorphism invariant: order, element-order histogram, centre size,
/// number of conjugacy classes, size of the derived subgroup.
fn signature(fg: &FinGroup) -> GroupSignature {
    let m = fg.order();
    let mut hist = vec![0usize; m + 1];
    for a in 0..m {
        hist[fg.elem_order(a)] += 1;
    }
    let center = (0..m)
        .filter(|&a| (0..m).all(|b| fg.mul(a, b) == fg.mul(b, a)))
        .count();
    let mut seen = vec![false; m];
    let mut classes = 0;
    for a in 0..m {
        if !seen[a] {
            classes += 1;
            for c in 0..m {
                seen[fg.mul(fg.mul(fg.inv(c), a), c)] = true;
            }
        }
    }
    let mut comms = HashSet::new();
    for a in 0..m {
        for b in 0..m {
            comms.insert(fg.mul(fg.mul(fg.inv(a), fg.inv(b)), fg.mul(a, b)));
        }
    }
    let derived = fg.closure(&comms.into_iter().collect::<Vec<_>>()).len();
    (m, hist, center, classes, derived)
}

/// Remove groups whose invariants coincide with an earlier one (keeps the order of the list).
pub fn dedupe_groups(groups: Vec<FinGroup>) -> Vec<FinGroup> {
    let mut seen = HashSet::new();
    groups
        .into_iter()
        .filter(|g| seen.insert(signature(g)))
        .collect()
}

/// Non-split-free semidirect products `Z_n x|_r Z_m` (`r != 1`, `r^m = 1 mod n`)
/// as regular permutation groups on `n*m` points.
fn semidirect_products(max_order: usize) -> Vec<Basic> {
    fn gcd(a: usize, b: usize) -> usize {
        if b == 0 { a } else { gcd(b, a % b) }
    }
    let mut out = Vec::new();
    for n in 3..=max_order {
        for m in 2..=max_order / n {
            for r in 2..n {
                if gcd(r, n) != 1 {
                    continue;
                }
                let mut rp = vec![1usize; m];
                for y in 1..m {
                    rp[y] = rp[y - 1] * r % n;
                }
                if rp[m - 1] * r % n != 1 {
                    continue;
                }
                let deg = n * m;
                let mulx = |h: usize, g: usize| {
                    let (x1, y1, x2, y2) = (h / m, h % m, g / m, g % m);
                    ((x1 + rp[y1] * x2) % n) * m + (y1 + y2) % m
                };
                let gens: Vec<Perm> = [m, 1]
                    .iter()
                    .map(|&g| (0..deg).map(|h| mulx(h, g) as u32).collect())
                    .collect();
                out.push((format!("Z{n}:{r}Z{m}"), deg, gens, deg));
            }
        }
    }
    out
}

/// Automorphism groups of connected graphs on `3..=max_n` vertices with order
/// at most `max_order` (drlib's `DR_GraphLikeGroups`), without isomorphism-invariant duplicates.
pub fn graph_like_groups(max_n: usize, max_order: usize) -> Vec<FinGroup> {
    use super::aut::automorphism_group;
    use super::scan::connected_graphs;
    let mut out = Vec::new();
    for n in 3..=max_n {
        for g in connected_graphs(n) {
            let a = automorphism_group(&g, None);
            let ord = a.order();
            if ord > 1 && ord <= max_order as u128 {
                if let Ok(fg) = FinGroup::from_perm_gens(
                    &format!("Aut[{}]", g.to_graph6()),
                    n,
                    a.generators(),
                    max_order,
                ) {
                    out.push(fg);
                }
            }
        }
    }
    let mut out = dedupe_groups(out);
    out.sort_by_key(|g| (g.order(), g.name.clone()));
    out
}

/// A list of small permutation groups (see the module documentation), sorted by order.
pub fn default_groups(max_order: usize) -> Vec<FinGroup> {
    let singles = basics(max_order);
    let mut cands: Vec<Basic> = singles.clone();
    let mut pairs: Vec<Basic> = Vec::new();
    for (i, a) in singles.iter().enumerate() {
        for b in singles.iter().skip(i) {
            if a.3 > 1 && b.3 > 1 && a.3 * b.3 <= max_order {
                pairs.push(product(a, b));
            }
        }
    }
    let mut triples: Vec<Basic> = Vec::new();
    for a in &pairs {
        for b in &singles {
            if b.3 > 1 && a.3 * b.3 <= max_order {
                triples.push(product(a, b));
            }
        }
    }
    cands.extend(pairs);
    cands.extend(triples);
    cands.extend(semidirect_products(max_order));
    let mut seen: HashSet<GroupSignature> = HashSet::new();
    let mut out = Vec::new();
    for (name, deg, gens, ord) in cands {
        let Ok(fg) = FinGroup::from_perm_gens(&name, deg, &gens, ord.max(1)) else {
            continue;
        };
        if seen.insert(signature(&fg)) {
            out.push(fg);
        }
    }
    out.sort_by_key(|g| (g.order(), g.name.clone()));
    out
}

/// Read permutation groups from JSON:
/// `[{"name": "...", "degree": d, "generators": [[0-based images], ...]}, ...]`.
pub fn groups_from_json(text: &str, cap: usize) -> Result<Vec<FinGroup>> {
    let v: serde_json::Value = serde_json::from_str(text)?;
    let arr = v
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("expected a JSON array of groups"))?;
    let mut out = Vec::new();
    for (i, g) in arr.iter().enumerate() {
        let name = g["name"]
            .as_str()
            .map(str::to_string)
            .unwrap_or_else(|| format!("G{i}"));
        let deg = g["degree"]
            .as_u64()
            .ok_or_else(|| anyhow::anyhow!("group {name}: missing degree"))?
            as usize;
        let mut gens: Vec<Perm> = Vec::new();
        for p in g["generators"]
            .as_array()
            .ok_or_else(|| anyhow::anyhow!("group {name}: missing generators"))?
        {
            let images: Vec<u32> = p
                .as_array()
                .ok_or_else(|| anyhow::anyhow!("group {name}: generator is not an array"))?
                .iter()
                .map(|x| {
                    x.as_u64()
                        .map(|v| v as u32)
                        .ok_or_else(|| anyhow::anyhow!("group {name}: bad point"))
                })
                .collect::<Result<_>>()?;
            super::graph::check_perm(&images, deg)?;
            gens.push(images);
        }
        out.push(FinGroup::from_perm_gens(&name, deg, &gens, cap)?);
    }
    Ok(out)
}

/// Search the given groups in the order supplied (`DR_TargetSearch`).
pub fn target_search(
    p: &Probe,
    t: &Type,
    groups: &[FinGroup],
    opts: &CosetOpts,
) -> Result<CosetOutcome> {
    let mut out = CosetOutcome::default();
    for g in groups {
        coset_search(p, t, g, opts, &mut out)?;
        if (opts.stop_at_first && !out.found.is_empty()) || out.stats.timed_out {
            break;
        }
    }
    Ok(out)
}

/// `target_search` that records finished groups in `checkpoint` and skips them
/// when the same target is searched again (`DR_ReadCheckpoint`).  The file
/// starts with a `#target` line; a different target restarts the file.
pub fn target_search_resumable(
    p: &Probe,
    t: &Type,
    groups: &[FinGroup],
    opts: &CosetOpts,
    checkpoint: Option<&std::path::Path>,
) -> Result<CosetOutcome> {
    use std::io::Write;
    let header = format!("#target {} | {}", p.y.to_graph6(), t.describe());
    let mut done: HashSet<String> = HashSet::new();
    if let Some(path) = checkpoint {
        let text = std::fs::read_to_string(path).unwrap_or_default();
        let mut lines = text.lines();
        if lines.next() == Some(header.as_str()) {
            done = lines
                .filter_map(|l| l.strip_prefix("done\t").map(str::to_string))
                .collect();
        } else {
            std::fs::write(path, format!("{header}\n"))?;
        }
    }
    let mut out = CosetOutcome::default();
    for g in groups {
        let tag = format!("{}\t{}", g.name, g.order());
        if done.contains(&tag) {
            continue;
        }
        coset_search(p, t, g, opts, &mut out)?;
        if (opts.stop_at_first && !out.found.is_empty()) || out.stats.timed_out {
            break;
        }
        if let Some(path) = checkpoint {
            writeln!(
                std::fs::OpenOptions::new().append(true).open(path)?,
                "done\t{tag}"
            )?;
        }
    }
    Ok(out)
}

/// Random sampling search (`DR_RandomTargetSearch`): repeat random draws of
/// group, `K`, `phi`, `P_beta`, `t_O` and free orbitals until `deadline` passes
/// or a hit is found (or `max_samples` draws were made).
pub fn random_target_search(
    p: &Probe,
    t: &Type,
    groups: &[FinGroup],
    opts: &CosetOpts,
    deadline: std::time::Instant,
    max_samples: u64,
    seed: u64,
) -> Result<CosetOutcome> {
    let mut opts = opts.clone();
    if opts.random.is_none() {
        opts.random = Some((4, 20));
    }
    let mut rng = Rng::new(seed);
    let mut caches: Vec<Option<GroupCache>> = (0..groups.len()).map(|_| None).collect();
    let mut dead = vec![false; groups.len()];
    let mut out = CosetOutcome::default();
    while std::time::Instant::now() < deadline
        && out.stats.samples < max_samples
        && dead.iter().any(|d| !d)
    {
        let i = rng.below(groups.len());
        if dead[i] {
            continue;
        }
        if caches[i].is_none() {
            match GroupCache::new(
                &groups[i],
                opts.max_subgroups.min(2000),
                opts.reduce_aut,
                opts.aut_cap,
            ) {
                Ok(c) => caches[i] = Some(c),
                Err(_) => {
                    dead[i] = true;
                    continue;
                }
            }
        }
        coset_sample(
            p,
            t,
            &groups[i],
            caches[i].as_mut().unwrap(),
            &opts,
            &mut rng,
            &mut out,
        )?;
        if opts.stop_at_first && !out.found.is_empty() {
            break;
        }
        out.stats.samples = out.stats.samples.max(1);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyse::{AnalyseOpts, analyse};
    use crate::coset::{all_subgroups, epimorphisms, subgroup_class_reps};
    use crate::graph::Graph;
    use crate::types::{Mode, types_match};

    #[test]
    fn group_tables_and_epimorphisms() {
        let groups = default_groups(24);
        assert!(groups.iter().any(|g| g.name == "S4" && g.order() == 24));
        // S3 = D6 (the list keeps one group per isomorphism-invariant signature)
        let s3 = groups.iter().find(|g| g.name == "D6").unwrap();
        let subs = all_subgroups(s3, 100).unwrap();
        assert_eq!(subs.len(), 6);
        assert_eq!(subgroup_class_reps(s3, &subs).len(), 4);
        let whole = subs.iter().find(|s| s.elems.len() == 6).unwrap();
        let z2 = PermGroup::new(2, vec![vec![1, 0]]).elements(10).unwrap();
        assert_eq!(epimorphisms(s3, whole, &z2, 100).len(), 1); // the sign
        let s3h = PermGroup::new(3, symmetric(3)).elements(10).unwrap();
        assert_eq!(epimorphisms(s3, whole, &s3h, 100).len(), 6); // |Aut(S3)| = 6
    }

    #[test]
    fn epimorphism_reduction_merges_equivalent_maps() {
        use crate::coset::reduce_epis;
        let groups = default_groups(24);
        let s3 = groups.iter().find(|g| g.name == "D6").unwrap();
        let subs = all_subgroups(s3, 100).unwrap();
        let whole = subs.iter().find(|s| s.elems.len() == 6).unwrap();
        let hel = PermGroup::new(3, symmetric(3)).elements(10).unwrap();
        let raw = epimorphisms(s3, whole, &hel, 100);
        assert_eq!(raw.len(), 6);
        // all automorphisms of S3 are inner: one class under N_G(K) = G
        assert_eq!(reduce_epis(s3, whole, &hel, raw, &[], None).len(), 1);
        // Z4 -> Z2 x Z2 has none; Z2xZ2 -> Z2 has 3 maps, merged to 1 by conjugation-free symmetry only if the type allows
        let v4 = groups
            .iter()
            .find(|g| g.order() == 4 && g.name.contains('x'))
            .unwrap();
        let sv = all_subgroups(v4, 100).unwrap();
        let wholev = sv.iter().find(|s| s.elems.len() == 4).unwrap();
        let z2 = PermGroup::new(2, vec![vec![1, 0]]).elements(10).unwrap();
        let raw = epimorphisms(v4, wholev, &z2, 100);
        assert_eq!(raw.len(), 3);
        assert_eq!(reduce_epis(v4, wholev, &z2, raw, &[], None).len(), 3); // abelian: no inner merging
    }

    #[test]
    fn automorphism_groups_of_small_groups() {
        use crate::coset::{aut_maps, reduce_k_classes};
        let groups = default_groups(24);
        let by = |n: &str| groups.iter().find(|g| g.name == n).unwrap();
        assert_eq!(aut_maps(by("D6"), 96).unwrap().len(), 6); // Aut(S3) = S3
        assert_eq!(aut_maps(by("C5"), 96).unwrap().len(), 4);
        assert_eq!(aut_maps(by("D8"), 96).unwrap().len(), 8); // Aut(D4) = D4
        // C2xC2: the three involution subgroups are one Aut-orbit
        let v4 = groups
            .iter()
            .find(|g| g.order() == 4 && g.name.contains('x'))
            .unwrap();
        let subs = all_subgroups(v4, 100).unwrap();
        let classes = subgroup_class_reps(v4, &subs);
        assert_eq!(classes.len(), 5);
        let autos = aut_maps(v4, 96).unwrap();
        assert_eq!(reduce_k_classes(v4, &subs, &classes, Some(&autos)).len(), 3); // 1, Z2, V4
    }

    #[test]
    fn two_closure_rejects_actions_whose_closure_is_too_large() {
        // G = Z5 acting regularly: its 2-closure is D5, whose edge stabiliser
        // acts on S0 by a group of order 2 > |H| = 1, so the target
        // (K2, H = 1, pi = one block) is rejected by test (b) before any graph is analysed.
        let p = Probe::new(&Graph::complete(2)).unwrap();
        let target = Type::new(PermGroup::trivial(2), &[0, 0]);
        let c5 = default_groups(5)
            .into_iter()
            .find(|g| g.name == "C5")
            .unwrap();
        let with = CosetOpts {
            max_vertices: 5,
            ..Default::default()
        };
        let r = target_search(&p, &target, std::slice::from_ref(&c5), &with).unwrap();
        assert!(r.found.is_empty());
        assert!(r.stats.closure_s0_rejected > 0, "{:?}", r.stats);
        assert_eq!(r.stats.analysed, 0);
        let without = CosetOpts {
            closure: false,
            ..with
        };
        let r2 = target_search(&p, &target, std::slice::from_ref(&c5), &without).unwrap();
        assert!(r2.found.is_empty());
        assert!(r2.stats.analysed > 0); // without the test the graphs are built and decided exactly
        // exact mode rejects the non-2-closed action C5 outright, but keeps D10 = Aut(C5)
        let target_ok = Type::new(PermGroup::new(2, vec![vec![1, 0]]), &[0, 0]);
        let d10 = default_groups(10)
            .into_iter()
            .find(|g| g.name == "D10")
            .unwrap();
        let ex = CosetOpts {
            max_vertices: 5,
            exact_closure: true,
            ..Default::default()
        };
        assert!(
            target_search(&p, &target_ok, std::slice::from_ref(&c5), &ex)
                .unwrap()
                .found
                .is_empty()
        );
        assert!(
            !target_search(&p, &target_ok, std::slice::from_ref(&d10), &ex)
                .unwrap()
                .found
                .is_empty()
        );
    }

    fn assert_found_realizes(y: &Graph, host: &Graph, max_order: usize) {
        let p = Probe::new(y).unwrap();
        let an = analyse(&p, host, &AnalyseOpts::default());
        assert!(an.realization(Mode::Dr1Plus));
        let target = an.ty.unwrap();
        let out = target_search(
            &p,
            &target,
            &default_groups(max_order),
            &CosetOpts::default(),
        )
        .unwrap();
        let f = out
            .found
            .first()
            .unwrap_or_else(|| panic!("nothing found; stats {:?}", out.stats));
        let hit = Graph::from_graph6(&f.graph6).unwrap();
        let r = analyse(&p, &hit, &AnalyseOpts::default());
        assert!(r.realization(Mode::Dr1Plus));
        assert!(types_match(&p, r.ty.as_ref().unwrap(), &target, Mode::Dr1Plus).unwrap());
    }

    #[test]
    fn finds_realizations_of_known_types() {
        assert_found_realizes(&Graph::complete(2), &Graph::cycle(5), 12);
        assert_found_realizes(&Graph::path(3), &Graph::cycle(6), 12);
        assert_found_realizes(
            &Graph::path(3),
            &Graph::from_edges(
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
            .unwrap(),
            18,
        );
    }

    /// `dpll` (drlib's exact free-orbital search) keeps exactly the hosts on whose
    /// copies the acting group is transitive: what it finds is found by the plain
    /// enumeration too, and every plain host with `Aut(B)` in the group range is
    /// rediscovered (up to isomorphism), even with an unbounded number of free orbitals.
    #[test]
    fn dpll_keeps_the_realizations_with_aut_b_in_range() {
        use crate::aut::canonical_form;
        let canon = |g6: &str| {
            canonical_form(&Graph::from_graph6(g6).unwrap(), None)
                .0
                .code()
        };
        for (y, host, max_order) in [
            (Graph::path(3), "E?Bw", 12),
            (Graph::path(3), "EIe_", 12),
            (Graph::complete(2), "Dhc", 10),
        ] {
            let p = Probe::new(&y).unwrap();
            let t = analyse(
                &p,
                &Graph::from_graph6(host).unwrap(),
                &AnalyseOpts::default(),
            )
            .ty
            .unwrap();
            let groups = default_groups(max_order);
            let base = CosetOpts {
                max_vertices: 12,
                stop_at_first: false,
                ..Default::default()
            };
            let plain = target_search(
                &p,
                &t,
                &groups,
                &CosetOpts {
                    max_extra: 1,
                    ..base.clone()
                },
            )
            .unwrap();
            let dp = target_search(
                &p,
                &t,
                &groups,
                &CosetOpts {
                    max_extra: 1000,
                    dpll: true,
                    ..base.clone()
                },
            )
            .unwrap();
            // non-normal stabilizers and the group pre-filter keep the same hosts
            let nn = target_search(
                &p,
                &t,
                &groups,
                &CosetOpts {
                    max_extra: 1000,
                    dpll: true,
                    non_normal: true,
                    ..base
                },
            )
            .unwrap();
            assert!(!plain.stats.timed_out && !dp.stats.timed_out && !nn.stats.timed_out);
            let ps: HashSet<Vec<u64>> = plain.found.iter().map(|f| canon(&f.graph6)).collect();
            for run in [&dp, &nn] {
                let ds: HashSet<Vec<u64>> = run.found.iter().map(|f| canon(&f.graph6)).collect();
                assert!(
                    !ds.is_empty() && ds.is_subset(&ps),
                    "{host}: dpll found a host the plain search did not"
                );
                for f in &plain.found {
                    if f.aut_order <= max_order as u128 {
                        assert!(
                            ds.contains(&canon(&f.graph6)),
                            "{host}: dpll lost {} (|Aut| = {})",
                            f.graph6,
                            f.aut_order
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn group_prefilters() {
        use crate::coset::{cyclic_degree, degree_lower_bound, group_quick_ok, non_normal_blocks};
        assert_eq!([1, 2, 6, 8, 12, 30].map(cyclic_degree), [0, 2, 5, 8, 7, 10]);
        let gs = default_groups(24);
        let s4 = gs.iter().find(|g| g.name == "S4").unwrap();
        assert_eq!(degree_lower_bound(s4), 4);
        let c12 = gs.iter().find(|g| g.name == "C12").unwrap();
        assert_eq!(degree_lower_bound(c12), 7);
        // P3 with H = <(0 2)>: one block {0,1,2} needs a non-normal stabilizer (h fixes 1, moves 0);
        // blocks {0,2} | {1} do not
        let h = PermGroup::new(3, vec![vec![2, 1, 0]]);
        assert_eq!(
            non_normal_blocks(&Type::new(h.clone(), &[0, 0, 0])),
            vec![0]
        );
        assert!(non_normal_blocks(&Type::new(h.clone(), &[0, 1, 0])).is_empty());
        let one = Type::new(h, &[0, 0, 0]);
        assert!(group_quick_ok(s4, &one, 4, true));
        assert!(!group_quick_ok(s4, &one, 3, false)); // S4 needs 4 points
        let c6 = gs.iter().find(|g| g.name == "C6").unwrap();
        assert!(group_quick_ok(c6, &one, 12, false));
        assert!(!group_quick_ok(c6, &one, 12, true)); // abelian: every subgroup is normal
    }

    #[test]
    fn spectator_orbits_reach_new_hosts() {
        // probe Bo, the type of E?Bw, hosts up to 8 vertices: one spectator orbit (a G-orbit
        // without probe vertices) gives hosts the plain search cannot build; all are verified
        use crate::aut::canonical_form;
        let p = Probe::new(&Graph::from_graph6("Bo").unwrap()).unwrap();
        let t = analyse(
            &p,
            &Graph::from_graph6("E?Bw").unwrap(),
            &AnalyseOpts::default(),
        )
        .ty
        .unwrap();
        let base = CosetOpts {
            max_vertices: 8,
            stop_at_first: false,
            ..Default::default()
        };
        let hosts = |out: &CosetOutcome| -> HashSet<Vec<u64>> {
            out.found
                .iter()
                .map(|f| {
                    let g = Graph::from_graph6(&f.graph6).unwrap();
                    let an = analyse(&p, &g, &AnalyseOpts::default());
                    assert!(
                        an.realization(Mode::Dr1Plus)
                            && types_match(&p, an.ty.as_ref().unwrap(), &t, Mode::Dr1Plus).unwrap()
                    );
                    canonical_form(&g, None).0.code()
                })
                .collect()
        };
        let plain = hosts(&target_search(&p, &t, &default_groups(12), &base).unwrap());
        let spec = hosts(
            &target_search(
                &p,
                &t,
                &default_groups(12),
                &CosetOpts {
                    spectators: 1,
                    ..base
                },
            )
            .unwrap(),
        );
        assert!(spec.difference(&plain).next().is_some());
    }

    #[test]
    fn semidirect_and_graph_groups_are_valid() {
        let gs = default_groups(24);
        // Z7:3Z3 has order 21, Z5:2Z4-type Frobenius F20 = Z5:2Z4 has order 20
        assert!(
            gs.iter()
                .any(|g| g.order() == 21 && g.name.starts_with("Z7:"))
        );
        assert!(
            gs.iter()
                .any(|g| g.order() == 20 && g.name.starts_with("Z5:"))
        );
        let gl = graph_like_groups(6, 48);
        assert!(!gl.is_empty());
        assert!(gl.iter().all(|g| g.order() > 1 && g.order() <= 48));
    }

    #[test]
    fn random_search_and_checkpoint() {
        let y = Graph::complete(2);
        let p = Probe::new(&y).unwrap();
        let host = Graph::cycle(5);
        let an = analyse(&p, &host, &AnalyseOpts::default());
        let target = an.ty.unwrap();
        let groups = default_groups(12);
        let opts = CosetOpts {
            random: Some((6, 30)),
            ..Default::default()
        };
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
        let r = random_target_search(&p, &target, &groups, &opts, deadline, 20000, 7).unwrap();
        let f = r
            .found
            .first()
            .expect("random search should find a C5-type host");
        let hit = Graph::from_graph6(&f.graph6).unwrap();
        let chk = analyse(&p, &hit, &AnalyseOpts::default());
        assert!(chk.realization(Mode::Dr1Plus));
        assert!(types_match(&p, chk.ty.as_ref().unwrap(), &target, Mode::Dr1Plus).unwrap());

        // checkpoint: a full run with no hit marks groups done; a second run skips them
        let impossible = Type::new(PermGroup::trivial(2), &[0, 0]); // half-arc-transitive type
        let path = std::env::temp_dir().join(format!("dr_ckpt_{}.txt", std::process::id()));
        let _ = std::fs::remove_file(&path);
        let small = default_groups(6);
        let o = CosetOpts {
            max_vertices: 8,
            ..Default::default()
        };
        let first = target_search_resumable(&p, &impossible, &small, &o, Some(&path)).unwrap();
        assert!(first.found.is_empty());
        let lines = std::fs::read_to_string(&path)
            .unwrap()
            .lines()
            .filter(|l| l.starts_with("done"))
            .count();
        assert_eq!(lines, small.len());
        let second = target_search_resumable(&p, &impossible, &small, &o, Some(&path)).unwrap();
        assert_eq!(second.stats.configs, 0);
        let _ = std::fs::remove_file(&path);
    }
}
