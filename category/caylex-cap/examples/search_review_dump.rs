//! A differential record of the homomorphism search, its symmetry reduction
//! and the rewriting semantics: random cases on several schemas (graphs, an
//! idempotent, a cyclic group, a composite, reflexive graphs, the walking
//! isomorphism, discrete objects), including disjoint unions of copies with
//! large automorphism groups, and one line per answer with a digest of
//! everything returned (the maps, their order, every part of a rewrite, the
//! errors). Two versions of the library agree on these cases exactly when
//! their outputs are equal.
//!
//! `cargo run --release -p caylex-cap --example search_review_dump [-- cases]`
//! (default 400 cases per schema).
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Category, Copresheaves, NaturalMap, Result};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn permutation(&mut self, n: usize) -> Vec<u32> {
        let mut p: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            p.swap(i, self.below(i + 1));
        }
        p
    }
}

fn category(
    objects: usize,
    ends: &[(u32, u32)],
    identities: &[u32],
    composites: &[(u32, u32, u32)],
) -> Arc<ValidatedFinCat> {
    let ids = identities.to_vec();
    let table = composites.to_vec();
    Arc::new(
        ValidatedFinCat::from_fn(
            objects,
            ends.iter().map(|e| e.0).collect(),
            ends.iter().map(|e| e.1).collect(),
            identities.to_vec(),
            move |f, g| {
                if ids.contains(&f) {
                    return Some(g);
                }
                if ids.contains(&g) {
                    return Some(f);
                }
                table.iter().find(|t| t.0 == f && t.1 == g).map(|t| t.2)
            },
        )
        .unwrap(),
    )
}

fn monoid(table: &[Vec<u32>]) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::monoid(table, 0).unwrap())
}

/// A random `C`-set with at most `max` elements per object (random maps at
/// the generators, tried until the relations hold).
fn random_cset(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let generators = c.generating_set().to_vec();
    loop {
        let sizes: Vec<usize> = (0..c.object_count()).map(|_| rng.below(max + 1)).collect();
        let mut maps = Vec::new();
        let mut possible = true;
        for &s in &generators {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            if sizes[a] > 0 && sizes[b] == 0 {
                possible = false;
                break;
            }
            maps.push((0..sizes[a]).map(|_| rng.below(sizes[b]) as u32).collect());
        }
        if possible && let Ok(x) = Copresheaf::extend(Arc::clone(c), sizes, &generators, maps) {
            return Arc::new(x);
        }
    }
}

fn reflexive() -> Arc<ValidatedFinCat> {
    category(
        2,
        &[(0, 0), (1, 1), (0, 1), (0, 1), (1, 0), (0, 0), (0, 0)],
        &[0, 1],
        &[
            (2, 4, 5),
            (3, 4, 6),
            (4, 2, 1),
            (4, 3, 1),
            (4, 5, 4),
            (4, 6, 4),
            (5, 2, 2),
            (5, 3, 2),
            (6, 2, 3),
            (6, 3, 3),
            (5, 5, 5),
            (5, 6, 5),
            (6, 5, 6),
            (6, 6, 6),
        ],
    )
}

fn random_reflexive(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let v = rng.below(max.min(4) + 1);
    let extra = if v == 0 { 0 } else { rng.below(4) };
    let e = v + extra;
    let p = rng.permutation(e);
    let (mut s, mut t, mut r) = (vec![0; e], vec![0; e], vec![0; v]);
    for i in 0..e {
        let (a, b) = if i < v {
            (i as u32, i as u32)
        } else {
            (rng.below(v) as u32, rng.below(v) as u32)
        };
        s[p[i] as usize] = a;
        t[p[i] as usize] = b;
        if i < v {
            r[i] = p[i];
        }
    }
    let generators = c.generating_set().to_vec();
    let maps = generators
        .iter()
        .map(|&g| match g {
            2 => s.clone(),
            3 => t.clone(),
            _ => r.clone(),
        })
        .collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![e, v], &generators, maps).unwrap())
}

fn walking_iso() -> Arc<ValidatedFinCat> {
    category(
        2,
        &[(0, 0), (1, 1), (0, 1), (1, 0)],
        &[0, 1],
        &[(2, 3, 0), (3, 2, 1)],
    )
}

fn random_iso(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let n = rng.below(max + 1);
    let f = rng.permutation(n);
    let mut g = vec![0; n];
    for (i, &j) in f.iter().enumerate() {
        g[j as usize] = i as u32;
    }
    let generators = c.generating_set().to_vec();
    let maps = generators
        .iter()
        .map(|&s| if s == 2 { f.clone() } else { g.clone() })
        .collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![n, n], &generators, maps).unwrap())
}

/// `k` copies of `x` side by side, the elements of each object renumbered
/// by a random permutation (large automorphism groups).
fn copies(x: &CSet, k: usize, rng: &mut Rng) -> CSet {
    let c = x.category();
    let sizes: Vec<usize> = x.sizes().iter().map(|&n| n * k).collect();
    let relabel: Vec<Vec<u32>> = sizes.iter().map(|&n| rng.permutation(n)).collect();
    let generators = c.generating_set().to_vec();
    let maps = generators
        .iter()
        .map(|&s| {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            let (na, nb) = (x.size(a as u32), x.size(b as u32));
            let mut map = vec![0; na * k];
            for copy in 0..k {
                for (e, &t) in x.map(s).iter().enumerate() {
                    let from = relabel[a][copy * na + e] as usize;
                    map[from] = relabel[b][copy * nb + t as usize];
                }
            }
            map
        })
        .collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), sizes, &generators, maps).unwrap())
}

type Generator = fn(&Arc<ValidatedFinCat>, &mut Rng, usize) -> CSet;

fn schemas() -> Vec<(&'static str, Arc<ValidatedFinCat>, Generator, usize)> {
    let graphs = category(2, &[(0, 0), (1, 1), (0, 1), (0, 1)], &[0, 1], &[]);
    let idempotent = monoid(&[vec![0, 1], vec![1, 1]]);
    let cyclic = monoid(&[vec![0, 1, 2], vec![1, 2, 0], vec![2, 0, 1]]);
    let composite = category(
        3,
        &[(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (0, 2)],
        &[0, 1, 2],
        &[(3, 4, 5)],
    );
    let idempotent_graphs = category(
        2,
        &[(0, 0), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1)],
        &[0, 1],
        &[(2, 4, 5), (3, 4, 6), (4, 4, 4), (5, 4, 5), (6, 4, 6)],
    );
    let discrete = {
        let ends: Vec<(u32, u32)> = (0..5).map(|i| (i, i)).collect();
        let ids: Vec<u32> = (0..5).collect();
        category(5, &ends, &ids, &[])
    };
    let sets = monoid(&[vec![0]]);
    vec![
        ("graphs", graphs, random_cset as Generator, 4),
        ("sets", sets, random_cset, 6),
        ("idempotent", idempotent, random_cset, 5),
        ("Z/3", cyclic, random_cset, 6),
        ("composite", composite, random_cset, 3),
        ("reflexive graphs", reflexive(), random_reflexive, 4),
        ("idempotent graphs", idempotent_graphs, random_cset, 4),
        ("walking iso", walking_iso(), random_iso, 5),
        ("discrete", discrete, random_cset, 2),
        ("successor", successor(5), random_cset, 5),
    ]
}

/// The monoid `{1, s, …, s^k}` with `s^{k+1} = s^k` (long paths of one
/// generator, so long chains of dangling elements).
fn successor(k: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..=k)
        .map(|i| (0..=k).map(|j| (i + j).min(k)).collect())
        .collect();
    monoid(&table)
}

fn digest_maps(maps: &[NaturalMap], h: &mut DefaultHasher) {
    maps.len().hash(h);
    for m in maps {
        m.components().hash(h);
    }
}

fn line<T>(name: &str, out: &Result<T>, hash: impl FnOnce(&T, &mut DefaultHasher)) {
    let mut h = DefaultHasher::new();
    match out {
        Ok(value) => hash(value, &mut h),
        Err(e) => format!("{e:?}").hash(&mut h),
    }
    let tag = if out.is_ok() { "ok" } else { "err" };
    println!("{name}\t{tag}\t{:016x}", h.finish());
}

fn digest_rewrite(r: &rewriting::Rewrite, h: &mut DefaultHasher) {
    r.context.sizes().hash(h);
    for f in [
        &r.interface_into_context,
        &r.context_into_target,
        &r.context_into_result,
        &r.comatch,
        &r.kept_interface,
        &r.kept_replacement,
    ] {
        f.source().sizes().hash(h);
        f.range().sizes().hash(h);
        f.components().hash(h);
    }
    r.result.sizes().hash(h);
    let c = r.result.category();
    for f in 0..c.morphism_count() as u32 {
        r.result.map(f).hash(h);
    }
}

fn random_options(rng: &mut Rng, x: &CSet, y: &CSet) -> SearchOptions {
    let mut options = SearchOptions {
        monic: rng.below(3) == 0,
        epic: rng.below(4) == 0,
        iso: rng.below(10) == 0,
        initial: Vec::new(),
    };
    let candidates: Vec<u32> = (0..x.sizes().len() as u32)
        .filter(|&a| x.size(a) > 0 && y.size(a) > 0)
        .collect();
    if !candidates.is_empty() && rng.below(3) == 0 {
        for _ in 0..1 + rng.below(2) {
            let a = candidates[rng.below(candidates.len())];
            let e = rng.below(x.size(a)) as u32;
            let v = rng.below(y.size(a)) as u32;
            options.initial.push((a, e, v));
        }
    }
    options
}

/// A random rule `L ← K → R`: `K` the largest sub-`C`-set inside random
/// marks of `L`, `r` the first homomorphism into a random `R` (or the
/// identity).
fn random_rule(cs: &Copresheaves, l: &CSet, r: &CSet, rng: &mut Rng) -> Option<Rule> {
    let c = cs.category();
    let mut keep: Vec<Vec<bool>> = l
        .sizes()
        .iter()
        .map(|&n| (0..n).map(|_| rng.below(3) != 0).collect())
        .collect();
    loop {
        let mut changed = false;
        for f in 0..c.morphism_count() as u32 {
            let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
            for (e, &t) in l.map(f).iter().enumerate() {
                if keep[a][e] && !keep[b][t as usize] {
                    keep[a][e] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let elements: Vec<Vec<u32>> = keep
        .iter()
        .map(|m| (0..m.len() as u32).filter(|&e| m[e as usize]).collect())
        .collect();
    let maps = (0..c.morphism_count() as u32)
        .map(|f| {
            let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
            elements[a]
                .iter()
                .map(|&e| {
                    let t = l.map(f)[e as usize];
                    elements[b].iter().position(|&g| g == t).unwrap() as u32
                })
                .collect()
        })
        .collect();
    let sizes = elements.iter().map(Vec::len).collect();
    let k: CSet = Arc::new(Copresheaf::new(Arc::clone(c), sizes, maps).unwrap());
    let left = NaturalMap::new(Arc::clone(&k), Arc::clone(l), elements).unwrap();
    let right = if rng.below(3) == 0 {
        cs.identity_morphism(&k)
    } else {
        let all = homsearch::homomorphisms(cs, &k, r, &SearchOptions::default(), 1 << 12).ok()?;
        if all.is_empty() {
            return None;
        }
        all[rng.below(all.len())].clone()
    };
    Rule::new(cs, left, right).ok()
}

fn main() {
    let cases: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(400);
    let budget = Budget::default();
    let limit = 1 << 18;
    let mut rng = Rng(0xD1FF_2026_1128);
    for (name, c, generate, max) in schemas() {
        let cs = Copresheaves::new(Arc::clone(&c));
        for case in 0..cases {
            let id = format!("{name}#{case}");
            // Large groups: copies of a small `C`-set on one side or both.
            let (x, y) = match case % 4 {
                0 => {
                    let small = generate(&c, &mut rng, max.min(2));
                    (
                        copies(&small, 2 + rng.below(3), &mut rng),
                        generate(&c, &mut rng, max),
                    )
                }
                1 => {
                    let small = generate(&c, &mut rng, max.min(2));
                    (
                        generate(&c, &mut rng, max),
                        copies(&small, 2 + rng.below(3), &mut rng),
                    )
                }
                _ => (generate(&c, &mut rng, max), generate(&c, &mut rng, max)),
            };
            let options = if case % 3 == 0 {
                SearchOptions::default()
            } else {
                random_options(&mut rng, &x, &y)
            };
            let all = homsearch::homomorphisms(&cs, &x, &y, &options, limit);
            line(&format!("{id} all"), &all, |m, h| digest_maps(m, h));
            for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
                let out =
                    homsearch::homomorphisms_up_to(&cs, &x, &y, &options, symmetry, &budget, limit);
                line(&format!("{id} {symmetry:?}"), &out, |m, h| {
                    digest_maps(m, h)
                });
            }
            // Rewriting with `x` as the pattern and `y` as the target.
            if case % 2 == 1 {
                continue;
            }
            let r = generate(&c, &mut rng, max.min(3));
            let Some(rule) = random_rule(&cs, &x, &r, &mut rng) else {
                continue;
            };
            for semantics in [Semantics::Dpo, Semantics::Sqpo, Semantics::Spo] {
                for monic in [false, true] {
                    let options = MatchOptions::new(semantics, monic);
                    let found = rewriting::matches_with(&cs, &rule, &y, &options, limit);
                    line(
                        &format!("{id} matches {semantics:?} {monic}"),
                        &found,
                        |m, h| digest_maps(m, h),
                    );
                    let first = rewriting::rewrite_with(&cs, &rule, &y, &options);
                    line(
                        &format!("{id} first {semantics:?} {monic}"),
                        &first,
                        |r, h| {
                            if let Some((m, out)) = r {
                                m.components().hash(h);
                                digest_rewrite(out, h);
                            }
                        },
                    );
                }
            }
            let Ok(all) =
                homsearch::homomorphisms(&cs, rule.pattern(), &y, &SearchOptions::default(), 64)
            else {
                continue;
            };
            for (i, m) in all.iter().enumerate() {
                for semantics in [Semantics::Dpo, Semantics::Sqpo, Semantics::Spo] {
                    let out = rewriting::rewrite_match_with(&cs, &rule, m, semantics);
                    line(
                        &format!("{id} rewrite {i} {semantics:?}"),
                        &out,
                        digest_rewrite,
                    );
                    let why = rewriting::applicability(&cs, &rule, m, semantics);
                    line(
                        &format!("{id} applicability {i} {semantics:?}"),
                        &why,
                        |w, h| w.hash(h),
                    );
                }
                let fpbc = rewriting::final_pullback_complement(&cs, rule.left(), m);
                line(&format!("{id} fpbc {i}"), &fpbc, |(k, d), h| {
                    k.components().hash(h);
                    d.components().hash(h);
                    d.source().sizes().hash(h);
                });
            }
        }
    }
}
