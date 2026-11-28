//! Timings of the symmetry reduction of the homomorphism search and of the
//! rewriting semantics on cases larger than `round6_bench` (release; the
//! median of the runs, in milliseconds), with a digest of each answer so
//! that two versions can be compared on their results as well as their
//! times.
//!
//! `cargo run --release -p caylex-cap --example search_review_bench [--
//! runs [filter]]`: `runs` runs per case (default 5), only the cases whose
//! name contains `filter` (the full list of homomorphisms is timed only
//! when its name, ending in ` all`, matches too).
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Copresheaves, NaturalMap};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::time::Instant;

fn schema() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    let e = edges.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(c), vec![e, v], maps).unwrap())
}

fn complete(c: &Arc<ValidatedFinCat>, n: u32) -> CSet {
    let mut edges = Vec::new();
    for a in 0..n {
        for b in 0..n {
            if a != b {
                edges.push((a, b));
            }
        }
    }
    graph(c, n as usize, &edges)
}

fn path(c: &Arc<ValidatedFinCat>, n: u32) -> CSet {
    let edges: Vec<(u32, u32)> = (0..n - 1).map(|i| (i, i + 1)).collect();
    graph(c, n as usize, &edges)
}

fn cycle(c: &Arc<ValidatedFinCat>, n: u32) -> CSet {
    let edges: Vec<(u32, u32)> = (0..n).map(|i| (i, (i + 1) % n)).collect();
    graph(c, n as usize, &edges)
}

/// `k` disjoint edges.
fn matching(c: &Arc<ValidatedFinCat>, k: u32) -> CSet {
    let edges: Vec<(u32, u32)> = (0..k).map(|i| (2 * i, 2 * i + 1)).collect();
    graph(c, 2 * k as usize, &edges)
}

/// A vertex with `k` edges out of it.
fn star(c: &Arc<ValidatedFinCat>, k: u32) -> CSet {
    let edges: Vec<(u32, u32)> = (1..=k).map(|i| (0, i)).collect();
    graph(c, k as usize + 1, &edges)
}

/// The chain `0 → 1 → … → n−1` with all composites (a preorder).
fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

fn digest(maps: &[NaturalMap]) -> u64 {
    let mut h = DefaultHasher::new();
    for m in maps {
        m.components().hash(&mut h);
    }
    h.finish()
}

fn median_ms(runs: usize, mut run: impl FnMut() -> (usize, u64)) -> (f64, usize, u64) {
    let mut times = Vec::new();
    let mut out = (0, 0);
    for _ in 0..runs {
        let start = Instant::now();
        out = run();
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    (times[times.len() / 2], out.0, out.1)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let filter = args.get(2).cloned().unwrap_or_default();
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let budget = Budget::default();
    let limit = 1 << 24;
    println!("case\tms\tcount\tdigest");
    let report = |name: String, (t, n, d): (f64, usize, u64)| {
        println!("{name}\t{t:.3}\t{n}\t{d:016x}");
    };
    let searches: Vec<(&str, CSet, CSet, SearchOptions, Vec<Symmetry>)> = vec![
        (
            "matching4 -> K4",
            matching(&c, 4),
            complete(&c, 4),
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Both],
        ),
        (
            "star5 -> K5",
            star(&c, 5),
            complete(&c, 5),
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Range, Symmetry::Both],
        ),
        (
            "C5 -> K5",
            cycle(&c, 5),
            complete(&c, 5),
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Range, Symmetry::Both],
        ),
        (
            "path7 -> K8",
            path(&c, 7),
            complete(&c, 8),
            SearchOptions::default(),
            vec![Symmetry::Range, Symmetry::Both],
        ),
        (
            "path6 -> K7 monic",
            path(&c, 6),
            complete(&c, 7),
            SearchOptions::monic(),
            vec![Symmetry::Range, Symmetry::Both],
        ),
        (
            "C6 -> C6 x2",
            cycle(&c, 6),
            {
                let mut edges: Vec<(u32, u32)> = (0..6).map(|i| (i, (i + 1) % 6)).collect();
                edges.extend((0..6).map(|i| (6 + i, 6 + (i + 1) % 6)));
                graph(&c, 12, &edges)
            },
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Range, Symmetry::Both],
        ),
        // Sets: `Aut(X) = Sym(6)` (720 elements) and `Sym(7)` (5040).
        (
            "6 points -> 4 points",
            graph(&c, 6, &[]),
            graph(&c, 4, &[]),
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Range, Symmetry::Both],
        ),
        (
            "7 points -> 3 points",
            graph(&c, 7, &[]),
            graph(&c, 3, &[]),
            SearchOptions::default(),
            vec![Symmetry::Domain, Symmetry::Range, Symmetry::Both],
        ),
        (
            "path10 -> K10",
            path(&c, 10),
            complete(&c, 10),
            SearchOptions::default(),
            vec![Symmetry::Range],
        ),
    ];
    for (name, x, y, options, symmetries) in &searches {
        // The full list of `path10 -> K10` has 10 · 9⁹ maps: only the
        // reduced one is timed.
        let all = format!("{name} all");
        if all.contains(&filter) && !name.starts_with("path10") {
            report(
                all,
                median_ms(runs, || {
                    let all = homsearch::homomorphisms(&graphs, x, y, options, limit).unwrap();
                    (all.len(), digest(&all))
                }),
            );
        }
        for &s in symmetries {
            let case = format!("{name} {s:?}");
            if !case.contains(&filter) {
                continue;
            }
            report(
                case,
                median_ms(runs, || {
                    let found =
                        homsearch::homomorphisms_up_to(&graphs, x, y, options, s, &budget, limit)
                            .unwrap();
                    (found.len(), digest(&found))
                }),
            );
        }
    }
    // Rewriting: delete the last element of a chain `C`-set (every element
    // of the chain above it dangles), and delete a vertex of a large graph.
    let n = 40;
    let chain_cat = chain(n);
    let chains = Copresheaves::new(Arc::clone(&chain_cat));
    // `X(i) = 0..m` with every map the identity, but `X(n−1)` has one more
    // element, the image of nothing.
    let m = 30;
    let sizes: Vec<usize> = (0..n).map(|i| if i + 1 == n { m + 1 } else { m }).collect();
    let generators = chain_cat.generating_set().to_vec();
    let gmaps: Vec<Vec<u32>> = generators
        .iter()
        .map(|&s| {
            let a = chain_cat.dom(s) as usize;
            (0..sizes[a] as u32).collect()
        })
        .collect();
    let target: CSet = Arc::new(
        Copresheaf::extend(Arc::clone(&chain_cat), sizes.clone(), &generators, gmaps).unwrap(),
    );
    let one_at_top = {
        let mut s = vec![0; n];
        s[n - 1] = 1;
        let maps = generators
            .iter()
            .map(|&g| vec![0; s[chain_cat.dom(g) as usize]])
            .collect();
        let point: CSet =
            Arc::new(Copresheaf::extend(Arc::clone(&chain_cat), s, &generators, maps).unwrap());
        let empty: CSet = Arc::new(
            Copresheaf::extend(
                Arc::clone(&chain_cat),
                vec![0; n],
                &generators,
                vec![Vec::new(); generators.len()],
            )
            .unwrap(),
        );
        let to = |x: &CSet| vec![Vec::new(); x.sizes().len()];
        Rule::new(
            &chains,
            NaturalMap::new(Arc::clone(&empty), Arc::clone(&point), to(&empty)).unwrap(),
            NaturalMap::new(Arc::clone(&empty), Arc::clone(&empty), to(&empty)).unwrap(),
        )
        .unwrap()
    };
    // The match onto element 0 of the top: everything at the lower objects
    // that maps to it dangles (one element per object).
    let mut components = vec![Vec::new(); n];
    components[n - 1] = vec![0];
    let at = NaturalMap::new(
        Arc::clone(one_at_top.pattern()),
        Arc::clone(&target),
        components,
    )
    .unwrap();
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let name = format!("chain{n} delete {semantics:?}");
        if !name.contains(&filter) {
            continue;
        }
        report(
            name,
            median_ms(runs, || {
                let out =
                    rewriting::rewrite_match_with(&chains, &one_at_top, &at, semantics).unwrap();
                let mut h = DefaultHasher::new();
                out.result.sizes().hash(&mut h);
                out.comatch.components().hash(&mut h);
                out.context_into_result.components().hash(&mut h);
                (out.result.sizes().iter().sum(), h.finish())
            }),
        );
    }
    // Delete the end of a path of 400 elements under one generator (the
    // monoid `s^401 = s^400`), numbered upward, next to another such path:
    // the whole first path dangles, one element per round of the old
    // shrinking.
    let k = 400u32;
    let table: Vec<Vec<u32>> = (0..=k)
        .map(|i| (0..=k).map(|j| (i + j).min(k)).collect())
        .collect();
    let successor = Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap());
    let paths = Copresheaves::new(Arc::clone(&successor));
    let next: Vec<u32> = (0..2 * k)
        .map(|i| {
            if i == k - 1 || i == 2 * k - 1 {
                i
            } else {
                i + 1
            }
        })
        .collect();
    let set_with = |sizes: usize, map: Vec<u32>| -> CSet {
        Arc::new(
            Copresheaf::extend(
                Arc::clone(&successor),
                vec![sizes],
                successor.generating_set(),
                vec![map],
            )
            .unwrap(),
        )
    };
    let (two_paths, point, nothing) = (
        set_with(2 * k as usize, next),
        set_with(1, vec![0]),
        set_with(0, vec![]),
    );
    let delete_point = Rule::new(
        &paths,
        NaturalMap::new(Arc::clone(&nothing), Arc::clone(&point), vec![vec![]]).unwrap(),
        NaturalMap::new(Arc::clone(&nothing), Arc::clone(&nothing), vec![vec![]]).unwrap(),
    )
    .unwrap();
    let at_end = NaturalMap::new(
        Arc::clone(&point),
        Arc::clone(&two_paths),
        vec![vec![k - 1]],
    )
    .unwrap();
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let name = format!("path{k} delete {semantics:?}");
        if !name.contains(&filter) {
            continue;
        }
        report(
            name,
            median_ms(runs, || {
                let out = rewriting::rewrite_match_with(&paths, &delete_point, &at_end, semantics)
                    .unwrap();
                let mut h = DefaultHasher::new();
                out.context_into_target.components().hash(&mut h);
                (out.result.sizes().iter().sum(), h.finish())
            }),
        );
    }
    // Delete a vertex of a graph with 2000 vertices on a cycle with chords,
    // at every match (SqPO and SPO), and find the matches.
    let v = 2000u32;
    let mut edges: Vec<(u32, u32)> = (0..v).map(|i| (i, (i + 1) % v)).collect();
    edges.extend((0..v).step_by(7).map(|i| (i, (i * 13 + 5) % v)));
    let big = graph(&c, v as usize, &edges);
    let point = graph(&c, 1, &[]);
    let empty = graph(&c, 0, &[]);
    let delete_vertex = Rule::new(
        &graphs,
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&point), vec![vec![], vec![]]).unwrap(),
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&empty), vec![vec![], vec![]]).unwrap(),
    )
    .unwrap();
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let name = format!("graph{v} delete each vertex {semantics:?}");
        if !name.contains(&filter) {
            continue;
        }
        let options = MatchOptions::new(semantics, true);
        let found =
            rewriting::matches_with(&graphs, &delete_vertex, &big, &options, limit).unwrap();
        let sample: Vec<&NaturalMap> = found.iter().step_by(20).collect();
        report(
            name,
            median_ms(runs, || {
                let mut h = DefaultHasher::new();
                let mut total = 0;
                for m in &sample {
                    let out = rewriting::rewrite_match_with(&graphs, &delete_vertex, m, semantics)
                        .unwrap();
                    out.result.sizes().hash(&mut h);
                    out.context_into_result.components().hash(&mut h);
                    total += out.result.sizes().iter().sum::<usize>();
                }
                (total, h.finish())
            }),
        );
    }
}
