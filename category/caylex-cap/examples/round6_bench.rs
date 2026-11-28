//! Timings of the round-6 features (release; the median of 5 runs, in
//! milliseconds): the homomorphism search with and without the symmetry
//! reduction, the rewriting semantics, and Ext over group algebras.
use caylex_bsgs::PermutationGroup;
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::representations::Representations;
use caylex_cap::resolutions;
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Copresheaves, NaturalMap};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use caylex_permutation::Permutation;
use std::sync::Arc;
use std::time::Instant;

fn median_ms(mut run: impl FnMut() -> usize) -> (f64, usize) {
    let mut times = Vec::new();
    let mut out = 0;
    for _ in 0..5 {
        let start = Instant::now();
        out = run();
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    (times[2], out)
}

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

fn main() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let budget = Budget::default();
    let limit = 1 << 22;
    println!("case\tms\tcount");
    for (name, x, y) in [
        (
            "path5 -> K6",
            graph(&c, 5, &[(0, 1), (1, 2), (2, 3), (3, 4)]),
            complete(&c, 6),
        ),
        ("K3 -> K5", complete(&c, 3), complete(&c, 5)),
        (
            "C4 -> K4",
            graph(&c, 4, &[(0, 1), (1, 2), (2, 3), (3, 0)]),
            complete(&c, 4),
        ),
    ] {
        let o = SearchOptions::default();
        let (t, n) = median_ms(|| {
            homsearch::homomorphisms(&graphs, &x, &y, &o, limit)
                .unwrap()
                .len()
        });
        println!("{name} all\t{t:.3}\t{n}");
        for s in [Symmetry::Range, Symmetry::Domain, Symmetry::Both] {
            let (t, n) = median_ms(|| {
                homsearch::homomorphisms_up_to(&graphs, &x, &y, &o, s, &budget, limit)
                    .unwrap()
                    .len()
            });
            println!("{name} {s:?}\t{t:.3}\t{n}");
        }
    }
    // Delete a vertex, in a graph of 12 vertices on a cycle with chords.
    let point = graph(&c, 1, &[]);
    let empty = graph(&c, 0, &[]);
    let rule = Rule::new(
        &graphs,
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&point), vec![vec![], vec![]]).unwrap(),
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&empty), vec![vec![], vec![]]).unwrap(),
    )
    .unwrap();
    let mut edges: Vec<(u32, u32)> = (0..12).map(|i| (i, (i + 1) % 12)).collect();
    edges.extend((0..12).step_by(3).map(|i| (i, (i + 6) % 12)));
    let g = graph(&c, 13, &edges);
    for semantics in [Semantics::Dpo, Semantics::Sqpo, Semantics::Spo] {
        let options = MatchOptions::new(semantics, false);
        let (t, n) = median_ms(|| {
            let found = rewriting::matches_with(&graphs, &rule, &g, &options, limit).unwrap();
            for m in &found {
                if semantics != Semantics::Dpo || found.len() < 2 {
                    rewriting::rewrite_match_with(&graphs, &rule, m, semantics).unwrap();
                }
            }
            found.len()
        });
        println!("delete a vertex {semantics:?}\t{t:.3}\t{n}");
    }
    // Ext over group algebras.
    let group = |degree: usize, generators: &[&[u32]]| {
        PermutationGroup::new(
            degree,
            generators
                .iter()
                .map(|g| Permutation::new(g.to_vec()).unwrap())
                .collect(),
        )
        .unwrap()
    };
    for (name, g, p, up_to) in [
        ("Z/2 at 2", group(2, &[&[1, 0]]), 2, 10),
        (
            "Klein four at 2",
            group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]]),
            2,
            6,
        ),
        ("S_3 at 3", group(3, &[&[1, 0, 2], &[1, 2, 0]]), 3, 8),
    ] {
        let reps = Representations::of_group(&g, p, 1000).unwrap();
        let k = reps.trivial();
        let (t, n) = median_ms(|| {
            resolutions::ext_dimensions(&reps, &k, &k, up_to)
                .unwrap()
                .iter()
                .sum()
        });
        println!("Ext^0..{up_to}(k, k), {name}\t{t:.3}\t{n}");
    }
}
