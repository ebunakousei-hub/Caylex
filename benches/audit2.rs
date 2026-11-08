// Shared unchanged with the pre-audit snapshot: only common public APIs used.
use caylex::*;
use std::hint::black_box;
use std::time::Instant;
enum Run {
    Group(SubgroupResult),
    Graph(GraphResult),
    Colored(ColoredDigraph),
}
fn bench(name: &str, mut job: impl FnMut() -> Result<Run>, repeats: usize) {
    black_box(job().ok());
    let mut samples = vec![];
    let mut status = "ok";
    let mut order = String::new();
    let (mut nodes, mut leaves, mut calls) = (0, 0, 0);
    for _ in 0..repeats {
        let start = Instant::now();
        let result = job();
        samples.push(start.elapsed().as_nanos());
        match &result {
            Ok(Run::Group(r)) => {
                order = r.group.order().to_string();
                nodes = r.stats.nodes;
                leaves = r.stats.leaves;
                calls = r.stats.refinement_calls;
            }
            Ok(Run::Graph(r)) => {
                order = r.automorphisms.order().to_string();
                nodes = r.stats.nodes;
                leaves = r.stats.leaves;
                calls = r.stats.refinement_calls;
            }
            Ok(Run::Colored(g)) => {
                order = g.degree().to_string();
            }
            Err(Error::SearchLimit { nodes: n, .. }) => {
                status = "node_limit";
                nodes = *n;
                order = String::from("unknown");
            }
            Err(error) => panic!("{name}: {error}"),
        }
        let _ = black_box(result);
    }
    samples.sort_unstable();
    let median = samples[samples.len() / 2];
    println!(
        "{name},{status},{median},{order},{nodes},{leaves},{calls},{}",
        samples
            .iter()
            .map(u128::to_string)
            .collect::<Vec<_>>()
            .join("|")
    );
}
fn main() {
    let repeats = std::env::var("CAYLEX_BENCH_REPEATS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(7)
        .max(1);
    println!("case,status,median_ns,order,nodes,leaves,refinement_calls,samples_ns");
    let n = 14;
    let cycle = Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap();
    let q = Permutation::new(vec![9, 2, 12, 5, 0, 11, 7, 13, 3, 8, 1, 6, 10, 4]).unwrap();
    let other = q.inverse().compose(&cycle).unwrap().compose(&q).unwrap();
    let c = PermutationGroup::new(n, vec![cycle.clone()]).unwrap();
    let h = PermutationGroup::new(n, vec![other]).unwrap();
    let symmetric = PermutationGroup::new(
        n,
        vec![cycle, Permutation::from_cycles(n, &[&[0, 1]]).unwrap()],
    )
    .unwrap();
    bench(
        "C14-intersection",
        || {
            intersection(
                &c,
                &h,
                SearchConfig {
                    node_limit: 1000,
                    ..SearchConfig::default()
                },
            )
            .map(Run::Group)
        },
        repeats,
    );
    bench(
        "C14-normalizer",
        || {
            normalizer(
                &symmetric,
                &c,
                SearchConfig {
                    node_limit: 3000,
                    ..SearchConfig::default()
                },
            )
            .map(Run::Group)
        },
        repeats,
    );
    let colors = vec![0; 64];
    let edges: Vec<_> = (0..1024u32)
        .map(|color| (color % 64, (13 * color + 7) % 64, color))
        .collect();
    bench(
        "colors1024-build",
        || ColoredDigraph::new(colors.clone(), &edges).map(Run::Colored),
        repeats,
    );
    let graph = ColoredDigraph::new(colors, &edges).unwrap();
    bench(
        "colors1024-analyze",
        || graph.analyze(SearchConfig::default()).map(Run::Graph),
        repeats,
    );
}
