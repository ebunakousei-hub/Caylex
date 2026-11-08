// This harness intentionally uses only APIs shared by the pre-review snapshot
// and current engine, so both binaries can run identical workloads.
use caylex::{Graph, MembershipWorkspace, Permutation, PermutationGroup, SearchConfig};
use std::hint::black_box;
use std::time::Instant;
fn median(v: &mut [u128]) -> u128 {
    v.sort_unstable();
    v[v.len() / 2]
}
fn row(name: &str, kind: &str, samples: &mut [u128], order: String, nodes: u64, leaves: u64) {
    let middle = median(samples);
    println!(
        "{name},{kind},{middle},{order},{nodes},{leaves},{}",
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
    println!("case,kind,median_ns,order,nodes,leaves,samples_ns");
    let cycle = Permutation::from_cycles(257, &[&(0..257).collect::<Vec<_>>()]).unwrap();
    let group = PermutationGroup::new(257, vec![cycle.clone()]).unwrap();
    let swap = Permutation::from_cycles(257, &[&[0, 1]]).unwrap();
    for mixed in [false, true] {
        let queries: Vec<_> = (0..256)
            .map(|i| {
                let p = cycle.pow(64 + ((i * 73) % 129));
                if mixed && i % 2 == 1 {
                    p.compose(&swap).unwrap()
                } else {
                    p
                }
            })
            .collect();
        let mut workspace = MembershipWorkspace::default();
        for (i, p) in queries.iter().enumerate() {
            assert_eq!(
                group.contains_with_workspace(p, &mut workspace).unwrap(),
                !mixed || i % 2 == 0
            );
        }
        let mut samples = Vec::new();
        for _ in 0..repeats {
            let start = Instant::now();
            for _ in 0..4 {
                for p in &queries {
                    black_box(
                        group
                            .contains_with_workspace(black_box(p), &mut workspace)
                            .unwrap(),
                    );
                }
            }
            samples.push(start.elapsed().as_nanos() / 1024);
        }
        row(
            if mixed {
                "C257-deep-mixed"
            } else {
                "C257-deep-positive"
            },
            "membership",
            &mut samples,
            group.order().to_string(),
            0,
            0,
        );
    }
    let g = PermutationGroup::new(
        16,
        vec![
            Permutation::from_cycles(16, &[&[0, 1, 2]]).unwrap(),
            Permutation::from_cycles(16, &[&(1..16).collect::<Vec<_>>()]).unwrap(),
        ],
    )
    .unwrap();
    black_box(g.pointwise_stabilizer(&[15, 5, 9]).unwrap());
    let mut samples = vec![];
    for _ in 0..repeats {
        let start = Instant::now();
        black_box(g.pointwise_stabilizer(&[15, 5, 9]).unwrap());
        samples.push(start.elapsed().as_nanos());
    }
    row(
        "A16-nonprefix-stabilizer",
        "stabilizer",
        &mut samples,
        g.pointwise_stabilizer(&[15, 5, 9])
            .unwrap()
            .order()
            .to_string(),
        0,
        0,
    );
    let mut regular: Vec<_> = (0..12).map(|v| (v, (v + 1) % 12)).collect();
    regular.extend([(0, 6), (1, 3), (2, 8), (4, 9), (5, 11), (7, 10)]);
    let mut grid = vec![];
    for y in 0..4 {
        for x in 0..4 {
            let v = y * 4 + x;
            if x < 3 {
                grid.push((v, v + 1));
            }
            if y < 3 {
                grid.push((v, v + 4));
            }
        }
    }
    for (name, n, edges) in [
        ("edgeless-10", 10, vec![]),
        ("cycle-20", 20, (0..20).map(|v| (v, (v + 1) % 20)).collect()),
        ("regular-12", 12, regular),
        ("grid-4x4", 16, grid),
    ] {
        let graph = Graph::new(vec![0; n], &edges).unwrap();
        let expected = graph.analyze(SearchConfig::default()).unwrap();
        let mut samples = vec![];
        for _ in 0..repeats {
            let start = Instant::now();
            let result = graph.analyze(SearchConfig::default()).unwrap();
            samples.push(start.elapsed().as_nanos());
            assert_eq!(result.automorphisms.order(), expected.automorphisms.order());
            black_box(result);
        }
        row(
            name,
            "graph",
            &mut samples,
            expected.automorphisms.order().to_string(),
            expected.stats.nodes,
            expected.stats.leaves,
        );
    }
}
