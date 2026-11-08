use caylex::{MembershipWorkspace, Permutation, PermutationGroup};
use std::hint::black_box;
use std::time::Instant;

fn median(values: &mut [u128]) -> u128 {
    values.sort_unstable();
    values[values.len() / 2]
}

fn main() {
    let repeats = std::env::var("CAYLEX_BENCH_REPEATS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(7)
        .max(1);
    let cases: serde_json::Value =
        serde_json::from_str(include_str!("../datasets/benchmark_groups.json")).unwrap();
    println!(
        "case,degree,order,repeats,build_median_ns,membership_median_ns,storage_bytes_lower_bound,peak_transversal_cache_bytes,schreier_candidates"
    );
    for case in cases.as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let degree = case["degree"].as_u64().unwrap() as usize;
        let generators: Vec<_> = case["generators"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| {
                Permutation::new(
                    p.as_array()
                        .unwrap()
                        .iter()
                        .map(|x| x.as_u64().unwrap() as u32)
                        .collect(),
                )
                .unwrap()
            })
            .collect();
        // Parsing and input clones are outside the timed region. Each timed
        // build consumes fresh generators; one untimed warmup comes first.
        black_box(PermutationGroup::new(degree, generators.clone()).unwrap());
        let mut timings = Vec::new();
        for _ in 0..repeats {
            let input = generators.clone();
            let start = Instant::now();
            let group = PermutationGroup::new(degree, input).unwrap();
            timings.push(start.elapsed().as_nanos());
            black_box(group);
        }
        let group = PermutationGroup::new(degree, generators.clone()).unwrap();
        group.verify().unwrap();
        let query = generators
            .iter()
            .fold(Permutation::identity(degree).unwrap(), |p, q| {
                p.compose(q).unwrap()
            });
        let mut workspace = MembershipWorkspace::default();
        assert!(
            group
                .contains_with_workspace(&query, &mut workspace)
                .unwrap()
        );
        let mut query_times = Vec::new();
        for _ in 0..repeats {
            let start = Instant::now();
            for _ in 0..1000 {
                black_box(
                    group
                        .contains_with_workspace(black_box(&query), &mut workspace)
                        .unwrap(),
                );
            }
            query_times.push(start.elapsed().as_nanos() / 1000);
        }
        println!(
            "{name},{degree},{},{repeats},{},{},{},{},{}",
            group.order(),
            median(&mut timings),
            median(&mut query_times),
            group.storage_bytes_lower_bound(),
            group.stats().peak_transversal_cache_bytes,
            group.stats().schreier_candidates
        );
    }
}
