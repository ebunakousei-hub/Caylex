//! Identical before/after harness; timing and allocation builds are separate.
use caylex::{
    Graph, MembershipWorkspace, Permutation, PermutationGroup, PrefixSifter, SearchConfig,
};
#[cfg(feature = "allocation-counting")]
mod allocations;
use serde_json::{Value, json};
use std::hint::black_box;
#[cfg(not(feature = "allocation-counting"))]
use std::time::Instant;

#[cfg(windows)]
#[cfg(not(feature = "allocation-counting"))]
fn memory() -> Value {
    use windows_sys::Win32::System::{
        ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS_EX},
        Threading::GetCurrentProcess,
    };
    // SAFETY: the output POD is aligned/initialized and its EX size is supplied.
    unsafe {
        let mut counters: PROCESS_MEMORY_COUNTERS_EX = std::mem::zeroed();
        counters.cb = std::mem::size_of_val(&counters) as u32;
        assert_ne!(
            K32GetProcessMemoryInfo(
                GetCurrentProcess(),
                (&mut counters as *mut PROCESS_MEMORY_COUNTERS_EX).cast(),
                counters.cb
            ),
            0
        );
        json!({"peak_private_commit_bytes":counters.PeakPagefileUsage,"peak_working_set_bytes":counters.PeakWorkingSetSize})
    }
}
#[cfg(not(windows))]
#[cfg(not(feature = "allocation-counting"))]
fn memory() -> Value {
    Value::Null
}
fn measure(mut f: impl FnMut(), _iterations: usize, order: String) -> Value {
    f(); // same untimed warmup for every process
    #[cfg(feature = "allocation-counting")]
    {
        allocations::start();
        f();
        let counts = allocations::stop();
        json!({"order":order,"allocations":counts})
    }
    #[cfg(not(feature = "allocation-counting"))]
    let start = Instant::now();
    #[cfg(not(feature = "allocation-counting"))]
    {
        for _ in 0.._iterations {
            f();
        }
        let elapsed = start.elapsed().as_nanos() as u64;
        json!({"iterations":_iterations,"elapsed_ns":elapsed,"ns_per_op":elapsed as f64/_iterations as f64,"order":order,"memory":memory(),"engine":caylex::ENGINE_VERSION})
    }
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let case = &args[0];
    let iterations = args[1].parse::<usize>().unwrap();
    assert!(iterations > 0);
    let dataset: Value = serde_json::from_str(&std::fs::read_to_string(&args[2]).unwrap()).unwrap();
    let output = if let Some(name) = case
        .strip_prefix("build:")
        .or_else(|| case.strip_prefix("member:"))
    {
        let (n, generators) = if name == "denseS6" {
            let symmetric = PermutationGroup::new(
                6,
                vec![
                    Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap(),
                    Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
                ],
            )
            .unwrap();
            (6, symmetric.elements(720).unwrap().unwrap())
        } else {
            let c = dataset
                .as_array()
                .unwrap()
                .iter()
                .find(|c| c["name"] == name)
                .unwrap();
            (
                c["degree"].as_u64().unwrap() as usize,
                c["generators"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|g| {
                        Permutation::new(
                            g.as_array()
                                .unwrap()
                                .iter()
                                .map(|x| x.as_u64().unwrap() as u32)
                                .collect(),
                        )
                        .unwrap()
                    })
                    .collect::<Vec<_>>(),
            )
        };
        let group = PermutationGroup::new(n, generators.clone()).unwrap();
        let order = group.order().to_string();
        if case.starts_with("build:") {
            let mut output = measure(
                || {
                    black_box(PermutationGroup::new(n, black_box(generators.clone())).unwrap());
                },
                iterations,
                order,
            );
            output["metrics"] = json!({"schreier_candidates":group.stats().schreier_candidates,"tree_edges_skipped":group.stats().tree_edges_skipped,"known_order_early_exits":group.stats().known_order_early_exits,"storage_lower_bound_bytes":group.storage_bytes_lower_bound(),"peak_transversal_cache_bytes":group.stats().peak_transversal_cache_bytes});
            output
        } else {
            let query = generators
                .iter()
                .fold(Permutation::identity(n).unwrap(), |p, g| {
                    p.compose(g).unwrap()
                });
            let mut workspace = MembershipWorkspace::default();
            assert!(group.contains(&query).unwrap());
            measure(
                || {
                    black_box(
                        group
                            .contains_with_workspace(black_box(&query), &mut workspace)
                            .unwrap(),
                    );
                },
                iterations,
                order,
            )
        }
    } else if let Some(n) = case.strip_prefix("prefix:C") {
        let n: usize = n.parse().unwrap();
        let cycle = Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap();
        let group = PermutationGroup::with_base(n, vec![cycle], &[n as u32 / 3]).unwrap();
        let mut sifter = PrefixSifter::new(group);
        let mut target = 0;
        measure(
            || {
                target = (target + 1) % n as u32;
                assert!(black_box(sifter.set_images(black_box(&[target])).unwrap()));
            },
            iterations,
            n.to_string(),
        )
    } else if case == "transporter:C257" {
        let n = 257;
        let group = PermutationGroup::new(
            n,
            vec![Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap()],
        )
        .unwrap();
        let left: Vec<_> = (0..64).collect();
        let right: Vec<_> = (103..167).collect();
        let probe =
            caylex::set_transporter(&group, &left, &right, SearchConfig::default()).unwrap();
        let mut output = measure(
            || {
                black_box(
                    caylex::set_transporter(&group, &left, &right, SearchConfig::default())
                        .unwrap(),
                );
            },
            iterations,
            "transporter".into(),
        );
        output["metrics"] = search_metrics(&probe.stats);
        output
    } else if case == "stabilizer:A16" {
        let g = PermutationGroup::new(
            16,
            vec![
                Permutation::from_cycles(16, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(16, &[&(1..16).collect::<Vec<_>>()]).unwrap(),
            ],
        )
        .unwrap();
        let order = g
            .pointwise_stabilizer(&[15, 5, 9])
            .unwrap()
            .order()
            .to_string();
        measure(
            || {
                black_box(g.pointwise_stabilizer(&[15, 5, 9]).unwrap());
            },
            iterations,
            order,
        )
    } else if case == "normalizer:blocks6" {
        let g = PermutationGroup::new(
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
            ],
        )
        .unwrap();
        let h = PermutationGroup::new(
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 3], &[1, 4], &[2, 5]]).unwrap(),
            ],
        )
        .unwrap();
        let order = caylex::normalizer(&g, &h, SearchConfig::default())
            .unwrap()
            .group
            .order()
            .to_string();
        measure(
            || {
                black_box(caylex::normalizer(&g, &h, SearchConfig::default()).unwrap());
            },
            iterations,
            order,
        )
    } else {
        let (n, edges) = match case.as_str() {
            "graph:edgeless10" => (10, vec![]),
            "graph:edgeless32" => (32, vec![]),
            "graph:edgeless64" => (64, vec![]),
            "graph:complete10" => (
                10,
                (0..10)
                    .flat_map(|v| (v + 1..10).map(move |w| (v, w)))
                    .collect(),
            ),
            "graph:complete32" => (
                32,
                (0..32)
                    .flat_map(|v| (v + 1..32).map(move |w| (v, w)))
                    .collect(),
            ),
            "graph:intransitive24" => (
                24,
                (0..24).map(|v| (v, (v / 8) * 8 + (v + 1) % 8)).collect(),
            ),
            "graph:cycle20" => (20, (0..20).map(|v| (v, (v + 1) % 20)).collect()),
            "graph:grid4" => {
                let mut e = Vec::new();
                for v in 0..16 {
                    if v % 4 < 3 {
                        e.push((v, v + 1));
                    }
                    if v < 12 {
                        e.push((v, v + 4));
                    }
                }
                (16, e)
            }
            "relative:regular12" => {
                let mut e: Vec<_> = (0..12).map(|v| (v, (v + 1) % 12)).collect();
                e.extend([(0, 6), (1, 3), (2, 8), (4, 9), (5, 11), (7, 10)]);
                (12, e)
            }
            _ => panic!("unknown case {case}"),
        };
        let graph = Graph::new(vec![0; n], &edges).unwrap();
        if case.starts_with("relative:") {
            let ambient = PermutationGroup::new(
                n,
                vec![
                    Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
                    Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
                ],
            )
            .unwrap();
            let order = caylex::canonical_in_group(&ambient, &graph, SearchConfig::default())
                .unwrap()
                .stabilizer
                .order()
                .to_string();
            measure(
                || {
                    black_box(
                        caylex::canonical_in_group(&ambient, &graph, SearchConfig::default())
                            .unwrap(),
                    );
                },
                iterations,
                order,
            )
        } else {
            let probe = graph.analyze(SearchConfig::default()).unwrap();
            let order = probe.automorphisms.order().to_string();
            let mut output = measure(
                || {
                    black_box(graph.analyze(SearchConfig::default()).unwrap());
                },
                iterations,
                order,
            );
            output["metrics"] = search_metrics(&probe.stats);
            output
        }
    };
    println!("{output}");
}

fn search_metrics(s: &caylex::SearchStats) -> Value {
    json!({"nodes":s.nodes,"leaves":s.leaves,"refinement_calls":s.refinement_calls,"orbit_pruned":s.orbit_pruned,"prefix_closure_products":s.prefix_closure_products,"reported_peak_bytes":s.peak_memory_bytes})
}
