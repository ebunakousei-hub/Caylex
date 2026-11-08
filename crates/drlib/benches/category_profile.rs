use std::{
    collections::BTreeMap,
    thread,
    time::{Duration, Instant},
};

use rust_drlib::{
    analyse::{AnalyseOpts, analyse},
    aut::{automorphism_group, canonical_form},
    category::{OrbitPresheaf, Realization, embeddings, induced_subobjects, profile},
    copies::Probe,
    graph::Graph,
    joint::{Family, JointScanOpts, analyse_family, joint_key, scan_family},
};

const PROFILE_RUNS: usize = 3;
const EMBEDDING_LIMIT: usize = 1_000_000;

struct ProbeCase {
    name: &'static str,
    graph: Graph,
}

struct CaseResult {
    name: &'static str,
    automorphisms: u128,
    subobject_classes: usize,
    baseline_subobjects: Duration,
    orbit_subobjects: Duration,
    profile_time: Duration,
    profile_levels: usize,
    pipeline_time: Duration,
}

fn main() {
    let cases = probe_cases();

    println!("Sequential baseline/reference comparisons:");
    let mut sequential_results = Vec::with_capacity(cases.len());
    for case in &cases {
        let baseline_started = Instant::now();
        let baseline_classes = canonicalize_every_subset(&case.graph);
        let baseline_time = baseline_started.elapsed();

        let pipeline_started = Instant::now();
        let action = automorphism_group(&case.graph, None);
        let orbit_started = Instant::now();
        let subobjects = induced_subobjects(&case.graph, case.graph.n());
        let orbit_time = orbit_started.elapsed();
        assert_eq!(
            subobjects
                .iter()
                .map(|subobject| (subobject.n(), subobject.code()))
                .collect::<Vec<_>>(),
            baseline_classes,
            "{}",
            case.name
        );

        let (profile_time, profile_levels) =
            measure_profile(&case.graph, action.generators().to_vec());
        let pipeline_time = pipeline_started.elapsed();
        sequential_results.push(CaseResult {
            name: case.name,
            automorphisms: action.order(),
            subobject_classes: subobjects.len(),
            baseline_subobjects: baseline_time,
            orbit_subobjects: orbit_time,
            profile_time,
            profile_levels,
            pipeline_time,
        });
    }
    print_results(&sequential_results);

    println!("\nParallel profile runs (one worker per probe):");
    let parallel_started = Instant::now();
    let parallel_results = thread::scope(|scope| {
        cases
            .iter()
            .map(|case| {
                scope.spawn(move || {
                    let pipeline_started = Instant::now();
                    let action = automorphism_group(&case.graph, None);
                    let started = Instant::now();
                    let subobjects = induced_subobjects(&case.graph, case.graph.n());
                    let subobject_time = started.elapsed();
                    let (profile_time, profile_levels) =
                        measure_profile(&case.graph, action.generators().to_vec());
                    (
                        case.name,
                        action.order(),
                        subobjects.len(),
                        subobject_time,
                        profile_time,
                        profile_levels,
                        pipeline_started.elapsed(),
                    )
                })
            })
            .map(|worker| worker.join().expect("benchmark worker panicked"))
            .collect::<Vec<_>>()
    });
    let parallel_wall = parallel_started.elapsed();
    for (name, automorphisms, classes, subobjects, profile, levels, pipeline) in parallel_results {
        println!(
            "{name:20} |Aut|={automorphisms:<8} classes={classes:<4} levels={levels:<3} \
             subobjects={:>8.2} ms profile={:>8.2} ms total={:>8.2} ms",
            millis(subobjects),
            millis(profile),
            millis(pipeline),
        );
    }
    let sequential_total: Duration = sequential_results
        .iter()
        .map(|result| result.pipeline_time)
        .sum();
    println!(
        "parallel wall={:.2} ms; sequential pipeline sum={:.2} ms; speedup={:.2}x",
        millis(parallel_wall),
        millis(sequential_total),
        sequential_total.as_secs_f64() / parallel_wall.as_secs_f64(),
    );

    println!("\nMinimal fusion & presheaf benchmarks (K3 < K4, C4 < K2,3):");
    bench_minimal_fusion();
}

fn k23_graph() -> Graph {
    Graph::from_edges(5, &[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]).unwrap()
}

fn octahedron_graph() -> Graph {
    // K_{2,2,2}: 6 vertices, non-edges (0,1), (2,3), (4,5); contains both K3, C4, and K2,3 subgraphs
    Graph::from_edges(
        6,
        &[
            (0, 2),
            (0, 3),
            (0, 4),
            (0, 5),
            (1, 2),
            (1, 3),
            (1, 4),
            (1, 5),
            (2, 4),
            (2, 5),
            (3, 4),
            (3, 5),
        ],
    )
    .unwrap()
}

fn bench_minimal_fusion() {
    // 1. K3 < K4 in K8 (complete cover benchmark) and octahedral/Johnson-type hosts
    let k3 = Graph::complete(3);
    let k4 = Graph::complete(4);
    let c4 = Graph::cycle(4);
    let k23 = k23_graph();

    for (label, sub, probe, host) in [
        ("K3 < K4 in K12", &k3, &k4, Graph::complete(12)),
        (
            "C4 < K2,3 in K3,4",
            &c4,
            &k23,
            Graph::empty(3).join(&Graph::empty(4)),
        ),
        ("K3 < C4 in octahedron", &k3, &c4, octahedron_graph()),
    ] {
        let t0 = Instant::now();
        let p = Probe::new(probe).unwrap();
        let an = analyse(&p, &host, &AnalyseOpts::default());
        let aut = automorphism_group(&host, None);
        let ps = OrbitPresheaf::with_order(
            &host,
            aut.generators().to_vec(),
            aut.order(),
            EMBEDDING_LIMIT,
        );
        let r = Realization::from_analysis(probe, &an, &ps).unwrap();
        let objs = induced_subobjects(probe, probe.n());
        let nat = r.check_naturality(&objs).unwrap();
        let prof = profile(&r, probe.n()).unwrap();
        // Restriction along embeddings sub -> probe
        let arrows = embeddings(sub, probe, 100).unwrap();
        let c_probe = ps.component(probe).unwrap();
        let mut restricted_classes = 0usize;
        for arrow in &arrows {
            for class in 0..c_probe.nclasses as u32 {
                let _ = ps.restrict(sub, probe, arrow, class).unwrap();
                restricted_classes += 1;
            }
        }
        assert!(nat);
        println!(
            "{label:24} levels={:<2} |O(Y)|={:<3} arrows={:<2} restrictions={:<3} time={:>7.2} ms",
            prof.len(),
            c_probe.nclasses,
            arrows.len(),
            restricted_classes,
            millis(t0.elapsed()),
        );
    }

    // 2. Family simultaneous realization scans for {K3, K4}, {C4, K2,3}, and {K3, C4} at n = 7
    for (fname, graphs, n) in [
        ("family {K3, K4} (n=7)", vec![k3.clone(), k4.clone()], 7),
        ("family {C4, K2,3} (n=7)", vec![c4.clone(), k23.clone()], 7),
        ("family {K3, C4} (n=7)", vec![k3, c4], 7),
    ] {
        let t0 = Instant::now();
        let fam = Family::new(&graphs).unwrap();
        let scan = scan_family(&fam, n, None, &JointScanOpts::default()).unwrap();
        let elapsed = t0.elapsed();
        let _ = (analyse_family, joint_key);
        println!(
            "{fname:24} hosts={:<4} exact={:<3} realized={:<2} joint_keys={:<2} time={:>7.2} ms",
            scan.read,
            scan.exact_tests,
            scan.realizations,
            scan.entries.len(),
            millis(elapsed),
        );
    }
}

fn probe_cases() -> Vec<ProbeCase> {
    let mut asymmetric_edges = Vec::new();
    let mut state = 0x6d2b_79f5_u32;
    for v in 1..12 {
        for u in 0..v {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            if state >> 31 == 1 {
                asymmetric_edges.push((u, v));
            }
        }
    }
    let asymmetric = Graph::from_edges(12, &asymmetric_edges).unwrap();
    let mut prism_edges = Graph::cycle(6).edges();
    prism_edges.extend((0..6).map(|v| (v, v + 6)));
    let prism = Graph::from_edges(12, &prism_edges).unwrap();

    vec![
        ProbeCase {
            name: "complete K12",
            graph: Graph::complete(12),
        },
        ProbeCase {
            name: "cycle C12",
            graph: Graph::cycle(12),
        },
        ProbeCase {
            name: "path P12",
            graph: Graph::path(12),
        },
        ProbeCase {
            name: "two K6 components",
            graph: Graph::complete(6).disjoint_union(&Graph::complete(6)),
        },
        ProbeCase {
            name: "hexagonal prism",
            graph: prism,
        },
        ProbeCase {
            name: "seeded irregular G12",
            graph: asymmetric,
        },
    ]
}

fn measure_profile(host: &Graph, generators: Vec<Vec<u32>>) -> (Duration, usize) {
    let probe_vertices = (0..4).collect::<Vec<_>>();
    let probe = host.induced(&probe_vertices);
    let expected_levels = induced_subobjects(&probe, probe.n()).len();
    let started = Instant::now();
    for _ in 0..PROFILE_RUNS {
        let presheaf = OrbitPresheaf::new(host, generators.clone(), EMBEDDING_LIMIT);
        let realization = Realization::new(
            &probe,
            probe_vertices.iter().map(|&vertex| vertex as u32).collect(),
            &presheaf,
        )
        .unwrap();
        let levels = profile(&realization, probe.n()).unwrap();
        assert_eq!(levels.len(), expected_levels);
    }
    (started.elapsed() / PROFILE_RUNS as u32, expected_levels)
}

fn print_results(results: &[CaseResult]) {
    println!(
        "{:20} {:>9} {:>8} {:>7} {:>11} {:>11} {:>11}",
        "probe", "|Aut|", "classes", "levels", "all subsets", "orbit-based", "profile/run"
    );
    for result in results {
        println!(
            "{:20} {:>9} {:>8} {:>7} {:>10.2}ms {:>10.2}ms {:>10.2}ms",
            result.name,
            result.automorphisms,
            result.subobject_classes,
            result.profile_levels,
            millis(result.baseline_subobjects),
            millis(result.orbit_subobjects),
            millis(result.profile_time),
        );
    }
}

fn millis(duration: Duration) -> f64 {
    duration.as_secs_f64() * 1000.0
}

fn canonicalize_every_subset(graph: &Graph) -> Vec<(usize, Vec<u64>)> {
    let mut classes = BTreeMap::new();
    for mask in 1_u32..(1_u32 << graph.n()) {
        let vertices = (0..graph.n())
            .filter(|&vertex| mask >> vertex & 1 == 1)
            .collect::<Vec<_>>();
        let (canonical, _) = canonical_form(&graph.induced(&vertices), None);
        classes.insert((canonical.n(), canonical.code()), ());
    }
    classes.into_keys().collect()
}
