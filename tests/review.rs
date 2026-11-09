use caylex::*;
use std::{
    collections::{BTreeSet, VecDeque},
    time::Duration,
};

fn closure(n: usize, generators: &[Permutation]) -> BTreeSet<Vec<u32>> {
    let identity: Vec<_> = (0..n as u32).collect();
    let mut seen = BTreeSet::from([identity.clone()]);
    let mut queue = VecDeque::from([identity]);
    while let Some(p) = queue.pop_front() {
        for g in generators {
            let q: Vec<_> = p.iter().map(|&v| g.images()[v as usize]).collect();
            if seen.insert(q.clone()) {
                queue.push_back(q);
            }
        }
    }
    seen
}

#[test]
fn colored_canonical_objects_keep_colors_and_reject_lossy_legacy_calls() {
    use realization::native::{aut, graph::Graph as NativeGraph};
    let empty = NativeGraph::empty(2);
    let a = aut::canonical_colored_form(&empty, &[0, 0]).0;
    let b = aut::canonical_colored_form(&empty, &[0, 1]).0;
    assert_eq!(a.graph, b.graph);
    assert_ne!(a, b);
    assert_ne!(a.canonical_code, b.canonical_code);
    assert!(aut::try_canonical_form(&empty, Some(&[0, 1]), SearchConfig::default()).is_err());
    let graph = NativeGraph::cycle(6);
    let colors = [7, 7, 3, 3, 11, 11];
    let p = [3, 0, 5, 2, 1, 4];
    let mut moved = vec![0; 6];
    for v in 0..6 {
        moved[p[v] as usize] = colors[v];
    }
    let (reference, label) = aut::canonical_colored_form(&graph, &colors);
    let changed = aut::canonical_colored_form(&graph.relabel(&p), &moved).0;
    assert_eq!(reference, changed);
    for v in 0..6 {
        assert_eq!(reference.colors[label[v] as usize], colors[v]);
    }
    let group = aut::automorphism_group(&graph, Some(&colors));
    assert_eq!(
        aut::try_canonical_colored_form_with_aut(&graph, &colors, &group, SearchConfig::default())
            .unwrap()
            .0,
        reference
    );
    assert!(aut::try_canonical_colored_form(&empty, &[0], SearchConfig::default()).is_err());
}

#[test]
fn automorphism_subgroup_verification_is_distinct_from_completeness() {
    use realization::native::{aut, graph::Graph as NativeGraph, perm::PermGroup};
    let graph = NativeGraph::cycle(4);
    let trivial = PermGroup::trivial(4);
    assert!(aut::verify_automorphism_subgroup(&graph, &trivial));
    assert!(
        !aut::try_verify_full_automorphism_group(&graph, &trivial, SearchConfig::default())
            .unwrap()
    );
    let complete = aut::automorphism_group(&graph, None);
    assert!(
        aut::try_verify_full_automorphism_group(&graph, &complete, SearchConfig::default())
            .unwrap()
    );
    let invalid = PermGroup::new(4, vec![vec![1, 0, 2, 3]]);
    assert!(!aut::verify_automorphism_subgroup(&graph, &invalid));
    // An incorrect legacy order hint is never a completeness certificate.
    let false_hint = PermGroup::with_known_order(4, vec![], 8);
    assert!(
        !aut::try_verify_full_automorphism_group(&graph, &false_hint, SearchConfig::default())
            .unwrap()
    );
}

#[test]
fn parallel_workers_inherit_outer_absolute_deadlines() {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<ResourceContext>();
    struct Slow(Graph);
    impl Refiner for Slow {
        fn degree(&self) -> usize {
            self.0.degree()
        }
        fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
            std::thread::sleep(Duration::from_millis(20));
            self.0.refine(p, side, ctx)
        }
        fn is_satisfied(&self, p: &Permutation) -> bool {
            self.0.is_satisfied(p)
        }
        fn supports_canonicalization(&self) -> bool {
            true
        }
        fn append_code(&self, order: &[u32], side: Side, code: &mut Vec<u64>) {
            self.0.append_code(order, side, code)
        }
    }
    let slow = Slow(Graph::new(vec![0; 3], &[]).unwrap());
    let _outer = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(10),
        ..ResourceLimits::default()
    })
    .unwrap();
    assert!(matches!(
        analyze_parallel(&[&slow, &slow], 2, SearchConfig::default()),
        Err(Error::TimeLimit { .. })
    ));
}

#[test]
fn captured_context_does_not_restart_the_parent_clock() {
    let outer = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(10),
        ..ResourceLimits::default()
    })
    .unwrap();
    let captured = ResourceContext::capture();
    drop(outer);
    std::thread::sleep(Duration::from_millis(15));
    assert!(
        std::thread::spawn(move || matches!(captured.enter(), Err(Error::TimeLimit { .. })))
            .join()
            .unwrap()
    );
    caylex_core::resources::checkpoint().unwrap();
}

#[cfg(windows)]
#[test]
fn interrupted_adjoin_restores_the_complete_group_and_input_lineage() {
    let n = 1_000_000;
    let mut group = PermutationGroup::new(n, vec![]).unwrap();
    let generator = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
    let used = caylex_core::resources::process_memory()
        .unwrap()
        .current_bytes;
    let budget = ResourceScope::enter(ResourceLimits {
        memory_limit_bytes: Some(used + 2 * 1024 * 1024),
        ..Default::default()
    })
    .unwrap();
    assert!(matches!(
        group.adjoin_generator(generator),
        Err(Error::MemoryLimit { .. })
    ));
    drop(budget);
    assert_eq!(group.order().to_u128(), Some(1));
    assert!(group.base().is_empty());
    assert_eq!(group.input_generators().len(), 0);
    group.verify().unwrap();
}

#[test]
fn native_parallel_scan_workers_inherit_the_deadline_inside_the_iterator() {
    use realization::native;
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    let graph = native::graph::Graph::path(2);
    let probe = native::copies::Probe::new(&graph).unwrap();
    let family = native::joint::Family::new(&[graph]).unwrap();
    for joint in [false, true] {
        let seen = Arc::new(AtomicBool::new(false));
        let worker_seen = seen.clone();
        let mut done = false;
        let source = std::iter::from_fn(move || {
            if !done {
                done = true;
                std::thread::sleep(Duration::from_millis(600));
                worker_seen.store(
                    matches!(
                        caylex_core::resources::checkpoint(),
                        Err(Error::TimeLimit { .. })
                    ),
                    Ordering::Relaxed,
                );
            }
            None::<String>
        });
        let _budget = ResourceScope::enter(ResourceLimits {
            time_limit_ms: Some(500),
            ..ResourceLimits::default()
        })
        .unwrap();
        if joint {
            assert!(
                native::joint::scan_family_stream(
                    &family,
                    source,
                    &native::joint::JointScanOpts {
                        jobs: 2,
                        ..Default::default()
                    }
                )
                .is_err()
            );
        } else {
            assert!(
                native::scan::scan_stream(
                    &probe,
                    source,
                    &native::scan::ScanOpts {
                        jobs: 2,
                        ..Default::default()
                    }
                )
                .is_err()
            );
        }
        assert!(seen.load(Ordering::Relaxed));
    }
}

#[test]
fn mixed_rebases_and_adjoins_preserve_independent_closures_and_input_slps() {
    let cases: serde_json::Value =
        serde_json::from_str(include_str!("../datasets/operation_sequences.json")).unwrap();
    for case in cases.as_array().unwrap() {
        let decode = |v: &serde_json::Value| {
            Permutation::new(
                v.as_array()
                    .unwrap()
                    .iter()
                    .map(|n| n.as_u64().unwrap() as u32)
                    .collect(),
            )
            .unwrap()
        };
        let mut inputs: Vec<_> = case["generators"]
            .as_array()
            .unwrap()
            .iter()
            .map(decode)
            .collect();
        let mut group = PermutationGroup::new(6, inputs.clone()).unwrap();
        for step in case["steps"].as_array().unwrap() {
            let base: Vec<_> = step["base"]
                .as_array()
                .unwrap()
                .iter()
                .map(|n| n.as_u64().unwrap() as u32)
                .collect();
            group = group.rebased(&base).unwrap();
            let p = decode(&step["adjoin"]);
            inputs.push(p.clone());
            group.adjoin_generator(p).unwrap();
            let expected = closure(6, &inputs);
            group.verify().unwrap();
            assert_eq!(group.order().to_u128(), Some(expected.len() as u128));
            assert_eq!(
                group
                    .elements(720)
                    .unwrap()
                    .unwrap()
                    .iter()
                    .map(|p| p.images().to_vec())
                    .collect::<BTreeSet<_>>(),
                expected
            );
            for images in expected.iter().step_by(19) {
                let p = Permutation::new(images.clone()).unwrap();
                assert_eq!(
                    group
                        .factorize_in_input_generators(&p)
                        .unwrap()
                        .unwrap()
                        .evaluate(&inputs)
                        .unwrap(),
                    p
                );
            }
        }
    }
}

#[test]
fn normalizer_pruning_matches_disabled_search_and_brute_force_on_block_actions() {
    let cases: serde_json::Value =
        serde_json::from_str(include_str!("../datasets/operation_sequences.json")).unwrap();
    let ambient = PermutationGroup::new(
        6,
        vec![
            Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap(),
            Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
        ],
    )
    .unwrap();
    for case in cases.as_array().unwrap() {
        let inputs: Vec<_> = case["generators"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| {
                Permutation::new(
                    v.as_array()
                        .unwrap()
                        .iter()
                        .map(|n| n.as_u64().unwrap() as u32)
                        .collect(),
                )
                .unwrap()
            })
            .collect();
        let h = PermutationGroup::new(6, inputs.clone()).unwrap();
        let explicit = closure(6, &inputs);
        let brute: BTreeSet<_> = ambient
            .elements(720)
            .unwrap()
            .unwrap()
            .into_iter()
            .filter(|p| {
                inputs.iter().all(|g| {
                    explicit.contains(p.inverse().compose(g).unwrap().compose(p).unwrap().images())
                })
            })
            .map(|p| p.images().to_vec())
            .collect();
        for config in [
            SearchConfig::default(),
            SearchConfig {
                dynamic_constraints: false,
                trace_pruning: false,
                orbit_pruning: false,
                coset_pruning: false,
                ..SearchConfig::default()
            },
        ] {
            let result = normalizer(&ambient, &h, config).unwrap();
            assert_eq!(
                result
                    .group
                    .elements(720)
                    .unwrap()
                    .unwrap()
                    .iter()
                    .map(|p| p.images().to_vec())
                    .collect::<BTreeSet<_>>(),
                brute
            );
        }
    }
}
