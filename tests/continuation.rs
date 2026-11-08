use caylex::*;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn commuting_tree_relations_are_skipped_without_losing_disjoint_group_actions() {
    let inputs = vec![
        Permutation::from_cycles(6, &[&[0, 1, 2]]).unwrap(),
        Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
        Permutation::from_cycles(6, &[&[3, 4, 5]]).unwrap(),
        Permutation::from_cycles(6, &[&[3, 4]]).unwrap(),
    ];
    let group = PermutationGroup::new(6, inputs.clone()).unwrap();
    assert_eq!(group.order().to_u128(), Some(36));
    assert!(group.stats().commuting_relations_skipped > 0);
    assert_eq!(group.orbits(), vec![vec![0, 1, 2], vec![3, 4, 5]]);
    group.verify().unwrap();
    let rebased = group.rebased(&[5, 2, 4]).unwrap();
    rebased.verify().unwrap();
    for p in group.elements(100).unwrap().unwrap() {
        assert!(rebased.contains(&p).unwrap());
        let slp = rebased.factorize_in_input_generators(&p).unwrap().unwrap();
        assert_eq!(slp.evaluate(&inputs).unwrap(), p);
    }
    let mut extended = group;
    extended
        .adjoin_generator(Permutation::from_cycles(6, &[&[2, 3]]).unwrap())
        .unwrap();
    assert_eq!(extended.order().to_u128(), Some(720));
    extended.verify().unwrap();
}

#[test]
fn transporter_with_trace_pruning_disabled_skips_incompatible_leaf_checks() {
    let left = Graph::new(
        vec![0; 6],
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
    .unwrap();
    let right = Graph::new(
        vec![0; 6],
        &[
            (0, 1),
            (1, 2),
            (2, 0),
            (3, 4),
            (4, 5),
            (5, 3),
            (0, 3),
            (1, 4),
            (2, 5),
        ],
    )
    .unwrap();
    struct Count<'a> {
        inner: GraphTransporter<'a>,
        checks: AtomicUsize,
    }
    impl Refiner for Count<'_> {
        fn degree(&self) -> usize {
            self.inner.degree()
        }
        fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
            self.inner.refine(p, side, ctx)
        }
        fn reaches_fixpoint(&self) -> bool {
            true
        }
        fn is_stabilizer(&self) -> bool {
            false
        }
        fn is_satisfied(&self, p: &Permutation) -> bool {
            self.checks.fetch_add(1, Ordering::Relaxed);
            self.inner.is_satisfied(p)
        }
    }
    let constraint = Count {
        inner: GraphTransporter::new(&left, &right).unwrap(),
        checks: AtomicUsize::new(0),
    };
    let result = SearchProblem::new(6)
        .with_refiner(&constraint)
        .unwrap()
        .transporter(SearchConfig {
            trace_pruning: false,
            ..SearchConfig::default()
        })
        .unwrap();
    assert!(result.permutation.is_none());
    assert!(result.stats.leaves > 0);
    assert_eq!(constraint.checks.load(Ordering::Relaxed), 0);
    assert_eq!(result.stats.rejected_leaves, 0);
}

#[test]
fn relative_canonicalization_matches_conjugated_group_orbits_on_all_five_vertex_graphs() {
    let q = Permutation::new(vec![2, 4, 1, 0, 3]).unwrap();
    let cycle = Permutation::from_cycles(5, &[&[0, 1, 2, 3, 4]]).unwrap();
    let groups = [
        vec![
            cycle.clone(),
            Permutation::new(vec![0, 4, 3, 2, 1]).unwrap(),
        ],
        vec![cycle, Permutation::from_cycles(5, &[&[0, 1, 2]]).unwrap()],
        vec![
            Permutation::from_cycles(5, &[&[0, 1, 2]]).unwrap(),
            Permutation::from_cycles(5, &[&[0, 1], &[3, 4]]).unwrap(),
            Permutation::from_cycles(5, &[&[3, 4]]).unwrap(),
        ],
    ];
    let pairs: Vec<_> = (1..5u32)
        .flat_map(|b| (0..b).map(move |a| (a, b)))
        .collect();
    let move_mask = |mask: usize, p: &Permutation| -> usize {
        let mut moved = 0;
        for (i, &(a, b)) in pairs.iter().enumerate() {
            if mask >> i & 1 == 0 {
                continue;
            }
            let (a, b) = (p.images()[a as usize], p.images()[b as usize]);
            let j = pairs
                .iter()
                .position(|&e| e == (a.min(b), a.max(b)))
                .unwrap();
            moved |= 1 << j;
        }
        moved
    };
    for generators in groups {
        let group = PermutationGroup::new(
            5,
            generators
                .into_iter()
                .map(|g| q.inverse().compose(&g).unwrap().compose(&q).unwrap())
                .collect(),
        )
        .unwrap();
        let elements = group.elements(120).unwrap().unwrap();
        let mut results = Vec::new();
        let mut code_orbits = std::collections::HashMap::new();
        for mask in 0..1024 {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter_map(|(i, &e)| (mask >> i & 1 == 1).then_some(e))
                .collect();
            let graph = Graph::new(vec![0; 5], &edges).unwrap();
            let result = canonical_in_group(&group, &graph, SearchConfig::default()).unwrap();
            assert!(group.contains(&result.canonical_label).unwrap());
            let expected = elements
                .iter()
                .filter(|p| move_mask(mask, p) == mask)
                .count();
            assert_eq!(result.stabilizer.order().to_u128(), Some(expected as u128));
            let orbit = elements.iter().map(|p| move_mask(mask, p)).min().unwrap();
            if let Some(previous) = code_orbits.insert(result.canonical_code.clone(), orbit) {
                assert_eq!(previous, orbit);
            }
            if mask % 113 == 0 {
                let plain = canonical_in_group(
                    &group,
                    &graph,
                    SearchConfig {
                        trace_pruning: false,
                        orbit_pruning: false,
                        coset_pruning: false,
                        dynamic_constraints: false,
                        ..SearchConfig::default()
                    },
                )
                .unwrap();
                assert_eq!(plain.canonical_code, result.canonical_code);
                assert_eq!(plain.stabilizer.order(), result.stabilizer.order());
            }
            results.push(result);
        }
        for (mask, result) in results.iter().enumerate() {
            for p in &elements {
                let moved = move_mask(mask, p);
                assert_eq!(result.canonical_code, results[moved].canonical_code);
                let witness = result
                    .canonical_label
                    .compose(&results[moved].canonical_label.inverse())
                    .unwrap();
                assert!(group.contains(&witness).unwrap());
                assert_eq!(move_mask(mask, &witness), moved);
            }
        }
    }
}

#[test]
fn integrated_joint_analysis_agrees_with_native_types_and_fusion() {
    use realization::{self as dr, native};
    let probes = [
        native::graph::Graph::path(3),
        native::graph::Graph::complete(3),
    ];
    let family = native::joint::Family::new(&probes).unwrap();
    for host in [
        native::graph::Graph::from_graph6("Cz").unwrap(),
        native::graph::Graph::from_edges(5, &[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)])
            .unwrap(),
    ] {
        let expected = native::joint::analyse_family(&family, &host, None);
        let (actual, group) = dr::analyze_family(&family, &host, SearchConfig::default()).unwrap();
        assert_eq!(actual.n_orbits, expected.n_orbits);
        assert_eq!(group.order().to_u128(), Some(expected.aut_size));
        assert_eq!(
            native::joint::joint_key(&family, &actual).unwrap(),
            native::joint::joint_key(&family, &expected).unwrap()
        );
        for (a, b) in actual.per.iter().zip(&expected.per) {
            assert_eq!((a.ncopies, a.t, a.c1), (b.ncopies, b.t, b.c1));
        }
    }
}
