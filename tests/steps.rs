use caylex::*;

#[test]
fn filtered_dense_inputs_keep_exact_slps_through_every_base_swap() {
    for n in 0..=5 {
        let inputs = if n < 2 {
            vec![Permutation::identity(n).unwrap()]
        } else {
            let symmetric = PermutationGroup::new(
                n,
                vec![
                    Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
                    Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
                ],
            )
            .unwrap();
            let mut inputs = symmetric.elements(120).unwrap().unwrap();
            inputs.push(inputs[0].clone());
            inputs
        };
        let group =
            PermutationGroup::with_base(n, inputs.clone(), &(0..n as u32).collect::<Vec<_>>())
                .unwrap();
        group.verify().unwrap();
        if n >= 3 {
            assert!(group.stats().jerrum_filters > 0);
        }
        let check = |g: &PermutationGroup| {
            for p in g.elements(120).unwrap().unwrap() {
                let slp = g.factorize_in_input_generators(&p).unwrap().unwrap();
                assert_eq!(slp.input_count(), inputs.len());
                assert_eq!(slp.evaluate(&inputs).unwrap(), p);
                assert_eq!(
                    g.evaluate_word(&g.factorize(&p).unwrap().unwrap()).unwrap(),
                    p
                );
            }
        };
        check(&group);
        for index in 0..n.saturating_sub(1) {
            let changed = group.with_adjacent_base_swap(index).unwrap();
            changed.verify().unwrap();
            assert_eq!(changed.order(), group.order());
            check(&changed);
        }
        let reversed = group
            .rebased(&(0..n as u32).rev().collect::<Vec<_>>())
            .unwrap();
        reversed.verify().unwrap();
        check(&reversed);
        assert!(group.with_adjacent_base_swap(n).is_err());
    }
}

#[test]
fn right_cosets_match_independent_lexicographic_minima_including_fixed_points() {
    for n in 0..=6 {
        let generators = if n >= 3 {
            vec![
                Permutation::from_cycles(n, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
            ]
        } else {
            vec![]
        };
        let group =
            PermutationGroup::with_base(n, generators, &(0..n as u32).rev().collect::<Vec<_>>())
                .unwrap();
        let p = Permutation::new((0..n as u32).rev().collect()).unwrap();
        let coset = group.right_coset(p.clone()).unwrap();
        let mut expected: Vec<_> = group
            .elements(10)
            .unwrap()
            .unwrap()
            .into_iter()
            .map(|g| g.compose(&p).unwrap())
            .collect();
        expected.sort_by(|a, b| a.images().cmp(b.images()));
        assert_eq!(coset.canonical_representative(), &expected[0]);
        assert_eq!(coset.witness().compose(&p).unwrap(), expected[0]);
        assert!(group.contains(coset.witness()).unwrap());
        for q in expected {
            assert!(coset.contains(&q).unwrap());
        }
        assert!(coset.elements(0).unwrap().is_none());
    }
}

#[test]
fn resource_scopes_cover_bsgs_and_postprocessing_without_resetting_deadlines() {
    let inputs = vec![Permutation::from_cycles(12, &[&(0..12).collect::<Vec<_>>()]).unwrap()];
    assert!(matches!(
        PermutationGroup::with_resource_limits(
            12,
            inputs,
            &[],
            BuildOptions::default(),
            ResourceLimits {
                time_limit_ms: Some(0),
                ..ResourceLimits::default()
            }
        ),
        Err(Error::TimeLimit { .. })
    ));
    let group = PermutationGroup::new(6, vec![Permutation::from_cycles(6, &[&[0, 1, 2]]).unwrap()])
        .unwrap();
    let _outer = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(10),
        ..ResourceLimits::default()
    })
    .unwrap();
    std::thread::sleep(std::time::Duration::from_millis(15));
    assert!(matches!(
        group.rebased(&[5, 4, 3, 2, 1, 0]),
        Err(Error::TimeLimit { .. })
    ));
}

#[test]
fn native_tuple_cache_and_known_automorphisms_use_the_core_backend() {
    use realization::native::{self, tuple_orbits::TupleOrbits};
    let inputs = vec![
        Permutation::from_cycles(6, &[&[1, 3, 5]]).unwrap(),
        Permutation::from_cycles(6, &[&[0, 2]]).unwrap(),
    ];
    let group = PermutationGroup::new(6, inputs.clone()).unwrap();
    let tuples = TupleOrbits::new(6, inputs.iter().map(|p| p.images().to_vec()).collect());
    let elements = group.elements(100).unwrap().unwrap();
    for a in 0..6 {
        for b in 0..6 {
            for c in 0..6 {
                let tuple = vec![a, b, c, a];
                let expected = elements
                    .iter()
                    .map(|p| {
                        tuple
                            .iter()
                            .map(|&v| p.images()[v as usize])
                            .collect::<Vec<_>>()
                    })
                    .min()
                    .unwrap();
                assert_eq!(tuples.canonical(&tuple), expected);
            }
        }
    }
    assert!(tuples.try_canonical_in_place(&mut [6]).is_err());
    assert_eq!(
        TupleOrbits::new(0, vec![]).canonical(&[]),
        Vec::<u32>::new()
    );
    let empty = native::graph::Graph::empty(0);
    let empty_action = TupleOrbits::new(0, vec![]);
    assert!(
        empty_action
            .try_canonical_embeddings(&empty, &empty, 0)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        empty_action
            .try_canonical_embeddings(&empty, &empty, 1)
            .unwrap(),
        Some(vec![vec![]])
    );
    let graph = native::graph::Graph::cycle(8);
    let automorphisms = native::aut::automorphism_group(&graph, None);
    let (plain, _) = native::aut::canonical_form(&graph, None);
    let (seeded, label) = native::aut::canonical_form_with_aut(&graph, None, &automorphisms);
    assert_eq!(plain, seeded);
    assert_eq!(graph.relabel(&label), seeded);
    let wrong =
        PermutationGroup::new(8, vec![Permutation::from_cycles(8, &[&[0, 1]]).unwrap()]).unwrap();
    let core = realization::from_native_graph(&graph).unwrap();
    assert!(
        core.analyze_with_automorphisms(&wrong, SearchConfig::default())
            .is_err()
    );
    assert!(
        native::aut::try_canonical_form(
            &graph,
            None,
            SearchConfig {
                time_limit_ms: Some(0),
                ..SearchConfig::default()
            }
        )
        .is_err()
    );
}

#[test]
fn dropping_outer_resource_scope_does_not_remove_a_live_inner_deadline() {
    let outer = ResourceScope::enter(ResourceLimits::default()).unwrap();
    let inner = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(10),
        ..ResourceLimits::default()
    })
    .unwrap();
    drop(outer);
    std::thread::sleep(std::time::Duration::from_millis(15));
    assert!(matches!(
        caylex_core::resources::checkpoint(),
        Err(Error::TimeLimit { .. })
    ));
    drop(inner);
    caylex_core::resources::checkpoint().unwrap();
}
