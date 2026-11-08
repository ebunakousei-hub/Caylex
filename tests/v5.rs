use caylex::realization::{self as dr, native::graph::Graph as NativeGraph};
use caylex::*;

fn all_permutations(n: usize) -> Vec<Permutation> {
    fn extend(v: &mut [u32], i: usize, out: &mut Vec<Permutation>) {
        if i == v.len() {
            out.push(Permutation::new(v.to_vec()).unwrap());
            return;
        }
        for j in i..v.len() {
            v.swap(i, j);
            extend(v, i + 1, out);
            v.swap(i, j);
        }
    }
    let mut out = vec![];
    extend(&mut (0..n as u32).collect::<Vec<_>>(), 0, &mut out);
    out
}

#[test]
fn arbitrary_u128_order_factors_do_not_overflow_intermediates() {
    let mut value = GroupOrder::one();
    value.multiply_u128(u128::MAX);
    assert_eq!(value.to_u128(), Some(u128::MAX));
    value.multiply_u128(u128::MAX);
    assert_eq!(
        value.to_string(),
        "115792089237316195423570985008687907852589419931798687112530834793049593217025"
    );
    value.multiply_u128(0);
    assert_eq!(value.to_string(), "0");
    for factor in [u32::MAX as u128 + 1, 1_000_000_000_000_000_001, u128::MAX] {
        let mut v = GroupOrder::one();
        v.multiply_u128(factor);
        assert_eq!(v.to_u128(), Some(factor));
    }
}

#[test]
fn coset_shortcuts_without_trace_pruning_match_unpruned_small_graphs() {
    for n in 0..=5 {
        let pairs: Vec<_> = (1..n as u32)
            .flat_map(|b| (0..b).map(move |a| (a, b)))
            .collect();
        for mask in 0..1usize << pairs.len() {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter_map(|(i, &edge)| ((mask >> i) & 1 == 1).then_some(edge))
                .collect();
            let graph = Graph::new(vec![0; n], &edges).unwrap();
            let oracle = graph
                .analyze(SearchConfig {
                    trace_pruning: false,
                    coset_pruning: false,
                    orbit_pruning: false,
                    ..SearchConfig::default()
                })
                .unwrap();
            for orbit_pruning in [false, true] {
                let checked = graph
                    .analyze(SearchConfig {
                        trace_pruning: false,
                        coset_pruning: true,
                        orbit_pruning,
                        ..SearchConfig::default()
                    })
                    .unwrap();
                assert_eq!(
                    checked.canonical_code, oracle.canonical_code,
                    "n={n} mask={mask}"
                );
                assert_eq!(checked.automorphisms.order(), oracle.automorphisms.order());
                for g in checked.automorphisms.generators() {
                    assert!(graph.is_automorphism(g).unwrap());
                }
            }
        }
    }
}

#[test]
fn loop_colours_refine_the_root_and_transporters_keep_stabilizer_semantics() {
    let edges = [(0, 0, 7), (1, 2, 7), (2, 3, 7), (3, 1, 7)];
    let graph = ColoredDigraph::new(vec![0; 4], &edges).unwrap();
    let result = graph.analyze(SearchConfig::default()).unwrap();
    assert_eq!(result.automorphisms.order().to_u128(), Some(3));
    assert_eq!(result.rbase.points, vec![1]);
    let same = ColoredDigraphTransporter::new(&graph, &graph).unwrap();
    assert!(same.is_stabilizer());
    let subgroup = SearchProblem::new(4)
        .with_refiner(&same)
        .unwrap()
        .subgroup(SearchConfig::default())
        .unwrap();
    assert_eq!(subgroup.group.order(), result.automorphisms.order());
    let q = Permutation::new(vec![1, 2, 3, 0]).unwrap();
    let mapped: Vec<_> = edges
        .iter()
        .map(|&(a, b, c)| (q.images()[a as usize], q.images()[b as usize], c))
        .collect();
    let other = ColoredDigraph::new(vec![0; 4], &mapped).unwrap();
    let found = graph
        .isomorphism_to(&other, SearchConfig::default())
        .unwrap()
        .unwrap();
    assert!(
        ColoredDigraphTransporter::new(&graph, &other)
            .unwrap()
            .is_satisfied(&found)
    );
    let missing = ColoredDigraph::new(vec![0; 4], &[]).unwrap();
    assert!(
        graph
            .isomorphism_to(
                &missing,
                SearchConfig {
                    node_limit: 0,
                    ..SearchConfig::default()
                }
            )
            .unwrap()
            .is_none()
    );
}

#[test]
fn centralizers_separate_generator_cycle_lengths_at_the_root() {
    let symmetric = PermutationGroup::new(
        6,
        vec![
            Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap(),
            Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
        ],
    )
    .unwrap();
    let h = PermutationGroup::new(
        6,
        vec![Permutation::from_cycles(6, &[&[0, 1], &[2, 3, 4]]).unwrap()],
    )
    .unwrap();
    let answer = centralizer(
        &symmetric,
        &h,
        SearchConfig {
            depth_limit: 2,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(answer.group.order().to_u128(), Some(6));
    assert!(answer.rbase.points.len() <= 2);
    for p in all_permutations(6) {
        let expected = h
            .generators()
            .all(|g| p.compose(g).unwrap() == g.compose(&p).unwrap());
        assert_eq!(answer.group.contains(&p).unwrap(), expected);
    }
}

#[test]
fn realization_above_u128_order_uses_exact_stabilizer_comparison() {
    let probe = dr::from_native_graph(&NativeGraph::complete(7)).unwrap();
    let host = dr::from_native_graph(&NativeGraph::complete(35)).unwrap();
    let result = dr::analyze(&probe, &host, SearchConfig::default()).unwrap();
    assert_eq!(
        result.automorphisms.order().to_string(),
        "10333147966386144929666651337523200000000"
    );
    assert_eq!(result.automorphisms.order().to_u128(), None);
    assert_eq!(result.result.ncopies, 6_724_520);
    assert!(result.result.t && result.result.c1);
    assert_eq!(result.result.ty.as_ref().unwrap().h.order(), 5040);
    assert_eq!(result.result.ty.as_ref().unwrap().pi, vec![0; 7]);
    assert_eq!(
        dr::to_native_group(&result.automorphisms).order(),
        u128::MAX
    );
    let native_group = dr::to_native_group(&result.automorphisms);
    let stabilizer = native_group.stabilizer(0);
    assert_eq!(
        stabilizer.order(),
        295232799039604140847618609643520000000u128
    );
    assert!(stabilizer.contains(Permutation::from_cycles(35, &[&[1, 2]]).unwrap().images()));
    assert!(!stabilizer.contains(Permutation::from_cycles(35, &[&[0, 1]]).unwrap().images()));
    let wrong = dr::from_native_graph(&NativeGraph::path(3)).unwrap();
    assert_eq!(
        dr::analyze(&wrong, &host, SearchConfig::default())
            .unwrap()
            .result
            .ncopies,
        0
    );
}

#[test]
fn words_and_tuple_witnesses_match_independent_group_closure() {
    for generators in [
        vec![vec![1, 2, 3, 4, 0]],
        vec![vec![1, 2, 3, 4, 0], vec![1, 0, 2, 3, 4]],
        vec![vec![1, 0, 2, 3, 4], vec![0, 1, 3, 4, 2]],
    ] {
        let elements = dr::native::perm::closure(5, &generators, 200).unwrap();
        let g = PermutationGroup::with_base(
            5,
            generators
                .into_iter()
                .map(|p| Permutation::new(p).unwrap())
                .collect(),
            &[4, 1],
        )
        .unwrap();
        let enumerated = g.elements(200).unwrap().unwrap();
        assert_eq!(enumerated.len(), elements.len());
        for p in &enumerated {
            assert!(elements.iter().any(|q| q == p.images()));
        }
        assert!(g.elements(elements.len() - 1).unwrap().is_none());
        for p in all_permutations(5) {
            let word = g.factorize(&p).unwrap();
            assert_eq!(word.is_some(), elements.iter().any(|q| q == p.images()));
            if let Some(word) = word {
                assert_eq!(g.evaluate_word(&word).unwrap(), p);
            }
        }
        for a in 0..5 {
            for b in 0..5 {
                for c in 0..5 {
                    let tuple = [a, b, c];
                    let expected = elements
                        .iter()
                        .map(|p| tuple.iter().map(|&v| p[v as usize]).collect::<Vec<_>>())
                        .min()
                        .unwrap();
                    let (image, witness) = g.canonical_tuple(&tuple).unwrap();
                    assert_eq!(image, expected);
                    assert!(g.contains(&witness).unwrap());
                    assert_eq!(
                        image,
                        tuple
                            .iter()
                            .map(|&v| witness.images()[v as usize])
                            .collect::<Vec<_>>()
                    );
                }
            }
        }
        assert!(g.evaluate_word(&[0]).is_err());
        assert!(g.evaluate_word(&[isize::MIN]).is_err());
    }
}

#[test]
fn graph6_core_supports_large_orders_and_rejects_noncanonical_headers() {
    for n in [0, 1, 62, 63, 64, 300] {
        let edges = if n < 2 {
            vec![]
        } else {
            vec![(0, n as u32 - 1)]
        };
        let graph = Graph::new(vec![0; n], &edges).unwrap();
        let text = graph.to_graph6().unwrap();
        assert_eq!(Graph::from_graph6(&text).unwrap(), graph);
        assert_eq!(
            Graph::from_graph6(&format!(">>graph6<<{text}")).unwrap(),
            graph
        );
    }
    for text in ["~???", "~~??????", "~~~~~~~~", "A~", "C!", ""] {
        assert!(Graph::from_graph6(text).is_err(), "{text:?}");
        assert!(
            dr::model::graph::FiniteGraph::from_graph6(text).is_err(),
            "{text:?}"
        );
        assert!(NativeGraph::from_graph6(text).is_err(), "{text:?}");
    }
    assert!(
        Graph::new(vec![0, 1], &[(0, 1)])
            .unwrap()
            .to_graph6()
            .is_err()
    );
}

#[test]
fn input_generator_slps_and_adjacent_base_swaps_preserve_lineage() {
    let n = 5;
    let id = Permutation::identity(n).unwrap();
    let g0 = Permutation::from_cycles(n, &[&[0, 1, 2, 3]]).unwrap();
    let g1 = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
    let mut g =
        PermutationGroup::with_base(n, vec![id.clone(), g0.clone(), g0.clone()], &[2, 0]).unwrap();
    let g2 = Permutation::from_cycles(n, &[&[3, 4]]).unwrap();
    assert!(g.adjoin_generator(g1.clone()).unwrap());
    assert!(g.adjoin_generator(g2.clone()).unwrap());
    assert_eq!(g.input_generators().len(), 5);
    g.verify().unwrap();

    let swapped = g.with_adjacent_base_swap(0).unwrap();
    assert_eq!(swapped.base()[..2], [0, 2]);
    assert_eq!(swapped.order(), g.order());
    assert!(swapped.stats().adjacent_base_swaps >= 1);
    swapped.verify().unwrap();
    for idx in 0..swapped.base().len().saturating_sub(1) {
        let s = swapped.with_adjacent_base_swap(idx).unwrap();
        assert_eq!(s.order(), g.order());
        assert_eq!(s.base()[idx], swapped.base()[idx + 1]);
        assert_eq!(s.base()[idx + 1], swapped.base()[idx]);
        s.verify().unwrap();
    }
    assert!(g.with_adjacent_base_swap(g.base().len()).is_err());

    let rebased = swapped.rebased(&[4, 2, 0]).unwrap();
    assert!(rebased.base().starts_with(&[4, 2, 0]));
    rebased.verify().unwrap();
    let stab = rebased.point_stabilizer(4).unwrap();
    stab.verify().unwrap();

    let inputs: Vec<_> = g.input_generators().cloned().collect();
    for p in all_permutations(n) {
        for group in [&g, &swapped, &rebased] {
            let slp = group.factorize_in_input_generators(&p).unwrap().unwrap();
            assert_eq!(slp.degree(), n);
            assert_eq!(slp.input_count(), inputs.len());
            assert!(!slp.instructions().is_empty());
            assert!(slp.output() < slp.instructions().len());
            assert_eq!(group.evaluate_input_slp(&slp).unwrap(), p);
            assert_eq!(slp.evaluate(&inputs).unwrap(), p);
        }
        let in_stab = p.images()[4] == 4;
        let stab_slp = stab.factorize_in_input_generators(&p).unwrap();
        assert_eq!(stab_slp.is_some(), in_stab);
        if let Some(slp) = stab_slp {
            assert_eq!(stab.evaluate_input_slp(&slp).unwrap(), p);
            assert!(slp.evaluate(&inputs[..1]).is_err());
            assert!(
                slp.evaluate(&vec![Permutation::identity(n + 1).unwrap(); inputs.len()])
                    .is_err()
            );
        }
    }
}

#[test]
fn jerrum_filter_bounds_generator_count_and_forms_acyclic_forest() {
    assert!(jerrum_filter(3, &[Permutation::identity(4).unwrap()]).is_err());
    for n in [0, 1, 2, 5, 8] {
        let mut redundant = Vec::new();
        if n >= 2 {
            for i in 0..n as u32 {
                for j in i + 1..n as u32 {
                    redundant.push(Permutation::from_cycles(n, &[&[i, j]]).unwrap());
                }
            }
        }
        let filtered = jerrum_filter(n, &redundant).unwrap();
        assert!(filtered.len() <= n.saturating_sub(1));
        let original = PermutationGroup::new(n, redundant).unwrap();
        let reduced_group = PermutationGroup::new(n, filtered.clone()).unwrap();
        assert_eq!(reduced_group.order(), original.order());
        for p in original.generators() {
            assert!(reduced_group.contains(p).unwrap());
        }
        let via_method = original.jerrum_reduced_generators().unwrap();
        assert!(via_method.len() <= n.saturating_sub(1));
        assert_eq!(
            PermutationGroup::new(n, via_method).unwrap().order(),
            original.order()
        );
        // Verify that the undirected edges (u, u^g) form an acyclic forest.
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], x: usize) -> usize {
            if p[x] != x {
                p[x] = find(p, p[x]);
            }
            p[x]
        }
        for g in &filtered {
            let u = g.first_moved_point().unwrap() as usize;
            let v = g.images()[u] as usize;
            assert!(u < v);
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            assert_ne!(ru, rv);
            parent[rv] = ru;
        }
    }
}

#[test]
fn right_cosets_and_relative_canonicalization_match_brute_force() {
    let n = 5;
    let all = all_permutations(n);
    let g = PermutationGroup::new(
        n,
        vec![
            Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4]]).unwrap(),
            Permutation::from_cycles(n, &[&[1, 4], &[2, 3]]).unwrap(),
        ],
    )
    .unwrap();
    assert!(
        g.right_coset(Permutation::identity(n + 1).unwrap())
            .is_err()
    );
    let g_elems = g.elements(200).unwrap().unwrap();
    for rep in [
        Permutation::identity(n).unwrap(),
        Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
        Permutation::from_cycles(n, &[&[0, 2, 4, 1]]).unwrap(),
    ] {
        let coset = g.right_coset(rep.clone()).unwrap();
        assert_eq!(coset.degree(), n);
        assert_eq!(coset.representative(), &rep);
        assert_eq!(coset.group().order(), g.order());
        let expected_set: Vec<Permutation> =
            g_elems.iter().map(|x| x.compose(&rep).unwrap()).collect();
        let expected_min = expected_set.iter().min().unwrap().clone();
        assert_eq!(coset.canonical_representative(), &expected_min);
        assert!(g.contains(coset.witness()).unwrap());
        assert_eq!(
            coset.witness().compose(&rep).unwrap(),
            *coset.canonical_representative()
        );
        assert_eq!(coset.order(), g.order());
        let listed = coset.elements(200).unwrap().unwrap();
        assert_eq!(listed.len(), expected_set.len());
        assert!(coset.elements(expected_set.len() - 1).unwrap().is_none());
        for p in &all {
            assert_eq!(coset.contains(p).unwrap(), expected_set.contains(p));
        }
        for other in &expected_set {
            assert_eq!(coset, g.right_coset(other.clone()).unwrap());
        }
    }

    let base_edges = [(0, 1), (1, 2), (0, 3)];
    let graph = Graph::new(vec![0; n], &base_edges).unwrap();
    let canon = canonical_in_group(&g, &graph, SearchConfig::default()).unwrap();
    let unpruned = canonical_in_group(
        &g,
        &graph,
        SearchConfig {
            orbit_pruning: false,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(canon.canonical_code, unpruned.canonical_code);
    assert_eq!(canon.stabilizer.order(), unpruned.stabilizer.order());
    assert!(g.contains(&canon.canonical_label).unwrap());

    for step in &g_elems {
        let moved_edges: Vec<_> = base_edges
            .iter()
            .map(|&(a, b)| (step.images()[a as usize], step.images()[b as usize]))
            .collect();
        let moved = Graph::new(vec![0; n], &moved_edges).unwrap();
        let moved_canon = canonical_in_group(&g, &moved, SearchConfig::default()).unwrap();
        assert_eq!(moved_canon.canonical_code, canon.canonical_code);
        let transporter = canon
            .canonical_label
            .compose(&moved_canon.canonical_label.inverse())
            .unwrap();
        assert!(g.contains(&transporter).unwrap());
        assert!(
            GraphTransporter::new(&graph, &moved)
                .unwrap()
                .is_satisfied(&transporter)
        );
    }
    // Invariant graph (stabilizer == whole group) takes the fast path.
    let cycle5 = Graph::new(vec![0; n], &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]).unwrap();
    let inv_canon = canonical_in_group(&g, &cycle5, SearchConfig::default()).unwrap();
    assert_eq!(inv_canon.stabilizer.order(), g.order());
    assert!(inv_canon.canonical_label.is_identity());
}

#[test]
fn resource_limits_enforce_time_and_memory_bounds() {
    let graph = Graph::new(vec![0; 8], &[]).unwrap();
    let ok = graph.analyze(SearchConfig::default()).unwrap();
    assert!(ok.stats.peak_memory_bytes > 0);
    assert!(matches!(
        graph.analyze(SearchConfig {
            time_limit_ms: Some(0),
            ..SearchConfig::default()
        }),
        Err(Error::TimeLimit { .. })
    ));
    assert!(matches!(
        graph.analyze(SearchConfig {
            memory_limit_bytes: Some(1),
            ..SearchConfig::default()
        }),
        Err(Error::MemoryLimit { .. })
    ));
    let g = PermutationGroup::new(
        5,
        vec![Permutation::from_cycles(5, &[&[0, 1, 2, 3, 4]]).unwrap()],
    )
    .unwrap();
    let path_graph = Graph::new(vec![0; 5], &[(0, 1), (1, 2)]).unwrap();
    assert!(matches!(
        canonical_in_group(
            &g,
            &path_graph,
            SearchConfig {
                time_limit_ms: Some(0),
                ..SearchConfig::default()
            }
        ),
        Err(Error::TimeLimit { .. })
    ));
    assert!(matches!(
        canonical_in_group(
            &g,
            &path_graph,
            SearchConfig {
                memory_limit_bytes: Some(1),
                ..SearchConfig::default()
            }
        ),
        Err(Error::MemoryLimit { .. })
    ));
}
