use caylex::*;

fn symmetric(n: usize) -> PermutationGroup {
    PermutationGroup::new(
        n,
        vec![
            Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
            Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
        ],
    )
    .unwrap()
}

#[test]
fn general_rebase_uses_local_swaps_and_keeps_slp_lineage() {
    let g = symmetric(6);
    let inputs: Vec<_> = g.input_generators().cloned().collect();
    for prefix in [&[5, 2, 4][..], &[0, 1, 4, 3][..], &[4, 5, 3, 2, 1, 0][..]] {
        let h = g.rebased(prefix).unwrap();
        assert!(h.base().starts_with(prefix));
        assert!(h.stats().adjacent_base_swaps > g.stats().adjacent_base_swaps);
        assert_eq!(h.stats().chain_rebuilds, g.stats().chain_rebuilds);
        assert_eq!(h.order(), g.order());
        h.verify().unwrap();
        for p in h.strong_generators() {
            let slp = h.factorize_in_input_generators(p).unwrap().unwrap();
            assert_eq!(slp.evaluate(&inputs).unwrap(), *p);
        }
        let stab = h.pointwise_stabilizer(prefix).unwrap();
        stab.verify().unwrap();
        for p in g.elements(1000).unwrap().unwrap() {
            assert_eq!(
                stab.contains(&p).unwrap(),
                prefix.iter().all(|&v| p.images()[v as usize] == v)
            );
        }
    }
    for bytes in [0, 128, 8 * 1024 * 1024] {
        let inputs: Vec<_> = g.generators().cloned().collect();
        let h = PermutationGroup::with_base_and_options(
            6,
            inputs,
            &[0, 1, 2, 3, 4, 5],
            BuildOptions {
                transversal_cache_bytes: bytes,
            },
        )
        .unwrap();
        let h = h.rebased(&[5, 3, 1]).unwrap();
        h.verify().unwrap();
        assert!(h.retained_transversal_bytes() <= bytes);
    }
    let trivial = PermutationGroup::new(6, vec![])
        .unwrap()
        .rebased(&[5, 2, 4])
        .unwrap();
    trivial.verify().unwrap();
    assert_eq!(trivial.order().to_u128(), Some(1));
    assert!(g.rebased(&[4, 4]).is_err());
    assert!(g.rebased(&[6]).is_err());
}

#[test]
fn relative_canonicalization_refines_asymmetric_graph_before_leaves() {
    let g = symmetric(10);
    let edges = [
        (0, 1),
        (0, 2),
        (2, 3),
        (3, 4),
        (0, 5),
        (5, 6),
        (6, 7),
        (7, 8),
        (8, 9),
    ];
    let graph = Graph::new(vec![0; 10], &edges).unwrap();
    let result = canonical_in_group(
        &g,
        &graph,
        SearchConfig {
            node_limit: 100,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(result.stabilizer.order().to_u128(), Some(1));
    assert!(result.stats.refinement_calls > 0);
    assert!(result.stats.nodes < 100);
    assert!(result.stats.leaves < 10);
    assert_eq!(result.stats.group_rebuilds, 1);
    assert!(g.contains(&result.canonical_label).unwrap());
    println!(
        "relative-asymmetric-10: nodes={}, leaves={}, refinements={}",
        result.stats.nodes, result.stats.leaves, result.stats.refinement_calls
    );
}

#[test]
fn relative_trace_prunes_regular_graph_in_the_same_search() {
    let g = symmetric(12);
    let mut edges: Vec<_> = (0..12).map(|v| (v, (v + 1) % 12)).collect();
    edges.extend([(0, 6), (1, 3), (2, 8), (4, 9), (5, 11), (7, 10)]);
    let graph = Graph::new(vec![0; 12], &edges).unwrap();
    let config = SearchConfig {
        node_limit: 100,
        ..SearchConfig::default()
    };
    let fast = canonical_in_group(&g, &graph, config).unwrap();
    let plain = canonical_in_group(
        &g,
        &graph,
        SearchConfig {
            trace_pruning: false,
            orbit_pruning: false,
            coset_pruning: false,
            ..config
        },
    )
    .unwrap();
    assert_eq!(fast.canonical_code, plain.canonical_code);
    assert_eq!(fast.stabilizer.order(), plain.stabilizer.order());
    assert!(fast.stats.trace_pruned > 0);
    assert!(fast.stats.leaves < plain.stats.leaves);
    assert_eq!(fast.stats.group_rebuilds, 1);
    println!(
        "relative-regular-12: nodes={}, leaves={}, trace_pruned={}, unpruned_leaves={}",
        fast.stats.nodes, fast.stats.leaves, fast.stats.trace_pruned, plain.stats.leaves
    );
}

#[test]
fn relative_graph_codes_and_stabilizers_match_all_small_group_orbits() {
    let n = 4;
    let cycle = Permutation::from_cycles(n, &[&[0, 1, 2, 3]]).unwrap();
    let groups = [
        PermutationGroup::new(n, vec![]).unwrap(),
        PermutationGroup::new(n, vec![cycle.clone()]).unwrap(),
        PermutationGroup::new(
            n,
            vec![cycle, Permutation::from_cycles(n, &[&[1, 3]]).unwrap()],
        )
        .unwrap(),
        symmetric(n),
    ];
    let pairs: Vec<_> = (0..n as u32)
        .flat_map(|v| (v + 1..n as u32).map(move |w| (v, w)))
        .collect();
    for g in &groups {
        let elements = g.elements(24).unwrap().unwrap();
        let mut codes = Vec::new();
        for mask in 0..64 {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, &edge)| edge)
                .collect();
            let graph = Graph::new(vec![0; n], &edges).unwrap();
            let result = canonical_in_group(g, &graph, SearchConfig::default()).unwrap();
            let expected: Vec<_> = elements
                .iter()
                .filter(|p| graph.is_automorphism(p).unwrap())
                .collect();
            assert_eq!(
                result.stabilizer.order().to_u128(),
                Some(expected.len() as u128)
            );
            assert!(g.contains(&result.canonical_label).unwrap());
            let mut actual = Vec::new();
            graph.append_code(
                result.canonical_label.inverse().images(),
                Side::Left,
                &mut actual,
            );
            assert_eq!(actual, result.canonical_code);
            result.stabilizer.verify().unwrap();
            for p in &elements {
                assert_eq!(
                    result.stabilizer.contains(p).unwrap(),
                    graph.is_automorphism(p).unwrap()
                );
            }
            if mask % 7 == 0 {
                let exhaustive = canonical_in_group(
                    g,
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
                assert_eq!(result.canonical_code, exhaustive.canonical_code);
            }
            codes.push((result.canonical_code, result.canonical_label));
        }
        for mask in 0..64 {
            for p in &elements {
                let mut moved = 0;
                for (i, &(a, b)) in pairs.iter().enumerate() {
                    if mask & (1 << i) == 0 {
                        continue;
                    }
                    let (a, b) = (p.images()[a as usize], p.images()[b as usize]);
                    let j = pairs
                        .iter()
                        .position(|&edge| edge == (a.min(b), a.max(b)))
                        .unwrap();
                    moved |= 1 << j;
                }
                assert_eq!(
                    codes[mask].0,
                    codes[moved].0,
                    "mask={mask}, moved={moved}, order={}",
                    g.order()
                );
                assert!(
                    g.contains(&codes[mask].1.compose(&codes[moved].1.inverse()).unwrap())
                        .unwrap()
                );
            }
        }
    }
}

#[test]
fn tuple_repetition_patterns_have_exact_transports_and_distinct_codes() {
    let g = symmetric(4);
    let elements = g.elements(24).unwrap().unwrap();
    let tuples = [
        vec![],
        vec![0],
        vec![0, 0, 1],
        vec![0, 1, 0],
        vec![0, 1, 1],
        vec![0, 0, 0],
    ];
    let mut codes = Vec::new();
    for tuple in &tuples {
        let structure = TupleRefiner::stabilizer(4, tuple).unwrap();
        let result = canonical_in_group(&g, &structure, SearchConfig::default()).unwrap();
        codes.push(result.canonical_code.clone());
        for p in &elements {
            let right: Vec<_> = tuple.iter().map(|&v| p.images()[v as usize]).collect();
            let transporter = TupleRefiner::new(4, tuple, &right).unwrap();
            assert!(transporter.is_satisfied(p));
            let other = TupleRefiner::stabilizer(4, &right).unwrap();
            assert_eq!(
                result.canonical_code,
                canonical_in_group(&g, &other, SearchConfig::default())
                    .unwrap()
                    .canonical_code
            );
        }
    }
    for i in 0..codes.len() {
        for j in 0..i {
            assert_ne!(codes[i], codes[j]);
        }
    }
    assert!(
        tuple_transporter(&g, &[0, 1, 0], &[2, 3, 3], SearchConfig::default())
            .unwrap()
            .permutation
            .is_none()
    );
}
