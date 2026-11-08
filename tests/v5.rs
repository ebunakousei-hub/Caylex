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
