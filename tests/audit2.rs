use caylex::*;
use std::collections::{HashSet, VecDeque};
fn permutation_list(n: usize) -> Vec<Permutation> {
    fn rec(v: &mut [u32], i: usize, out: &mut Vec<Permutation>) {
        if i == v.len() {
            out.push(Permutation::new(v.to_vec()).unwrap());
            return;
        }
        for j in i..v.len() {
            v.swap(i, j);
            rec(v, i + 1, out);
            v.swap(i, j);
        }
    }
    let mut v: Vec<_> = (0..n as u32).collect();
    let mut out = vec![];
    rec(&mut v, 0, &mut out);
    out
}
fn closure(n: usize, gens: &[Permutation]) -> HashSet<Permutation> {
    let id = Permutation::identity(n).unwrap();
    let mut set = HashSet::from([id.clone()]);
    let mut queue = VecDeque::from([id]);
    while let Some(p) = queue.pop_front() {
        for g in gens {
            let q = p.compose(g).unwrap();
            if set.insert(q.clone()) {
                queue.push_back(q);
            }
        }
    }
    set
}
fn cycle(n: usize) -> Permutation {
    Permutation::new((0..n).map(|v| ((v + 1) % n) as u32).collect()).unwrap()
}
#[test]
fn partial_images_match_brute_force_extensions_and_backtracking() {
    for n in 2..=6 {
        for generators in [
            vec![cycle(n)],
            vec![cycle(n), Permutation::from_cycles(n, &[&[0, 1]]).unwrap()],
        ] {
            let elements = closure(n, &generators);
            let prefix: Vec<_> = (0..n as u32).collect();
            let g = PermutationGroup::with_base(n, generators, &prefix).unwrap();
            let mut sifter = PrefixSifter::new(g);
            for p in permutation_list(n) {
                for depth in (0..=n).rev() {
                    let targets = &p.images()[..depth];
                    let matching: Vec<_> = elements
                        .iter()
                        .filter(|q| q.images()[..depth] == *targets)
                        .collect();
                    assert_eq!(sifter.set_images(targets).unwrap(), !matching.is_empty());
                    if !matching.is_empty() && depth < n {
                        for target in 0..n as u32 {
                            assert_eq!(
                                sifter.allows_next(target),
                                matching.iter().any(|q| q.images()[depth] == target)
                            );
                        }
                    }
                }
            }
            assert!(!sifter.set_images(&[0, 0]).unwrap());
            assert!(sifter.set_images(&[n as u32]).is_err());
        }
    }
}
#[test]
fn transitive_intersection_avoids_factorial_search() {
    let n = 14;
    let a = cycle(n);
    let q = Permutation::new(vec![9, 2, 12, 5, 0, 11, 7, 13, 3, 8, 1, 6, 10, 4]).unwrap();
    let b = q.inverse().compose(&a).unwrap().compose(&q).unwrap();
    let ga = PermutationGroup::new(n, vec![a.clone()]).unwrap();
    let gb = PermutationGroup::new(n, vec![b.clone()]).unwrap();
    let first = closure(n, &[a]);
    let second = closure(n, &[b]);
    let expected = first.intersection(&second).count();
    let result = intersection(
        &ga,
        &gb,
        SearchConfig {
            node_limit: 1000,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(result.group.order().to_u128(), Some(expected as u128));
    assert!(result.stats.nodes < 200);
    assert_eq!(result.stats.group_preparations, 2);
    assert!(result.stats.refinement_splits > 0);
    assert_eq!(result.rbase.points.len(), 1);
    result.group.verify().unwrap();
    assert!(matches!(
        intersection(
            &ga,
            &gb,
            SearchConfig {
                node_limit: 1000,
                dynamic_constraints: false,
                ..SearchConfig::default()
            }
        ),
        Err(Error::SearchLimit { .. })
    ));
}
#[test]
fn regular_cyclic_normalizer_uses_partial_orbital_constraints() {
    let n = 14;
    let g = PermutationGroup::new(
        n,
        vec![cycle(n), Permutation::from_cycles(n, &[&[0, 1]]).unwrap()],
    )
    .unwrap();
    let h = PermutationGroup::new(n, vec![cycle(n)]).unwrap();
    let result = normalizer(
        &g,
        &h,
        SearchConfig {
            node_limit: 3000,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(result.group.order().to_u128(), Some(84));
    // Sym(14) contains the whole holomorph, which is now returned directly.
    assert_eq!(result.stats.early_exits, 1);
    result.group.verify().unwrap();
    // Alt(14) does not (the 14-cycle is odd), so the search with the partial
    // orbital constraints still runs and finds the index-2 subgroup.
    let alternating = PermutationGroup::new(
        n,
        (2..n as u32)
            .map(|k| Permutation::from_cycles(n, &[&[0, 1, k]]).unwrap())
            .collect(),
    )
    .unwrap();
    let result = normalizer(
        &alternating,
        &h,
        SearchConfig {
            node_limit: 3000,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(result.group.order().to_u128(), Some(42));
    assert_eq!(result.stats.early_exits, 0);
    assert!(result.stats.refinement_splits > 0);
    assert!(result.rbase.points.len() <= 3);
    result.group.verify().unwrap();
}
#[test]
fn coset_shortcut_keeps_canonical_result_and_needs_only_ten_leaves() {
    let graph = Graph::new(vec![0; 10], &[]).unwrap();
    let trivial = PermutationGroup::new(10, vec![]).unwrap();
    let fast = graph
        .analyze_with_automorphisms(&trivial, SearchConfig::default())
        .unwrap();
    let old = graph
        .analyze_with_automorphisms(
            &trivial,
            SearchConfig {
                coset_pruning: false,
                ..SearchConfig::default()
            },
        )
        .unwrap();
    assert_eq!(fast.stats.leaves, 10);
    // Multi-level prefix closure now also prunes the old 38-leaf path.
    assert!(old.stats.leaves <= 38);
    assert!(fast.stats.leaves <= old.stats.leaves);
    assert!(old.stats.prefix_closure_products > 0);
    assert!(fast.stats.coset_returns > 0);
    assert_eq!(fast.canonical_code, old.canonical_code);
    assert_eq!(fast.automorphisms.order(), old.automorphisms.order());
    assert_eq!(fast.automorphisms.order().to_u128(), Some(3_628_800));
}
#[test]
fn cyclic_coordinates_survive_conjugation_and_cache_compaction_survives_growth() {
    let n = 17;
    let q = Permutation::new((0..n).map(|v| ((v * 7 + 3) % n) as u32).collect()).unwrap();
    let generator = q.inverse().compose(&cycle(n)).unwrap().compose(&q).unwrap();
    let g = PermutationGroup::new(n, vec![generator.clone()]).unwrap();
    assert_eq!(g.retained_transversal_bytes(), 0);
    assert!(g.storage_bytes_lower_bound() < 64 * n);
    for power in -17..34 {
        assert!(g.contains(&generator.pow(power)).unwrap());
    }
    assert_eq!(g.point_stabilizer(8).unwrap().order().to_u128(), Some(1));
    g.verify().unwrap();
    let mut growing = PermutationGroup::new(
        8,
        vec![
            Permutation::from_cycles(8, &[&[0, 1, 2, 3]]).unwrap(),
            Permutation::from_cycles(8, &[&[0, 1]]).unwrap(),
        ],
    )
    .unwrap();
    assert!(growing.retained_transversal_bytes() > 0);
    growing
        .adjoin_generator(Permutation::from_cycles(8, &[&[3, 4, 5, 6, 7]]).unwrap())
        .unwrap();
    assert_eq!(growing.order().to_u128(), Some(40320));
    growing.verify().unwrap();
}
#[test]
fn refiners_and_shared_search_problem_are_send_sync() {
    fn shared<T: Send + Sync>() {}
    shared::<PermutationGroup>();
    shared::<GroupRefiner<'static>>();
    shared::<NormalizerRefiner<'static>>();
    shared::<SearchProblem<'static>>();
    let g = PermutationGroup::new(
        8,
        vec![cycle(8), Permutation::from_cycles(8, &[&[0, 1]]).unwrap()],
    )
    .unwrap();
    let member = GroupRefiner::new(&g);
    let set = SetRefiner::stabilizer(8, &[0, 2, 4, 6]).unwrap();
    let problem = SearchProblem::new(8)
        .with_refiner(&member)
        .unwrap()
        .with_refiner(&set)
        .unwrap();
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    problem
                        .subgroup(SearchConfig::default())
                        .unwrap()
                        .group
                        .order()
                })
            })
            .collect();
        for h in handles {
            assert_eq!(h.join().unwrap().to_u128(), Some(576));
        }
    });
}

#[test]
fn combined_colored_csr_is_linear_in_edges_and_colors_are_exact() {
    let n = 64;
    let edges: Vec<_> = (0..1024u32)
        .map(|c| (c % 64, (13 * c + 7) % 64, c))
        .collect();
    let graph = ColoredDigraph::new(vec![0; n], &edges).unwrap();
    assert!(graph.storage_bytes_lower_bound() < 32 * (n + edges.len()) + 2000);
    assert_eq!(
        graph
            .analyze(SearchConfig::default())
            .unwrap()
            .automorphisms
            .order()
            .to_u128(),
        Some(1)
    );
    let max =
        ColoredDigraph::new(vec![0; 3], &[(0, 1, u32::MAX), (1, 0, 0), (2, 2, u32::MAX)]).unwrap();
    for p in permutation_list(3) {
        assert_eq!(
            max.analyze(SearchConfig::default())
                .unwrap()
                .automorphisms
                .contains(&p)
                .unwrap(),
            max.is_automorphism(&p).unwrap()
        );
    }
}

#[test]
fn parallel_structural_batch_matches_serial_order_and_limits() {
    let empty = Graph::new(vec![0; 8], &[]).unwrap();
    let cycle = Graph::new(
        vec![0; 6],
        &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
    )
    .unwrap();
    let directed =
        ColoredDigraph::new(vec![0; 4], &[(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 0, 0)]).unwrap();
    let refiners: Vec<&dyn Refiner> = vec![&empty, &cycle, &directed, &cycle];
    let serial = [
        empty.analyze(SearchConfig::default()).unwrap(),
        cycle.analyze(SearchConfig::default()).unwrap(),
        directed.analyze(SearchConfig::default()).unwrap(),
        cycle.analyze(SearchConfig::default()).unwrap(),
    ];
    for workers in [1, 2, 8] {
        let results = analyze_parallel(&refiners, workers, SearchConfig::default()).unwrap();
        for (a, b) in results.iter().zip(&serial) {
            assert_eq!(a.canonical_code, b.canonical_code);
            assert_eq!(a.automorphisms.order(), b.automorphisms.order());
        }
    }
    assert!(analyze_parallel(&refiners, 0, SearchConfig::default()).is_err());
    assert!(matches!(
        analyze_parallel(
            &refiners,
            2,
            SearchConfig {
                node_limit: 1,
                ..SearchConfig::default()
            }
        ),
        Err(Error::SearchLimit { .. })
    ));
}
