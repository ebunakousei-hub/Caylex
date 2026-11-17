use caylex::{
    BuildOptions, Error, Graph, MembershipWorkspace, Permutation, PermutationGroup, SearchConfig,
};
use std::collections::{HashSet, VecDeque};

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn permutation(&mut self, n: usize) -> Permutation {
        let mut v: Vec<_> = (0..n as u32).collect();
        for i in (1..n).rev() {
            v.swap(i, self.next() as usize % (i + 1));
        }
        Permutation::new(v).unwrap()
    }
}
fn cycle(n: usize) -> Permutation {
    Permutation::new((0..n).map(|i| ((i + 1) % n) as u32).collect()).unwrap()
}
fn symmetric(n: usize) -> PermutationGroup {
    PermutationGroup::new(
        n,
        vec![cycle(n), Permutation::from_cycles(n, &[&[0, 1]]).unwrap()],
    )
    .unwrap()
}
fn enumerate(n: usize, generators: &[Permutation]) -> HashSet<Permutation> {
    let identity = Permutation::identity(n).unwrap();
    let mut found = HashSet::from([identity.clone()]);
    let mut queue = VecDeque::from([identity]);
    while let Some(p) = queue.pop_front() {
        for g in generators {
            let q = p.compose(g).unwrap();
            if found.insert(q.clone()) {
                queue.push_back(q);
            }
        }
    }
    found
}
fn permutations(n: usize) -> Vec<Permutation> {
    fn visit(v: &mut Vec<u32>, i: usize, out: &mut Vec<Permutation>) {
        if i == v.len() {
            out.push(Permutation::new(v.clone()).unwrap());
            return;
        }
        for j in i..v.len() {
            v.swap(i, j);
            visit(v, i + 1, out);
            v.swap(i, j);
        }
    }
    let mut output = vec![];
    visit(&mut (0..n as u32).collect(), 0, &mut output);
    output
}

#[test]
fn proposal_s4_example() {
    let g = symmetric(4);
    assert_eq!(g.order().to_u128(), Some(24));
    assert!(
        g.contains(&Permutation::from_cycles(4, &[&[0, 2]]).unwrap())
            .unwrap()
    );
    assert_eq!(g.point_stabilizer(0).unwrap().order().to_u128(), Some(6));
    g.verify().unwrap();
}

#[test]
fn validated_boundaries_work_in_release_too() {
    assert!(matches!(
        Permutation::new(vec![0, 0]),
        Err(Error::DuplicateImage(0))
    ));
    assert!(matches!(
        Permutation::new(vec![2, 0]),
        Err(Error::InvalidImage { .. })
    ));
    assert!(Permutation::from_cycles(4, &[&[0, 1], &[1, 2]]).is_err());
    assert!(Permutation::from_cycles(4, &[&[4]]).is_err());
    let p = Permutation::identity(4).unwrap();
    let q = Permutation::identity(3).unwrap();
    let mut output = vec![99];
    assert!(p.compose_into(&q, &mut output).is_err());
    assert_eq!(output, vec![99]);
    assert!(p.apply(4).is_err());
    assert!(PermutationGroup::new(4, vec![q.clone()]).is_err());
    let g = symmetric(4);
    assert!(g.contains(&q).is_err());
    assert!(g.point_stabilizer(4).is_err());
    assert!(g.pointwise_stabilizer(&[0, 0]).is_err());
}

#[test]
fn right_action_is_explicit() {
    let p = Permutation::from_cycles(3, &[&[0, 1]]).unwrap();
    let q = Permutation::from_cycles(3, &[&[1, 2]]).unwrap();
    assert_eq!(p.compose(&q).unwrap().images(), &[2, 0, 1]);
}

#[test]
fn seeded_permutation_group_axioms_and_signed_powers() {
    let mut rng = Random(0x42c0_ffee);
    for n in 0..=40 {
        for _ in 0..10 {
            let p = rng.permutation(n);
            let q = rng.permutation(n);
            let r = rng.permutation(n);
            let id = Permutation::identity(n).unwrap();
            assert_eq!(
                p.compose(&q).unwrap().compose(&r).unwrap(),
                p.compose(&q.compose(&r).unwrap()).unwrap()
            );
            assert_eq!(p.compose(&p.inverse()).unwrap(), id);
            assert_eq!(p.inverse().inverse(), p);
            assert_eq!(p.pow(-5), p.inverse().pow(5));
            assert_eq!(p.pow(3).compose(&p.pow(-3)).unwrap(), id);
            assert_eq!(
                p.pow(i64::MIN).compose(&p.pow(i64::MAX)).unwrap(),
                p.inverse()
            );
        }
    }
}

#[test]
fn exact_bsgs_matches_independent_breadth_first_enumeration() {
    let mut rng = Random(0x91ab_1234);
    for n in 0..=7 {
        let all = (n <= 6).then(|| permutations(n));
        for trial in 0..12 {
            let generators: Vec<_> = (0..trial % 4).map(|_| rng.permutation(n)).collect();
            let elements = enumerate(n, &generators);
            let g = PermutationGroup::new(n, generators.clone()).unwrap();
            assert_eq!(
                g.order().to_u128(),
                Some(elements.len() as u128),
                "n={n}, trial={trial}"
            );
            g.verify().unwrap();
            let mut workspace = MembershipWorkspace::default();
            if let Some(all) = &all {
                for p in all {
                    assert_eq!(
                        g.contains_with_workspace(p, &mut workspace).unwrap(),
                        elements.contains(p)
                    );
                }
            }
            for point in 0..n as u32 {
                let stab = g.point_stabilizer(point).unwrap();
                let fixed: HashSet<_> = elements
                    .iter()
                    .filter(|p| p.images()[point as usize] == point)
                    .cloned()
                    .collect();
                assert_eq!(stab.order().to_u128(), Some(fixed.len() as u128));
                for p in &elements {
                    assert_eq!(stab.contains(p).unwrap(), fixed.contains(p));
                }
                assert_eq!(g.orbit(point).unwrap().len() * fixed.len(), elements.len());
                stab.verify().unwrap();
            }
        }
    }
}

#[test]
fn alternating_cyclic_dihedral_and_disjoint_product() {
    for n in [4, 5, 8, 12] {
        let cycle_len = if n % 2 == 0 { n - 1 } else { n };
        let a = Permutation::from_cycles(n, &[&[0, 1, 2]]).unwrap();
        let b = Permutation::from_cycles(
            n,
            &[&(n - cycle_len..n).map(|x| x as u32).collect::<Vec<_>>()],
        )
        .unwrap();
        let g = PermutationGroup::new(n, vec![a, b]).unwrap();
        let factorial: u128 = (1..=n as u128).product();
        assert_eq!(g.order().to_u128(), Some(factorial / 2));
        assert!(
            !g.contains(&Permutation::from_cycles(n, &[&[0, 1]]).unwrap())
                .unwrap()
        );
        g.verify().unwrap();
    }
    let c = PermutationGroup::new(101, vec![cycle(101)]).unwrap();
    assert_eq!(c.order().to_u128(), Some(101));
    assert_eq!(c.point_stabilizer(77).unwrap().order().to_u128(), Some(1));
    let reflection = Permutation::new((0..32).map(|i| (32 - i) % 32).collect()).unwrap();
    assert_eq!(
        PermutationGroup::new(32, vec![cycle(32), reflection])
            .unwrap()
            .order()
            .to_u128(),
        Some(64)
    );
    let product = PermutationGroup::new(
        7,
        vec![
            Permutation::from_cycles(7, &[&[0, 1, 2]]).unwrap(),
            Permutation::from_cycles(7, &[&[0, 1]]).unwrap(),
            Permutation::from_cycles(7, &[&[3, 4, 5, 6]]).unwrap(),
            Permutation::from_cycles(7, &[&[3, 4]]).unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(product.order().to_u128(), Some(144));
    assert_eq!(
        product
            .pointwise_stabilizer(&[5, 0])
            .unwrap()
            .order()
            .to_u128(),
        Some(12)
    );
}

#[test]
fn symmetric_order_exceeds_u128_without_overflow() {
    let group = symmetric(40);
    assert_eq!(
        group.order().to_string(),
        "815915283247897734345611269596115894272000000000"
    );
    group.verify().unwrap();
}

#[test]
fn bounded_cache_and_tree_words_build_the_same_exact_chain() {
    let mut rng = Random(0x932a);
    for n in [2, 7, 16, 31, 101] {
        let generators = if n == 101 {
            vec![cycle(n)]
        } else {
            vec![rng.permutation(n), rng.permutation(n)]
        };
        let cached = PermutationGroup::with_base_and_options(
            n,
            generators.clone(),
            &[],
            BuildOptions {
                transversal_cache_bytes: 8192,
            },
        )
        .unwrap();
        let tree = PermutationGroup::with_base_and_options(
            n,
            generators,
            &[],
            BuildOptions {
                transversal_cache_bytes: 0,
            },
        )
        .unwrap();
        assert_eq!(cached.order(), tree.order());
        assert_eq!(cached.base(), tree.base());
        assert_eq!(
            cached.strong_generators().collect::<Vec<_>>(),
            tree.strong_generators().collect::<Vec<_>>()
        );
        assert!(cached.stats().peak_transversal_cache_bytes <= 8192);
        assert_eq!(tree.stats().peak_transversal_cache_bytes, 0);
        cached.verify().unwrap();
        tree.verify().unwrap();
    }
}

#[test]
fn preferred_base_and_redundant_generators_preserve_group() {
    let g = symmetric(8);
    let mut input: Vec<_> = g.generators().cloned().collect();
    input.extend(g.generators().cloned());
    input.push(Permutation::identity(8).unwrap());
    let h = PermutationGroup::with_base(8, input, &[7, 5, 2]).unwrap();
    assert_eq!(g.order(), h.order());
    assert!(h.base().starts_with(&[7, 5, 2]));
    assert_eq!(
        h.pointwise_stabilizer(&[7, 5, 2])
            .unwrap()
            .order()
            .to_u128(),
        Some(120)
    );
}

#[test]
fn trivial_and_empty_domains() {
    for n in [0, 1, 10] {
        let g = PermutationGroup::new(n, vec![]).unwrap();
        assert_eq!(g.order().to_u128(), Some(1));
        assert!(g.contains(&Permutation::identity(n).unwrap()).unwrap());
        g.verify().unwrap();
        if n > 0 {
            assert_eq!(g.point_stabilizer(0).unwrap().order().to_u128(), Some(1));
        }
    }
}

fn relabel(graph: &Graph, p: &Permutation) -> Graph {
    let n = graph.degree();
    let mut colors = vec![0; n];
    let mut edges = vec![];
    for v in 0..n as u32 {
        let pv = p.images()[v as usize];
        colors[pv as usize] = graph.colors()[v as usize];
        for &w in graph.neighbors(v).unwrap() {
            if v < w {
                edges.push((pv, p.images()[w as usize]));
            }
        }
    }
    Graph::new(colors, &edges).unwrap()
}

#[test]
fn all_graphs_through_five_vertices_match_exhaustive_automorphisms() {
    let mut rng = Random(0xabc0_1234);
    for n in 0..=5 {
        let all = permutations(n);
        let possible: Vec<_> = (0..n as u32)
            .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
            .collect();
        for mask in 0..1u64 << possible.len() {
            let edges: Vec<_> = possible
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, &e)| e)
                .collect();
            let graph = Graph::new(vec![0; n], &edges).unwrap();
            let expected = all
                .iter()
                .filter(|p| graph.is_automorphism(p).unwrap())
                .count();
            let result = graph.analyze(SearchConfig::default()).unwrap();
            assert_eq!(
                result.automorphisms.order().to_u128(),
                Some(expected as u128),
                "n={n},mask={mask}"
            );
            for p in &all {
                assert_eq!(
                    result.automorphisms.contains(p).unwrap(),
                    graph.is_automorphism(p).unwrap(),
                    "n={n},mask={mask}"
                );
            }
            let permuted = relabel(&graph, &rng.permutation(n));
            assert_eq!(
                result.canonical_code,
                permuted
                    .analyze(SearchConfig::default())
                    .unwrap()
                    .canonical_code,
                "canonical n={n},mask={mask}"
            );
            {
                let unpruned = graph
                    .analyze(SearchConfig {
                        orbit_pruning: false,
                        trace_pruning: false,
                        coset_pruning: false,
                        ..SearchConfig::default()
                    })
                    .unwrap();
                assert_eq!(result.canonical_code, unpruned.canonical_code);
                assert_eq!(result.automorphisms.order(), unpruned.automorphisms.order());
            }
        }
    }
}

#[test]
fn colored_graphs_and_explicit_isomorphisms() {
    let mut rng = Random(0x77abc);
    for _ in 0..50 {
        let n = 7;
        let edges: Vec<_> = (0..n as u32)
            .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
            .filter(|_| rng.next() % 3 == 0)
            .collect();
        let colors = (0..n).map(|_| (rng.next() % 3) as u32).collect();
        let graph = Graph::new(colors, &edges).unwrap();
        let result = graph.analyze(SearchConfig::default()).unwrap();
        let brute = permutations(n)
            .iter()
            .filter(|p| graph.is_automorphism(p).unwrap())
            .count();
        assert_eq!(result.automorphisms.order().to_u128(), Some(brute as u128));
        let q = rng.permutation(n);
        let permuted = relabel(&graph, &q);
        let found = graph
            .isomorphism_to(&permuted, SearchConfig::default())
            .unwrap()
            .unwrap();
        let transformed = relabel(&graph, &found);
        assert_eq!(transformed.colors(), permuted.colors());
        for v in 0..n as u32 {
            assert_eq!(
                transformed.neighbors(v).unwrap(),
                permuted.neighbors(v).unwrap()
            );
        }
    }
}

#[test]
fn nonisomorphic_regular_graphs_are_distinguished() {
    let cycle = Graph::new(
        vec![0; 6],
        &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
    )
    .unwrap();
    let triangles = Graph::new(
        vec![0; 6],
        &[(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)],
    )
    .unwrap();
    assert!(
        cycle
            .isomorphism_to(&triangles, SearchConfig::default())
            .unwrap()
            .is_none()
    );
}

#[test]
fn search_limits_never_return_partial_exact_answers() {
    let graph = Graph::new(vec![0; 8], &[]).unwrap();
    assert!(matches!(
        graph.analyze(SearchConfig {
            node_limit: 2,
            ..SearchConfig::default()
        }),
        Err(Error::SearchLimit { .. })
    ));
    assert!(matches!(
        graph.analyze(SearchConfig {
            depth_limit: 1,
            ..SearchConfig::default()
        }),
        Err(Error::DepthLimit { .. })
    ));
    assert!(Graph::new(vec![0; 2], &[(0, 0)]).is_err());
    assert!(Graph::new(vec![0; 2], &[(0, 2)]).is_err());
    assert!(Graph::new(vec![0; 2], &[(0, 1), (1, 0)]).is_err());
}

#[test]
fn deep_searches_complete_under_the_default_limits() {
    // Depth 260: the former default depth limit of 256 rejected it. Each of
    // the 260 edges has its own colour, so the group is C2^260 (cheap to
    // audit in debug builds, which verify every certified chain).
    let n = 520;
    let colors: Vec<u32> = (0..n as u32).map(|v| v / 2).collect();
    let edges: Vec<(u32, u32)> = (0..260).map(|i| (2 * i, 2 * i + 1)).collect();
    let graph = Graph::new(colors, &edges).unwrap();
    let result = graph.analyze(SearchConfig::default()).unwrap();
    let mut expected = caylex::GroupOrder::one();
    for _ in 0..260 {
        expected.multiply(2);
    }
    assert_eq!(result.automorphisms.order(), expected);
    assert!(result.rbase.points.len() > 256);
    // An explicit limit is still honoured.
    assert!(matches!(
        graph.analyze(SearchConfig {
            depth_limit: 256,
            ..SearchConfig::default()
        }),
        Err(Error::DepthLimit { .. })
    ));
    // A set stabilizer in Sym(260) of half the points (depth 257); too slow
    // for the audited debug build, which verifies the 260-point chains.
    if !cfg!(debug_assertions) {
        let factorial = |k: u32| {
            let mut order = caylex::GroupOrder::one();
            for i in 2..=k {
                order.multiply(i);
            }
            order
        };
        let all: Vec<u32> = (0..260).collect();
        let symmetric = PermutationGroup::new(
            260,
            vec![
                Permutation::from_cycles(260, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(260, &[&all]).unwrap(),
            ],
        )
        .unwrap();
        let half: Vec<u32> = (0..130).collect();
        let stabilizer =
            caylex::set_stabilizer(&symmetric, &half, SearchConfig::default()).unwrap();
        let mut expected = factorial(130);
        expected.multiply_order(&factorial(130));
        assert_eq!(stabilizer.group.order(), expected);
    }
}

#[test]
fn discovered_group_orbits_prune_symmetric_graph_search() {
    let graph = Graph::new(vec![0; 8], &[]).unwrap();
    let result = graph.analyze(SearchConfig::default()).unwrap();
    assert_eq!(result.automorphisms.order().to_u128(), Some(40320));
    assert!(result.stats.orbit_pruned > 0);
    assert!(result.stats.nodes < 1000, "{}", result.stats.nodes);
    assert_eq!(result.stats.group_rebuilds, 1);
    assert!(
        result
            .automorphisms
            .base()
            .starts_with(&result.rbase.points)
    );
}

#[test]
fn incremental_insertions_reuse_trees_and_never_repeat_a_relation_pair() {
    let mut rng = Random(0x1ac0);
    for n in 2..=8 {
        let mut group = PermutationGroup::new(n, vec![cycle(n)]).unwrap();
        let original = group.clone();
        // The initial regular cycle is now closed by its exact order n.
        // Those certified pairs must never be re-examined after insertion.
        let certified_pairs: usize = original
            .orbit_sizes()
            .zip(original.level_generator_counts())
            .map(|(o, g)| o * g)
            .sum();
        assert_eq!(original.stats().schreier_candidates, 0);
        assert_eq!(original.stats().known_order_early_exits, 1);
        let mut generators = vec![cycle(n)];
        for _ in 0..4 {
            let p = rng.permutation(n);
            generators.push(p.clone());
            group.adjoin_generator(p).unwrap();
            assert_eq!(
                group.order().to_u128(),
                Some(enumerate(n, &generators).len() as u128)
            );
            assert_eq!(group.stats().chain_rebuilds, 1);
            assert_eq!(group.stats().level_allocations, group.base().len() as u64);
            let pairs: usize = group
                .orbit_sizes()
                .zip(group.level_generator_counts())
                .map(|(o, g)| o * g)
                .sum();
            assert_eq!(
                group.stats().schreier_candidates
                    + group.stats().tree_edges_skipped
                    + certified_pairs as u64,
                pairs as u64
            );
            group.verify().unwrap();
        }
        assert_eq!(original.order().to_u128(), Some(n as u128));
        original.verify().unwrap();
    }
}

#[test]
fn rebase_sifts_existing_sgs_and_uses_known_exact_order() {
    let g = symmetric(12);
    let h = g.rebased(&[11, 7, 3]).unwrap();
    assert_eq!(g.order(), h.order());
    assert_eq!(h.stats().chain_rebuilds, 1);
    assert!(h.stats().known_order_early_exits > 0);
    h.verify().unwrap();
    assert!(h.base().starts_with(&[11, 7, 3]));
    assert_eq!(
        h.pointwise_stabilizer(&[11, 7, 3])
            .unwrap()
            .order()
            .to_u128(),
        Some(362880)
    );
}

#[test]
fn cyclic_deep_transversals_and_rejections_have_exact_membership() {
    let generator = cycle(257);
    let group = PermutationGroup::new(257, vec![generator.clone()]).unwrap();
    let mut workspace = MembershipWorkspace::default();
    for power in 0..257 {
        let p = generator.pow(power);
        assert!(group.contains_with_workspace(&p, &mut workspace).unwrap());
        assert!(
            !group
                .contains_with_workspace(
                    &p.compose(&Permutation::from_cycles(257, &[&[0, 1]]).unwrap())
                        .unwrap(),
                    &mut workspace
                )
                .unwrap()
        );
    }
    assert_eq!(group.retained_transversal_bytes(), 0);
    assert!(group.storage_bytes_lower_bound() < 64 * 257);
}

#[test]
fn trace_prunes_regular_graph_before_leaves_without_changing_results() {
    let mut edges: Vec<_> = (0..12).map(|v| (v, (v + 1) % 12)).collect();
    edges.extend([(0, 6), (1, 3), (2, 8), (4, 9), (5, 11), (7, 10)]);
    let graph = Graph::new(vec![0; 12], &edges).unwrap();
    let fast = graph.analyze(SearchConfig::default()).unwrap();
    let plain = graph
        .analyze(SearchConfig {
            trace_pruning: false,
            orbit_pruning: false,
            ..SearchConfig::default()
        })
        .unwrap();
    assert_eq!(fast.canonical_code, plain.canonical_code);
    assert_eq!(fast.automorphisms.order(), plain.automorphisms.order());
    assert!(fast.stats.trace_pruned > 0);
    assert!(fast.stats.leaves < plain.stats.leaves);
    assert!(fast.stats.touched_cells > 0);
    assert_eq!(fast.stats.group_rebuilds, 1);
}
