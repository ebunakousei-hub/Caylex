//! Order certificates: the search proves the exact group order, and the BSGS
//! uses it to stop Schreier–Sims closure. Every claim is compared with an
//! independent exhaustive enumeration.
use caylex::*;
use std::collections::HashSet;

fn permutations(n: usize) -> Vec<Permutation> {
    fn rec(n: usize, cur: &mut Vec<u32>, used: &mut Vec<bool>, out: &mut Vec<Permutation>) {
        if cur.len() == n {
            out.push(Permutation::new(cur.clone()).unwrap());
            return;
        }
        for v in 0..n {
            if !used[v] {
                used[v] = true;
                cur.push(v as u32);
                rec(n, cur, used, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = vec![];
    rec(n, &mut vec![], &mut vec![false; n], &mut out);
    out
}
fn closure(n: usize, generators: &[Permutation]) -> HashSet<Permutation> {
    let mut seen = HashSet::from([Permutation::identity(n).unwrap()]);
    let mut queue: Vec<_> = seen.iter().cloned().collect();
    while let Some(p) = queue.pop() {
        for g in generators {
            let q = p.compose(g).unwrap();
            if seen.insert(q.clone()) {
                queue.push(q);
            }
        }
    }
    seen
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn permutation(&mut self, n: usize) -> Permutation {
        let mut images: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            images.swap(i, self.below(i + 1));
        }
        Permutation::new(images).unwrap()
    }
}
fn configs() -> Vec<SearchConfig> {
    let base = SearchConfig::default();
    vec![
        base,
        SearchConfig {
            orbit_pruning: false,
            ..base
        },
        SearchConfig {
            trace_pruning: false,
            ..base
        },
        SearchConfig {
            coset_pruning: false,
            ..base
        },
        SearchConfig {
            dynamic_constraints: false,
            ..base
        },
        SearchConfig {
            orbit_pruning: false,
            trace_pruning: false,
            coset_pruning: false,
            dynamic_constraints: false,
            ..base
        },
    ]
}
/// The group is exactly `expected`, its chain was certified by an order
/// bound, and the complete Schreier audit agrees.
fn assert_certified(group: &PermutationGroup, expected: &HashSet<Permutation>, context: &str) {
    assert_eq!(
        group.order().to_u128(),
        Some(expected.len() as u128),
        "{context}"
    );
    assert!(group.stats().known_order_early_exits >= 1, "{context}");
    assert_eq!(group.verify().unwrap().order, group.order(), "{context}");
    for p in expected {
        assert!(group.contains(p).unwrap(), "{context}");
    }
}

#[test]
fn order_bound_builds_the_same_group_as_full_closure() {
    let mut rng = Rng(0xA11CE);
    let mut cases: Vec<(usize, Vec<Permutation>)> = vec![
        (1, vec![]),
        (5, vec![]),
        // C2 wr S3 on 6 points, D6, A6, and an intransitive product.
        (
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 2, 4], &[1, 3, 5]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 2], &[1, 3]]).unwrap(),
            ],
        ),
        (
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap(),
                Permutation::from_cycles(6, &[&[1, 5], &[2, 4]]).unwrap(),
            ],
        ),
        (
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(6, &[&[1, 2, 3, 4, 5]]).unwrap(),
            ],
        ),
        (
            7,
            vec![
                Permutation::from_cycles(7, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(7, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(7, &[&[3, 4, 5, 6]]).unwrap(),
            ],
        ),
    ];
    for n in 2..=7 {
        for count in 1..=3 {
            cases.push((n, (0..count).map(|_| rng.permutation(n)).collect()));
        }
    }
    for (n, generators) in cases {
        let all = permutations(n);
        let expected = closure(n, &generators);
        let plain = PermutationGroup::new(n, generators.clone()).unwrap();
        let exact = GroupOrder::from_u128(expected.len() as u128);
        for base in [vec![], (0..n as u32).rev().collect::<Vec<_>>()] {
            let certified = PermutationGroup::with_base_and_exact_order(
                n,
                generators.clone(),
                &base,
                Some(&exact),
            )
            .unwrap();
            assert_certified(&certified, &expected, &format!("n={n} base={base:?}"));
            assert!(certified.base().starts_with(&base));
            assert!(
                certified.stats().schreier_candidates <= plain.stats().schreier_candidates
                    || !base.is_empty()
            );
            for p in &all {
                assert_eq!(certified.contains(p).unwrap(), expected.contains(p));
            }
            // A bound that is not tight never changes the group.
            let mut loose = exact.clone();
            loose.multiply(2);
            let unreached =
                PermutationGroup::with_base_and_order_bound(n, generators.clone(), &base, &loose)
                    .unwrap();
            assert_eq!(unreached.order(), exact);
            unreached.verify().unwrap();
            // An exact claim that the group does not reach is an error.
            assert!(matches!(
                PermutationGroup::with_base_and_exact_order(
                    n,
                    generators.clone(),
                    &base,
                    Some(&loose)
                ),
                Err(Error::Verification(_))
            ));
            // The certified chain supports every later operation.
            let extra = rng.permutation(n);
            let mut grown = certified.clone();
            grown.adjoin_generator(extra.clone()).unwrap();
            let mut all_generators = generators.clone();
            all_generators.push(extra);
            assert_eq!(
                grown.order().to_u128(),
                Some(closure(n, &all_generators).len() as u128)
            );
            grown.verify().unwrap();
            if n > 1 {
                let point = rng.below(n) as u32;
                let stabilizer = certified.point_stabilizer(point).unwrap();
                let fixing = expected
                    .iter()
                    .filter(|p| p.images()[point as usize] == point)
                    .count();
                assert_eq!(stabilizer.order().to_u128(), Some(fixing as u128));
                stabilizer.verify().unwrap();
            }
            for p in expected.iter().take(24) {
                let slp = certified.factorize_in_input_generators(p).unwrap().unwrap();
                assert_eq!(&certified.evaluate_input_slp(&slp).unwrap(), p);
            }
        }
        // A bound below the order of the seeded chain is detected.
        if expected.len() > 1 {
            assert!(matches!(
                PermutationGroup::with_base_and_order_bound(
                    n,
                    generators.clone(),
                    &[],
                    &GroupOrder::one()
                ),
                Err(Error::Verification(_))
            ));
        }
    }
}

#[test]
fn strong_generating_sets_enter_the_chain_directly() {
    let mut rng = Rng(0x5765);
    let mut groups: Vec<(usize, Vec<Permutation>)> = vec![
        (
            6,
            vec![
                Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 2, 4], &[1, 3, 5]]).unwrap(),
                Permutation::from_cycles(6, &[&[0, 2], &[1, 3]]).unwrap(),
            ],
        ),
        (
            7,
            vec![
                Permutation::from_cycles(7, &[&[0, 1, 2, 3, 4, 5, 6]]).unwrap(),
                Permutation::from_cycles(7, &[&[1, 2, 4], &[3, 6, 5]]).unwrap(),
            ],
        ),
        (
            7,
            vec![
                Permutation::from_cycles(7, &[&[0, 1, 2]]).unwrap(),
                Permutation::from_cycles(7, &[&[0, 1]]).unwrap(),
                Permutation::from_cycles(7, &[&[3, 4, 5, 6]]).unwrap(),
            ],
        ),
    ];
    for n in 3..=7 {
        for count in 1..=3 {
            groups.push((n, (0..count).map(|_| rng.permutation(n)).collect()));
        }
    }
    for (n, generators) in groups {
        let expected = closure(n, &generators);
        let all = permutations(n);
        let reference = PermutationGroup::new(n, generators.clone()).unwrap();
        let order = reference.order();
        let base = reference.base().to_vec();
        let mut strong: Vec<Permutation> = reference.strong_generators().cloned().collect();
        // Order and orientation are irrelevant to strength.
        for i in (1..strong.len()).rev() {
            strong.swap(i, rng.below(i + 1));
        }
        if let Some(first) = strong.first().cloned() {
            strong.push(first.inverse());
            strong.push(Permutation::identity(n).unwrap());
        }
        let direct =
            PermutationGroup::with_base_and_exact_order(n, strong.clone(), &base, Some(&order))
                .unwrap();
        let context = format!("n={n} generators={generators:?}");
        if !expected.is_empty() && order.to_u128() != Some(1) {
            assert_eq!(direct.stats().direct_strong_chains, 1, "{context}");
            assert_eq!(direct.stats().schreier_candidates, 0, "{context}");
            assert_eq!(direct.stats().inserted_residues, 0, "{context}");
        }
        assert_certified(&direct, &expected, &context);
        assert_eq!(direct.base(), &base[..]);
        for p in &all {
            assert_eq!(direct.contains(p).unwrap(), expected.contains(p));
        }
        for p in expected.iter().take(16) {
            let slp = direct.factorize_in_input_generators(p).unwrap().unwrap();
            assert_eq!(&direct.evaluate_input_slp(&slp).unwrap(), p);
            let word = direct.factorize(p).unwrap().unwrap();
            assert_eq!(&direct.evaluate_word(&word).unwrap(), p);
        }
        // Later operations treat a direct chain like any complete chain.
        let point = rng.below(n) as u32;
        let stabilizer = direct.point_stabilizer(point).unwrap();
        let fixing = expected
            .iter()
            .filter(|p| p.images()[point as usize] == point)
            .count();
        assert_eq!(stabilizer.order().to_u128(), Some(fixing as u128));
        stabilizer.verify().unwrap();
        let reversed: Vec<u32> = (0..n as u32).rev().collect();
        let rebased = direct.rebased(&reversed).unwrap();
        assert_eq!(rebased.order(), order);
        rebased.verify().unwrap();
        let extra = rng.permutation(n);
        let mut grown = direct.clone();
        grown.adjoin_generator(extra.clone()).unwrap();
        let mut more = generators.clone();
        more.push(extra);
        assert_eq!(
            grown.order().to_u128(),
            Some(closure(n, &more).len() as u128)
        );
        grown.verify().unwrap();
        // A base for which the set is not strong, a partial base (extended
        // by first moved points), and a loose bound: always the same group,
        // through the ordinary construction whenever the count falls short.
        for prefix in [reversed.clone(), base[..1.min(base.len())].to_vec(), vec![]] {
            let group = PermutationGroup::with_base_and_exact_order(
                n,
                strong.clone(),
                &prefix,
                Some(&order),
            )
            .unwrap();
            assert_certified(&group, &expected, &format!("{context} prefix={prefix:?}"));
            assert!(group.base().starts_with(&prefix));
        }
        let mut loose = order.clone();
        loose.multiply(3);
        let group =
            PermutationGroup::with_base_and_order_bound(n, strong.clone(), &base, &loose).unwrap();
        assert_eq!(group.stats().direct_strong_chains, 0);
        assert_eq!(group.order(), order);
        group.verify().unwrap();
    }
    // A large wreath product enters directly, with tree paths of length > 1
    // retained as inverse rows only.
    let graph = {
        let edges: Vec<(u32, u32)> = (0..12u32)
            .flat_map(|c| (0..5).map(move |v| (5 * c + v, 5 * c + (v + 1) % 5)))
            .collect();
        Graph::new(vec![0; 60], &edges).unwrap()
    };
    let result = graph.analyze_structural(SearchConfig::default()).unwrap();
    let stats = result.automorphisms.stats();
    assert_eq!(stats.direct_strong_chains, 1);
    assert_eq!(stats.schreier_candidates, 0);
    assert!(result.automorphisms.retained_transversal_bytes() > 0);
    result.automorphisms.verify().unwrap();
}

#[test]
fn certified_chain_skips_schreier_relations_of_large_wreath_products() {
    // (D5 wr S8) on 40 points, from generators that are strong for the
    // natural base. The order is 10^8 * 8!.
    let n = 40;
    let mut generators = vec![];
    for block in 0..8u32 {
        let o = 5 * block;
        generators.push(Permutation::from_cycles(n, &[&[o, o + 1, o + 2, o + 3, o + 4]]).unwrap());
        generators.push(Permutation::from_cycles(n, &[&[o + 1, o + 4], &[o + 2, o + 3]]).unwrap());
    }
    for block in 0..7u32 {
        let swap: Vec<Vec<u32>> = (0..5)
            .map(|i| vec![5 * block + i, 5 * block + 5 + i])
            .collect();
        let cycles: Vec<&[u32]> = swap.iter().map(Vec::as_slice).collect();
        generators.push(Permutation::from_cycles(n, &cycles).unwrap());
    }
    let order = GroupOrder::from_u128(10u128.pow(8) * 40_320);
    let plain = PermutationGroup::new(n, generators.clone()).unwrap();
    let certified =
        PermutationGroup::with_base_and_exact_order(n, generators, &[], Some(&order)).unwrap();
    assert_eq!(plain.order(), order);
    assert_eq!(certified.order(), order);
    assert!(certified.stats().known_order_early_exits >= 1);
    assert!(plain.stats().schreier_candidates > 0);
    assert!(certified.stats().schreier_candidates * 4 < plain.stats().schreier_candidates);
    assert_eq!(certified.verify().unwrap().order, order);
    for g in plain.strong_generators() {
        assert!(certified.contains(g).unwrap());
    }
    for g in certified.strong_generators() {
        assert!(plain.contains(g).unwrap());
    }
}

fn graph_from_mask(n: usize, mask: u32, colors: Vec<u32>) -> (Graph, Vec<(u32, u32)>) {
    let mut edges = vec![];
    let mut bit = 0;
    for a in 0..n as u32 {
        for b in a + 1..n as u32 {
            if mask >> bit & 1 == 1 {
                edges.push((a, b));
            }
            bit += 1;
        }
    }
    (Graph::new(colors, &edges).unwrap(), edges)
}

#[test]
fn search_certified_orders_match_exhaustive_automorphisms_of_small_graphs() {
    let mut rng = Rng(0xBEEF);
    for n in 0..=6usize {
        let all = permutations(n);
        let pairs = n * n.saturating_sub(1) / 2;
        let masks: Vec<u32> = if n < 6 {
            (0..1u32 << pairs).collect()
        } else {
            // 6 vertices: a seeded sample; the engine tests cover all 32768.
            (0..600)
                .map(|_| (rng.next() % (1 << pairs)) as u32)
                .collect()
        };
        for (index, mask) in masks.into_iter().enumerate() {
            // Alternate monochromatic and vertex-coloured instances.
            let colors: Vec<u32> = if index % 3 == 2 {
                (0..n).map(|_| rng.below(2) as u32).collect()
            } else {
                vec![0; n]
            };
            let (graph, _) = graph_from_mask(n, mask, colors);
            let expected: HashSet<_> = all
                .iter()
                .filter(|p| graph.is_automorphism(p).unwrap())
                .cloned()
                .collect();
            let mut code = None;
            for (i, config) in configs().into_iter().enumerate() {
                if n == 6 && i > 0 && index % 8 != 0 {
                    continue;
                }
                let result = graph.analyze(config).unwrap();
                assert_certified(
                    &result.automorphisms,
                    &expected,
                    &format!("n={n} mask={mask} config={i}"),
                );
                assert_eq!(
                    *code.get_or_insert(result.canonical_code.clone()),
                    result.canonical_code
                );
            }
        }
    }
}

#[test]
fn seeded_and_coloured_digraph_searches_keep_exact_certificates() {
    let mut rng = Rng(0x5EED);
    let n = 6;
    let all = permutations(n);
    for _ in 0..120 {
        let (graph, _) = graph_from_mask(n, (rng.next() % (1 << 15)) as u32, vec![0; n]);
        let expected: HashSet<_> = all
            .iter()
            .filter(|p| graph.is_automorphism(p).unwrap())
            .cloned()
            .collect();
        // Seeds: an arbitrary subset of the automorphisms, in arbitrary order.
        let seeds: Vec<_> = expected
            .iter()
            .filter(|_| rng.below(3) == 0)
            .cloned()
            .collect();
        let known = PermutationGroup::new(n, seeds).unwrap();
        let plain = graph.analyze(SearchConfig::default()).unwrap();
        let seeded = graph
            .analyze_with_automorphisms(&known, SearchConfig::default())
            .unwrap();
        assert_certified(&seeded.automorphisms, &expected, "seeded");
        assert_eq!(seeded.canonical_code, plain.canonical_code);
    }
    for _ in 0..200 {
        let n = 5;
        let all = permutations(n);
        let mut arcs = vec![];
        for a in 0..n as u32 {
            for b in 0..n as u32 {
                if rng.below(3) == 0 {
                    arcs.push((a, b, rng.below(2) as u32));
                }
            }
        }
        let colors: Vec<u32> = (0..n).map(|_| rng.below(2) as u32).collect();
        let digraph = ColoredDigraph::new(colors, &arcs).unwrap();
        let expected: HashSet<_> = all
            .iter()
            .filter(|p| digraph.is_automorphism(p).unwrap())
            .cloned()
            .collect();
        for config in configs() {
            let result = digraph.analyze(config).unwrap();
            assert_certified(&result.automorphisms, &expected, "digraph");
        }
    }
}

#[test]
fn subgroup_searches_certify_orders_against_exhaustive_enumeration() {
    let mut rng = Rng(0xC0DE);
    for round in 0..60 {
        let n = 4 + round % 3;
        let all = permutations(n);
        let g_generators: Vec<_> = (0..1 + rng.below(3)).map(|_| rng.permutation(n)).collect();
        let h_generators: Vec<_> = (0..1 + rng.below(2)).map(|_| rng.permutation(n)).collect();
        let g = PermutationGroup::new(n, g_generators.clone()).unwrap();
        let h = PermutationGroup::new(n, h_generators.clone()).unwrap();
        let g_elements = closure(n, &g_generators);
        let h_elements = closure(n, &h_generators);
        let set: Vec<u32> = (0..n as u32).filter(|_| rng.below(2) == 0).collect();
        let tuple: Vec<u32> = {
            let p = rng.permutation(n);
            p.images()[..1 + rng.below(n - 1)].to_vec()
        };
        let conjugate =
            |p: &Permutation, x: &Permutation| x.inverse().compose(p).unwrap().compose(x).unwrap();
        let expected_intersection: HashSet<_> =
            g_elements.intersection(&h_elements).cloned().collect();
        let expected_centralizer: HashSet<_> = g_elements
            .iter()
            .filter(|x| h_generators.iter().all(|p| &conjugate(p, x) == p))
            .cloned()
            .collect();
        let expected_normalizer: HashSet<_> = g_elements
            .iter()
            .filter(|x| {
                h_generators
                    .iter()
                    .all(|p| h_elements.contains(&conjugate(p, x)))
            })
            .cloned()
            .collect();
        let expected_set: HashSet<_> = g_elements
            .iter()
            .filter(|x| set.iter().all(|&v| set.contains(&x.images()[v as usize])))
            .cloned()
            .collect();
        let expected_tuple: HashSet<_> = g_elements
            .iter()
            .filter(|x| tuple.iter().all(|&v| x.images()[v as usize] == v))
            .cloned()
            .collect();
        for (i, config) in configs().into_iter().enumerate() {
            let context = format!("round={round} config={i}");
            // A result proved without search is one of the input groups and
            // carries that group's chain; a searched result is certified.
            let check = |result: SubgroupResult, expected: &HashSet<Permutation>| {
                if result.stats.early_exits == 0 {
                    assert_certified(&result.group, expected, &context);
                } else {
                    assert_eq!(
                        result.group.order().to_u128(),
                        Some(expected.len() as u128),
                        "{context}"
                    );
                    assert!(expected.iter().all(|p| result.group.contains(p).unwrap()));
                    result.group.verify().unwrap();
                }
            };
            check(
                intersection(&g, &h, config).unwrap(),
                &expected_intersection,
            );
            check(centralizer(&g, &h, config).unwrap(), &expected_centralizer);
            check(normalizer(&g, &h, config).unwrap(), &expected_normalizer);
            assert_certified(
                &set_stabilizer(&g, &set, config).unwrap().group,
                &expected_set,
                &context,
            );
            assert_certified(
                &tuple_stabilizer(&g, &tuple, config).unwrap().group,
                &expected_tuple,
                &context,
            );
        }
        // Relative canonicalization: the stabilizer of a graph inside g.
        let (graph, _) = graph_from_mask(
            n,
            (rng.next() % (1 << (n * (n - 1) / 2))) as u32,
            vec![0; n],
        );
        let expected_relative: HashSet<_> = g_elements
            .iter()
            .filter(|p| graph.is_automorphism(p).unwrap())
            .cloned()
            .collect();
        for config in configs() {
            let result = canonical_in_group(&g, &graph, config).unwrap();
            assert_certified(&result.stabilizer, &expected_relative, "relative");
        }
        let _ = all;
    }
}

// ---------------------------------------------------------------------------
// Structural decomposition: components, co-components and twin classes.
// ---------------------------------------------------------------------------

fn relabel(n: usize, edges: &[(u32, u32)], colors: &[u32], p: &Permutation) -> Graph {
    let mut new_colors = vec![0; n];
    for (v, &color) in colors.iter().enumerate() {
        new_colors[p.images()[v] as usize] = color;
    }
    let new_edges: Vec<_> = edges
        .iter()
        .map(|&(a, b)| (p.images()[a as usize], p.images()[b as usize]))
        .collect();
    Graph::new(new_colors, &new_edges).unwrap()
}
fn same_group(a: &PermutationGroup, b: &PermutationGroup) {
    assert_eq!(a.order(), b.order());
    for g in a.generators() {
        assert!(b.contains(g).unwrap());
    }
    for g in b.generators() {
        assert!(a.contains(g).unwrap());
    }
}
/// Every claim of one structural result, against the generic engine.
fn check_structural(
    n: usize,
    edges: &[(u32, u32)],
    colors: &[u32],
    rng: &mut Rng,
) -> StructuralGraphResult {
    let graph = Graph::new(colors.to_vec(), edges).unwrap();
    let config = SearchConfig {
        depth_limit: 4096,
        ..SearchConfig::default()
    };
    let structural = graph.analyze_structural(config).unwrap();
    let generic = graph.analyze(config).unwrap();
    same_group(&structural.automorphisms, &generic.automorphisms);
    for g in structural.automorphisms.generators() {
        assert!(graph.is_automorphism(g).unwrap());
    }
    assert!(structural.automorphisms.stats().known_order_early_exits >= 1);
    structural.automorphisms.verify().unwrap();
    // The code is the certificate of the relabelled graph: relabelling by the
    // canonical label gives a graph with the same code.
    let canonical = relabel(n, edges, colors, &structural.canonical_label);
    let again = canonical.analyze_structural(config).unwrap();
    assert_eq!(again.canonical_code, structural.canonical_code);
    // Invariance under an arbitrary relabelling, with an explicit isomorphism.
    let p = rng.permutation(n);
    let moved = relabel(n, edges, colors, &p);
    let other = moved.analyze_structural(config).unwrap();
    assert_eq!(other.canonical_code, structural.canonical_code);
    assert_eq!(
        other.structure.decomposed(),
        structural.structure.decomposed()
    );
    let isomorphism = structural
        .canonical_label
        .compose(&other.canonical_label.inverse())
        .unwrap();
    for &(a, b) in edges {
        let (x, y) = (
            isomorphism.images()[a as usize],
            isomorphism.images()[b as usize],
        );
        assert!(moved.neighbors(x).unwrap().contains(&y));
    }
    for (v, &color) in colors.iter().enumerate() {
        assert_eq!(moved.colors()[isomorphism.images()[v] as usize], color);
    }
    structural
}

#[test]
fn structural_groups_and_codes_match_exhaustive_enumeration_of_small_graphs() {
    let mut rng = Rng(0x57A7);
    for n in 0..=6usize {
        let all = permutations(n);
        let pairs = n * n.saturating_sub(1) / 2;
        let masks: Vec<u32> = if n < 6 {
            (0..1u32 << pairs).collect()
        } else {
            (0..1u32 << pairs).step_by(7).collect()
        };
        // Isomorphism classes by structural code and by the generic code.
        let mut by_structure = std::collections::HashMap::new();
        let mut by_search = std::collections::HashMap::new();
        let mut uncolored_classes = HashSet::new();
        for (index, &mask) in masks.iter().enumerate() {
            let colored = index % 4 == 3 && n > 0;
            let colors: Vec<u32> = if colored {
                (0..n).map(|_| rng.below(2) as u32).collect()
            } else {
                vec![0; n]
            };
            let (graph, edges) = graph_from_mask(n, mask, colors.clone());
            let result = graph.analyze_structural(SearchConfig::default()).unwrap();
            let expected: HashSet<_> = all
                .iter()
                .filter(|p| graph.is_automorphism(p).unwrap())
                .cloned()
                .collect();
            assert_certified(
                &result.automorphisms,
                &expected,
                &format!("n={n} mask={mask}"),
            );
            if index % 16 == 0 {
                check_structural(n, &edges, &colors, &mut rng);
            }
            let generic = graph.analyze(SearchConfig::default()).unwrap();
            let class = by_structure.len();
            let s = *by_structure
                .entry(result.canonical_code.clone())
                .or_insert(class);
            let class = by_search.len();
            let g = *by_search.entry(generic.canonical_code).or_insert(class);
            // The two canonical forms induce the same partition into
            // isomorphism classes, coloured graphs included.
            assert_eq!(s, g, "n={n} mask={mask}");
            if !colored {
                uncolored_classes.insert(result.canonical_code);
            }
        }
        assert_eq!(by_structure.len(), by_search.len());
        if n < 6 {
            // Every uncoloured class has a representative at index % 4 != 3
            // only by luck, so count over a second, uncoloured pass.
            let mut classes = HashSet::new();
            for &mask in &masks {
                let (graph, _) = graph_from_mask(n, mask, vec![0; n]);
                classes.insert(
                    graph
                        .analyze_structural(SearchConfig::default())
                        .unwrap()
                        .canonical_code,
                );
            }
            assert_eq!(classes.len(), [1, 1, 2, 4, 11, 34][n]);
        }
    }
}

type Piece = (usize, Vec<(u32, u32)>, Vec<u32>);
fn disjoint(parts: &[Piece]) -> Piece {
    let mut n = 0;
    let mut edges = vec![];
    let mut colors = vec![];
    for (size, part_edges, part_colors) in parts {
        edges.extend(
            part_edges
                .iter()
                .map(|&(a, b)| (a + n as u32, b + n as u32)),
        );
        colors.extend_from_slice(part_colors);
        n += size;
    }
    (n, edges, colors)
}
fn complement(n: usize, edges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let present: HashSet<_> = edges.iter().map(|&(a, b)| (a.min(b), a.max(b))).collect();
    (0..n as u32)
        .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
        .filter(|e| !present.contains(e))
        .collect()
}
fn cycle_edges(n: u32) -> Vec<(u32, u32)> {
    (0..n).map(|v| (v, (v + 1) % n)).collect()
}
fn random_edges(n: usize, percent: usize, rng: &mut Rng) -> Vec<(u32, u32)> {
    let mut edges = vec![];
    for a in 0..n as u32 {
        for b in a + 1..n as u32 {
            if rng.below(100) < percent {
                edges.push((a, b));
            }
        }
    }
    edges
}
fn part(n: usize, edges: Vec<(u32, u32)>) -> Piece {
    (n, edges, vec![0; n])
}
/// Substitute independent (or complete) sets of the given sizes for vertices.
fn blow_up(
    n: usize,
    edges: &[(u32, u32)],
    sizes: &[usize],
    clique: &[bool],
) -> (usize, Vec<(u32, u32)>) {
    let mut start = vec![0u32; n + 1];
    for v in 0..n {
        start[v + 1] = start[v] + sizes[v] as u32;
    }
    let mut out = vec![];
    for &(a, b) in edges {
        for i in start[a as usize]..start[a as usize + 1] {
            for j in start[b as usize]..start[b as usize + 1] {
                out.push((i, j));
            }
        }
    }
    for v in 0..n {
        if clique[v] {
            for i in start[v]..start[v + 1] {
                for j in i + 1..start[v + 1] {
                    out.push((i, j));
                }
            }
        }
    }
    (start[n] as usize, out)
}

#[test]
fn unions_joins_and_twins_agree_with_the_generic_search() {
    let mut rng = Rng(0xD15C);
    let petersen: Vec<(u32, u32)> = (0..5u32)
        .flat_map(|i| [(i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)])
        .collect();
    let k33: Vec<(u32, u32)> = (0..3u32)
        .flat_map(|a| (3..6u32).map(move |b| (a, b)))
        .collect();
    let prism: Vec<(u32, u32)> = (0..3u32)
        .flat_map(|i| [(i, (i + 1) % 3), (i + 3, (i + 1) % 3 + 3), (i, i + 3)])
        .collect();
    let mut cases: Vec<Piece> = vec![
        // Isomorphic copies: Aut(C) wr S_k.
        disjoint(&vec![part(5, cycle_edges(5)); 6]),
        disjoint(&vec![part(10, petersen.clone()); 3]),
        // Refinement-equivalent but non-isomorphic components.
        disjoint(&[
            part(6, k33.clone()),
            part(6, prism.clone()),
            part(6, k33.clone()),
            part(6, prism.clone()),
            part(6, k33),
        ]),
        disjoint(
            &(3..9)
                .map(|k| part(k as usize, cycle_edges(k)))
                .collect::<Vec<_>>(),
        ),
        disjoint(&[
            part(3, cycle_edges(3)),
            part(3, cycle_edges(3)),
            part(6, cycle_edges(6)),
            part(1, vec![]),
            part(1, vec![]),
            part(2, vec![(0, 1)]),
        ]),
        // Copies that differ only in vertex colours are not exchanged.
        disjoint(&[
            (4, cycle_edges(4), vec![0, 0, 0, 0]),
            (4, cycle_edges(4), vec![0, 1, 0, 1]),
            (4, cycle_edges(4), vec![0, 0, 0, 0]),
            (4, cycle_edges(4), vec![1, 0, 1, 0]),
            (4, cycle_edges(4), vec![1, 1, 0, 0]),
        ]),
        // Degenerate inputs.
        part(1, vec![]),
        part(2, vec![]),
        part(2, vec![(0, 1)]),
        part(9, vec![]),
        part(7, complement(7, &[])),
        // A star and a complete multipartite graph.
        part(12, (1..12).map(|v| (0, v)).collect()),
        part(
            9,
            complement(9, &disjoint(&vec![part(3, cycle_edges(3)); 3]).1),
        ),
    ];
    // Complements of unions are joins.
    for i in 0..5 {
        let (n, edges, colors) = cases[i].clone();
        cases.push((n, complement(n, &edges), colors));
    }
    // Twin classes over rigid and symmetric bases, mixed sizes and kinds.
    for round in 0..12 {
        let base_n = 5 + round % 4;
        let base = if round % 3 == 0 {
            cycle_edges(base_n as u32)
        } else {
            random_edges(base_n, 50, &mut rng)
        };
        let sizes: Vec<usize> = (0..base_n).map(|_| 1 + rng.below(3)).collect();
        let clique: Vec<bool> = (0..base_n).map(|_| rng.below(2) == 0).collect();
        let (n, edges) = blow_up(base_n, &base, &sizes, &clique);
        let colors = if round % 4 == 1 {
            (0..n).map(|_| rng.below(2) as u32).collect()
        } else {
            vec![0; n]
        };
        cases.push((n, edges, colors));
    }
    // Random cographs: only unions and joins all the way down.
    for round in 0..10 {
        let n = 6 + 3 * round;
        let mut parts: Vec<Vec<u32>> = (0..n as u32).map(|v| vec![v]).collect();
        let mut edges = vec![];
        while parts.len() > 1 {
            let a = parts.swap_remove(rng.below(parts.len()));
            let b = parts.swap_remove(rng.below(parts.len()));
            if rng.below(2) == 0 {
                for &x in &a {
                    for &y in &b {
                        edges.push((x, y));
                    }
                }
            }
            parts.push(a.into_iter().chain(b).collect());
        }
        cases.push((n, edges, vec![0; n]));
    }
    // No structure: the whole graph goes to the generic search.
    for n in [7usize, 12, 20] {
        cases.push((n, random_edges(n, 50, &mut rng), vec![0; n]));
    }
    for (n, edges, colors) in cases {
        // Shuffle the input so that nothing depends on vertex order.
        let p = rng.permutation(n);
        let shuffled_edges: Vec<_> = edges
            .iter()
            .map(|&(a, b)| (p.images()[a as usize], p.images()[b as usize]))
            .collect();
        let mut shuffled_colors = vec![0; n];
        for (v, &color) in colors.iter().enumerate() {
            shuffled_colors[p.images()[v] as usize] = color;
        }
        check_structural(n, &shuffled_edges, &shuffled_colors, &mut rng);
    }
}

#[test]
fn structural_recognition_reports_what_it_used() {
    let config = SearchConfig::default();
    // 4 x C5: one union node, one generic search per component, 3 copies.
    let (n, edges, colors) = disjoint(&vec![part(5, cycle_edges(5)); 4]);
    let result = Graph::new(colors, &edges)
        .unwrap()
        .analyze_structural(config)
        .unwrap();
    assert_eq!(n, 20);
    assert_eq!(result.structure.union_nodes, 1);
    assert_eq!(result.structure.isomorphic_copies, 3);
    assert_eq!(result.structure.generic_searches, 4);
    assert_eq!(result.structure.largest_generic_search, 5);
    assert_eq!(
        result.automorphisms.order().to_u128(),
        Some(10u128.pow(4) * 24)
    );
    // A star is a join of its centre with an independent set: no search.
    let star = Graph::new(vec![0; 30], &(1..30).map(|v| (0, v)).collect::<Vec<_>>()).unwrap();
    let result = star.analyze_structural(config).unwrap();
    assert_eq!(result.structure.generic_searches, 0);
    assert_eq!(result.structure.join_nodes, 1);
    assert_eq!(result.structure.union_nodes, 1);
    assert_eq!(result.stats.nodes, 0);
    let mut factorial = GroupOrder::one();
    for i in 2..=29 {
        factorial.multiply(i);
    }
    assert_eq!(result.automorphisms.order(), factorial);
    // C7 with every vertex replaced by 3 independent twins: (S3)^7 extended
    // by D7, from one search on the 7-vertex quotient.
    let (n, edges) = blow_up(7, &cycle_edges(7), &[3; 7], &[false; 7]);
    let result = Graph::new(vec![0; n], &edges)
        .unwrap()
        .analyze_structural(config)
        .unwrap();
    assert_eq!(result.structure.twin_nodes, 1);
    assert_eq!(result.structure.twin_vertices_contracted, 14);
    assert_eq!(result.structure.largest_generic_search, 7);
    assert_eq!(
        result.automorphisms.order().to_u128(),
        Some(6u128.pow(7) * 14)
    );
    // A graph without components, co-components or twins is searched whole.
    let plain = Graph::new(
        vec![0; 7],
        &[
            (0, 1),
            (1, 2),
            (2, 3),
            (3, 4),
            (4, 5),
            (2, 6),
            (5, 6),
            (0, 3),
        ],
    )
    .unwrap();
    let result = plain.analyze_structural(config).unwrap();
    assert!(!result.structure.decomposed());
    assert_eq!(result.structure.generic_searches, 1);
    assert_eq!(result.structure.largest_generic_search, 7);
}

/// Wrap `core` in `layers` of isolated (even layer) or dominating (odd
/// layer) vertices; `sizes[i]` vertices per layer, coloured `colors[i]`.
fn threshold_shell(core: &Piece, sizes: &[usize], colors: &[u32], dominating_first: bool) -> Piece {
    let (mut n, mut edges, mut vertex_colors) = core.clone();
    for (layer, (&size, &color)) in sizes.iter().zip(colors).enumerate() {
        let dominating = (layer % 2 == 0) == dominating_first;
        for _ in 0..size {
            let v = n as u32;
            if dominating {
                edges.extend((0..v).map(|w| (w, v)));
            }
            vertex_colors.push(color);
            n += 1;
        }
    }
    (n, edges, vertex_colors)
}

#[test]
fn peeled_chains_agree_with_the_generic_search_and_relabelling() {
    let mut rng = Rng(0x9EE1);
    let cores: Vec<Piece> = vec![
        part(0, vec![]),
        part(1, vec![]),
        part(5, cycle_edges(5)),
        part(
            10,
            vec![
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 4),
                (4, 0),
                (5, 7),
                (7, 9),
                (9, 6),
                (6, 8),
                (8, 5),
                (0, 5),
                (1, 6),
                (2, 7),
                (3, 8),
                (4, 9),
            ],
        ),
        disjoint(&[
            part(4, cycle_edges(4)),
            part(4, cycle_edges(4)),
            part(3, cycle_edges(3)),
        ]),
        part(6, complement(6, &cycle_edges(6))),
    ];
    for (index, core) in cores.iter().enumerate() {
        for trial in 0..12 {
            let layers = 1 + rng.below(9);
            let sizes: Vec<usize> = (0..layers).map(|_| 1 + rng.below(3)).collect();
            let colors: Vec<u32> = (0..layers)
                .map(|_| {
                    if trial % 3 == 0 {
                        rng.below(2) as u32
                    } else {
                        0
                    }
                })
                .collect();
            let (n, edges, vertex_colors) = threshold_shell(core, &sizes, &colors, trial % 2 == 0);
            let result = check_structural(n, &edges, &vertex_colors, &mut rng);
            if n >= 2 && layers >= 2 {
                assert!(
                    result.structure.peeled_nodes >= 1,
                    "core {index} trial {trial}"
                );
            }
            // A random core with a random shell: whatever the peel stops at
            // is analysed by the ordinary rules.
            let random = part(7, random_edges(7, 45, &mut rng));
            let (n, edges, vertex_colors) =
                threshold_shell(&random, &sizes, &colors, trial % 2 == 1);
            check_structural(n, &edges, &vertex_colors, &mut rng);
        }
    }
    // The isomorphism classes of two shells differ exactly when the shells do.
    let core = part(5, cycle_edges(5));
    let a = threshold_shell(&core, &[1, 2, 1], &[0, 0, 0], true);
    let b = threshold_shell(&core, &[2, 1, 1], &[0, 0, 0], true);
    let code = |p: &Piece| {
        Graph::new(p.2.clone(), &p.1)
            .unwrap()
            .analyze_structural(SearchConfig::default())
            .unwrap()
            .canonical_code
    };
    assert_ne!(code(&a), code(&b));
    assert_eq!(
        code(&a),
        code(&threshold_shell(&core, &[1, 2, 1], &[0, 0, 0], true))
    );
    // Long alternating shells with colours, deep beyond any recursion bound.
    let (_, edges, colors) = threshold_shell(
        &part(6, complement(6, &cycle_edges(6))),
        &vec![1; 600],
        &(0..600).map(|i| (i / 7 % 2) as u32).collect::<Vec<_>>(),
        false,
    );
    let graph = Graph::new(colors, &edges).unwrap();
    let config = SearchConfig {
        depth_limit: 4096,
        ..SearchConfig::default()
    };
    let result = graph.analyze_structural(config).unwrap();
    assert_eq!(result.structure.depth_fallbacks, 0);
    // The innermost isolated vertex leaves the core (no dominating vertex),
    // which may be disconnected: that union is left to the ordinary rules.
    assert_eq!(result.structure.peeled_nodes, 599);
    assert_eq!(result.structure.union_nodes, 300);
    same_group(
        &result.automorphisms,
        &graph.analyze(config).unwrap().automorphisms,
    );
    result.automorphisms.verify().unwrap();
}

#[test]
fn structural_analysis_respects_limits_and_deep_nesting() {
    // A threshold graph alternates isolated and dominating vertices: its
    // cotree is a path, far deeper than the recursion bound. Peeling handles
    // the whole path iteratively, with no generic search and no fallback.
    let n = 400usize;
    let mut edges = vec![];
    for v in 1..n as u32 {
        if v % 2 == 0 {
            edges.extend((0..v).map(|w| (w, v)));
        }
    }
    let graph = Graph::new(vec![0; n], &edges).unwrap();
    let config = SearchConfig {
        depth_limit: 4096,
        ..SearchConfig::default()
    };
    let result = graph.analyze_structural(config).unwrap();
    assert_eq!(result.structure.depth_fallbacks, 0);
    assert_eq!(result.structure.generic_searches, 0);
    assert_eq!(result.structure.peeled_nodes, n as u64 - 1);
    // Only vertices 0 and 1 are twins; every other vertex is fixed.
    assert_eq!(result.automorphisms.order().to_u128(), Some(2));
    same_group(
        &result.automorphisms,
        &graph.analyze(config).unwrap().automorphisms,
    );
    // A node budget of zero cannot run the search an indecomposable piece needs.
    let c5 = Graph::new(vec![0; 5], &cycle_edges(5)).unwrap();
    assert!(matches!(
        c5.analyze_structural(SearchConfig {
            node_limit: 0,
            ..SearchConfig::default()
        }),
        Err(Error::SearchLimit { .. })
    ));
    // The budget is shared by all pieces, not granted to each.
    let (_, edges, colors) = disjoint(&vec![part(5, cycle_edges(5)); 8]);
    let union = Graph::new(colors, &edges).unwrap();
    let full = union.analyze_structural(SearchConfig::default()).unwrap();
    assert!(matches!(
        union.analyze_structural(SearchConfig {
            node_limit: full.stats.nodes - 1,
            ..SearchConfig::default()
        }),
        Err(Error::SearchLimit { .. })
    ));
    // An expired outer deadline is an error, never a partial group.
    let scope = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(0),
        memory_limit_bytes: None,
    });
    let outcome = scope.and_then(|_scope| union.analyze_structural(SearchConfig::default()));
    assert!(outcome.is_err());
    assert_eq!(
        union
            .analyze_structural(SearchConfig::default())
            .unwrap()
            .automorphisms
            .order(),
        full.automorphisms.order()
    );
}

/// The cograph family `G_0 = 2K1`, `G_{k+1} = join(G_k + K2, 2K1)` on
/// `4 * levels + 2` vertices: each level adds a join and a union node that
/// no peeling shortcuts (the new pair is not dominating, nothing is
/// isolated), so the decomposition tree is about `2 * levels` deep.
fn nested_joins(levels: usize) -> (usize, Vec<(u32, u32)>) {
    let mut n = 2u32;
    let mut edges = vec![];
    for _ in 0..levels {
        edges.push((n, n + 1));
        for v in 0..n + 2 {
            edges.push((v, n + 2));
            edges.push((v, n + 3));
        }
        n += 4;
    }
    (n as usize, edges)
}

/// The digraph family `D_0 = C`, `D_{k+1} = (D_k + C) -> C` on
/// `6 * levels + 3` vertices, with `C` a directed triangle of colour 2 and
/// `->` arcs of colour 0 from every vertex of the left side to every vertex
/// of the right side, and back of colour 0 (`linear == false`: a complete
/// root) or colour 1 (a linear root). Triangles have no twins and no
/// universal vertices, and their rotations keep colour refinement from
/// being discrete, so nothing collapses the nesting: the tree is about
/// `2 * levels` deep.
fn nested_triangles(levels: usize, linear: bool) -> (Vec<u32>, Vec<(u32, u32, u32)>) {
    let triangle = |s: u32| [(s, s + 1, 2), (s + 1, s + 2, 2), (s + 2, s, 2)];
    let mut n = 3u32;
    let mut arcs = triangle(0).to_vec();
    for _ in 0..levels {
        arcs.extend(triangle(n));
        arcs.extend(triangle(n + 3));
        for v in 0..n + 3 {
            for w in n + 3..n + 6 {
                arcs.push((v, w, 0));
                arcs.push((w, v, u32::from(linear)));
            }
        }
        n += 6;
    }
    (vec![0; n as usize], arcs)
}

#[test]
fn structural_nesting_has_no_depth_bound() {
    // Version 5 handed everything below depth 160 to the generic search
    // (400 levels took 31 s there, 30 s of it searching). The work stack
    // keeps all of it structural, in a small fixed amount of call stack.
    // Every level copies the pieces below it, so the cost grows with the
    // cube of the depth; unoptimised builds check a shallower (but still
    // formerly cut-off) nesting, and leave relabelled copies to optimised
    // builds.
    let full = !cfg!(debug_assertions);
    let levels = if full { 400 } else { 90 };
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            let (n, edges) = nested_joins(levels);
            assert_eq!(n, 4 * levels + 2);
            let colors = vec![0; n];
            let graph = Graph::new(colors.clone(), &edges).unwrap();
            let result = graph.analyze_structural(SearchConfig::default()).unwrap();
            let s = &result.structure;
            assert_eq!(s.depth_fallbacks, 0);
            assert_eq!(s.generic_searches, 0);
            assert_eq!(
                (s.join_nodes, s.union_nodes),
                (2 * levels as u64, 2 * levels as u64)
            );
            // A swap of the new pair and of the new edge per level, and the
            // swap of the first pair.
            assert_eq!(
                result.automorphisms.order_factorization(),
                vec![(2, 2 * levels as u32 + 1)]
            );
            if full {
                let p = Rng(0xDEE9).permutation(n);
                let other = relabel(n, &edges, &colors, &p)
                    .analyze_structural(SearchConfig::default())
                    .unwrap();
                assert_eq!(other.canonical_code, result.canonical_code);
            }

            // Digraph pieces cost more per level; 90 levels already nest
            // deeper than version 5 went.
            let levels = if full { 120 } else { 90 };
            for linear in [false, true] {
                let (colors, arcs) = nested_triangles(levels, linear);
                let digraph = ColoredDigraph::new(colors.clone(), &arcs).unwrap();
                let result = digraph.analyze_structural(SearchConfig::default()).unwrap();
                let s = &result.structure;
                assert_eq!(s.depth_fallbacks, 0);
                // One search per triangle, nothing larger.
                assert_eq!(s.largest_generic_search, 3);
                let nodes = if linear { s.linear_nodes } else { s.join_nodes };
                assert_eq!((nodes, s.union_nodes), (levels as u64, levels as u64));
                // A rotation of each triangle, and the swap of the first two.
                assert_eq!(
                    result.automorphisms.order_factorization(),
                    vec![(2, 1), (3, 2 * levels as u32 + 1)]
                );
                if full {
                    let p = Rng(0xD1E9).permutation(colors.len());
                    let other = relabel_digraph(&arcs, &colors, &p)
                        .analyze_structural(SearchConfig::default())
                        .unwrap();
                    assert_eq!(other.canonical_code, result.canonical_code);
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// ---------------------------------------------------------------------------
// Exact early exits, factorized orders, block systems and isomorphism.
// ---------------------------------------------------------------------------

#[test]
fn group_operation_early_exits_fire_exactly_when_their_criterion_holds() {
    let mut rng = Rng(0xEA51);
    let mut exits = [0u32; 3];
    let mut searches = [0u32; 3];
    for round in 0..160 {
        let n = 4 + round % 3;
        let g_generators: Vec<_> = (0..1 + rng.below(3)).map(|_| rng.permutation(n)).collect();
        // Bias towards related pairs: subgroups, powers and conjugates of G.
        let h_generators: Vec<_> = match round % 4 {
            0 => (0..1 + rng.below(2)).map(|_| rng.permutation(n)).collect(),
            1 => g_generators.iter().map(|p| p.pow(2)).collect(),
            2 => vec![g_generators[0].clone()],
            _ => {
                let mut all = g_generators.clone();
                all.push(rng.permutation(n));
                all
            }
        };
        let g = PermutationGroup::new(n, g_generators.clone()).unwrap();
        let h = PermutationGroup::new(n, h_generators.clone()).unwrap();
        let g_elements = closure(n, &g_generators);
        let h_elements = closure(n, &h_generators);
        let conjugate =
            |p: &Permutation, x: &Permutation| x.inverse().compose(p).unwrap().compose(x).unwrap();
        let config = SearchConfig::default();

        let common: HashSet<_> = g_elements.intersection(&h_elements).cloned().collect();
        let result = intersection(&g, &h, config).unwrap();
        let nested = h_elements.is_subset(&g_elements) || g_elements.is_subset(&h_elements);
        assert_eq!(result.stats.early_exits == 1, nested, "round {round}");
        assert_eq!(result.stats.nodes == 0, nested);
        assert_eq!(result.group.order().to_u128(), Some(common.len() as u128));
        assert!(common.iter().all(|p| result.group.contains(p).unwrap()));
        result.group.verify().unwrap();
        assert_eq!(
            result.rbase.points,
            result.group.base()[..result.rbase.points.len()]
        );
        exits[0] += u32::from(nested);
        searches[0] += u32::from(!nested);

        let centralizing: HashSet<_> = g_elements
            .iter()
            .filter(|x| h_elements.iter().all(|p| &conjugate(p, x) == p))
            .cloned()
            .collect();
        let result = centralizer(&g, &h, config).unwrap();
        let all_commute = centralizing.len() == g_elements.len();
        assert_eq!(result.stats.early_exits == 1, all_commute, "round {round}");
        assert_eq!(
            result.group.order().to_u128(),
            Some(centralizing.len() as u128)
        );
        assert!(
            centralizing
                .iter()
                .all(|p| result.group.contains(p).unwrap())
        );
        exits[1] += u32::from(all_commute);
        searches[1] += u32::from(!all_commute);

        let normalizing: HashSet<_> = g_elements
            .iter()
            .filter(|x| {
                h_elements
                    .iter()
                    .all(|p| h_elements.contains(&conjugate(p, x)))
            })
            .cloned()
            .collect();
        let result = normalizer(&g, &h, config).unwrap();
        let all_normalize = normalizing.len() == g_elements.len();
        // G normalizing H always exits early. The only other exit is an
        // explicitly known full normalizer (regular cyclic or regular
        // elementary abelian H) that lies inside G.
        if all_normalize {
            assert_eq!(result.stats.early_exits, 1, "round {round}");
        } else if result.stats.early_exits == 1 {
            assert!(h.is_transitive() && h_elements.len() == n, "round {round}");
        }
        assert_eq!(
            result.group.order().to_u128(),
            Some(normalizing.len() as u128)
        );
        assert!(
            normalizing
                .iter()
                .all(|p| result.group.contains(p).unwrap())
        );
        exits[2] += u32::from(all_normalize);
        searches[2] += u32::from(!all_normalize);
    }
    // Both branches of every operation were exercised.
    assert!(exits.iter().all(|&c| c >= 5), "{exits:?}");
    assert!(searches.iter().all(|&c| c >= 5), "{searches:?}");
    // Degree mismatches are still reported before any shortcut.
    let a = PermutationGroup::new(4, vec![]).unwrap();
    let b = PermutationGroup::new(5, vec![]).unwrap();
    for outcome in [
        intersection(&a, &b, SearchConfig::default()),
        centralizer(&a, &b, SearchConfig::default()),
        normalizer(&a, &b, SearchConfig::default()),
    ] {
        assert!(matches!(outcome, Err(Error::DegreeMismatch { .. })));
    }
}

#[test]
fn order_factorization_from_orbit_lengths_matches_integer_factorization() {
    let mut rng = Rng(0xFAC7);
    let mut groups = vec![PermutationGroup::new(0, vec![]).unwrap()];
    for n in 1..=9 {
        for count in 0..=3 {
            groups.push(
                PermutationGroup::new(n, (0..count).map(|_| rng.permutation(n)).collect()).unwrap(),
            );
        }
    }
    // S36 and S60: orders beyond u128, with repeated small primes.
    for n in [36usize, 60] {
        groups.push(
            PermutationGroup::new(
                n,
                vec![
                    Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
                    Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
                ],
            )
            .unwrap(),
        );
    }
    // A prime-order regular group and a 2-group.
    groups.push(
        PermutationGroup::new(
            257,
            vec![Permutation::from_cycles(257, &[&(0..257).collect::<Vec<_>>()]).unwrap()],
        )
        .unwrap(),
    );
    groups.push(
        PermutationGroup::new(
            8,
            vec![
                Permutation::from_cycles(8, &[&[0, 1, 2, 3], &[4, 5, 6, 7]]).unwrap(),
                Permutation::from_cycles(8, &[&[0, 4], &[1, 5], &[2, 6], &[3, 7]]).unwrap(),
                Permutation::from_cycles(8, &[&[1, 3]]).unwrap(),
            ],
        )
        .unwrap(),
    );
    for group in groups {
        let factors = group.order_factorization();
        let expected: Vec<(String, u32)> = group
            .order()
            .try_factorize()
            .unwrap()
            .into_iter()
            .map(|(p, e)| (p.to_string(), e))
            .collect();
        let actual: Vec<(String, u32)> = factors.iter().map(|&(p, e)| (p.to_string(), e)).collect();
        assert_eq!(actual, expected, "order {}", group.order());
        assert!(factors.windows(2).all(|w| w[0].0 < w[1].0));
        let mut product = GroupOrder::one();
        for &(p, e) in &factors {
            for _ in 0..e {
                product.multiply(p);
            }
        }
        assert_eq!(product, group.order());
        // The factorization does not depend on the base.
        let n = group.degree();
        if n > 0 {
            let rebased = group.rebased(&[(n - 1) as u32]).unwrap();
            assert_eq!(rebased.order_factorization(), factors);
        }
    }
}

/// Every G-invariant partition, by brute force over all set partitions.
fn invariant_partitions(n: usize, generators: &[Permutation]) -> Vec<Vec<u32>> {
    fn rec(v: usize, n: usize, labels: &mut Vec<u32>, blocks: u32, out: &mut Vec<Vec<u32>>) {
        if v == n {
            out.push(labels.clone());
            return;
        }
        for b in 0..=blocks {
            labels.push(b);
            rec(v + 1, n, labels, blocks.max(b + 1), out);
            labels.pop();
        }
    }
    let mut all = vec![];
    rec(0, n, &mut vec![], 0, &mut all);
    all.into_iter()
        .filter(|labels| {
            generators.iter().all(|g| {
                (0..n).all(|a| {
                    (0..n).all(|b| {
                        (labels[a] == labels[b])
                            == (labels[g.images()[a] as usize] == labels[g.images()[b] as usize])
                    })
                })
            })
        })
        .collect()
}

#[test]
fn minimal_block_systems_by_suborbit_match_all_invariant_partitions() {
    let mut rng = Rng(0xB10C);
    let mut cases: Vec<(usize, Vec<Permutation>)> = vec![];
    for n in 3..=8usize {
        let cycle = Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap();
        let reflection =
            Permutation::new((0..n as u32).map(|v| (n as u32 - v) % n as u32).collect()).unwrap();
        let swap = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
        cases.push((n, vec![cycle.clone()]));
        cases.push((n, vec![cycle.clone(), reflection]));
        cases.push((n, vec![cycle.clone(), swap]));
        for _ in 0..6 {
            cases.push((n, vec![cycle.clone(), rng.permutation(n)]));
            // A random conjugate, so that nothing depends on point 0.
            let q = rng.permutation(n);
            let conjugated = q.inverse().compose(&cycle).unwrap().compose(&q).unwrap();
            cases.push((n, vec![conjugated, rng.permutation(n).pow(2)]));
        }
    }
    // Imprimitive wreath products: S2 wr S4 and S3 wr S2 with nested systems.
    cases.push((
        8,
        vec![
            Permutation::from_cycles(8, &[&[0, 1]]).unwrap(),
            Permutation::from_cycles(8, &[&[0, 2, 4, 6], &[1, 3, 5, 7]]).unwrap(),
            Permutation::from_cycles(8, &[&[0, 2], &[1, 3]]).unwrap(),
        ],
    ));
    cases.push((
        6,
        vec![
            Permutation::from_cycles(6, &[&[0, 1, 2]]).unwrap(),
            Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
            Permutation::from_cycles(6, &[&[0, 3], &[1, 4], &[2, 5]]).unwrap(),
        ],
    ));
    let mut nonempty = 0;
    for (n, generators) in cases {
        let group = PermutationGroup::new(n, generators.clone()).unwrap();
        // Independent answer: minimal elements among proper non-trivial
        // invariant partitions, ordered by refinement.
        let invariant: Vec<_> = invariant_partitions(n, &generators)
            .into_iter()
            .filter(|labels| {
                let blocks = labels.iter().max().unwrap() + 1;
                blocks > 1 && (blocks as usize) < n
            })
            .collect();
        let refines = |fine: &Vec<u32>, coarse: &Vec<u32>| {
            (0..n).all(|a| (0..n).all(|b| fine[a] != fine[b] || coarse[a] == coarse[b]))
        };
        let mut expected: Vec<Vec<u32>> = if group.is_transitive() {
            invariant
                .iter()
                .filter(|p| !invariant.iter().any(|q| q != *p && refines(q, p)))
                .cloned()
                .collect()
        } else {
            vec![]
        };
        expected.sort();
        nonempty += usize::from(!expected.is_empty());
        for base in [vec![], vec![(n - 1) as u32], vec![0], vec![1, 0]] {
            let rebased = PermutationGroup::with_base(n, generators.clone(), &base).unwrap();
            assert_eq!(
                rebased.minimal_block_systems().unwrap(),
                expected,
                "n={n} base={base:?}"
            );
            assert_eq!(
                rebased.is_primitive().unwrap(),
                group.is_transitive() && expected.is_empty()
            );
        }
    }
    assert!(nonempty >= 10);
}

fn brute_force_isomorphic(n: usize, a: &Graph, b: &Graph, all: &[Permutation]) -> bool {
    all.iter().any(|p| {
        (0..n as u32).all(|v| {
            a.colors()[v as usize] == b.colors()[p.images()[v as usize] as usize]
                && a.neighbors(v).unwrap().len()
                    == b.neighbors(p.images()[v as usize]).unwrap().len()
                && a.neighbors(v).unwrap().iter().all(|&w| {
                    b.neighbors(p.images()[v as usize])
                        .unwrap()
                        .contains(&p.images()[w as usize])
                })
        })
    })
}
fn assert_isomorphism(a: &Graph, b: &Graph, p: &Permutation) {
    for v in 0..a.degree() as u32 {
        let image = p.images()[v as usize];
        assert_eq!(a.colors()[v as usize], b.colors()[image as usize]);
        assert_eq!(
            a.neighbors(v).unwrap().len(),
            b.neighbors(image).unwrap().len()
        );
        for &w in a.neighbors(v).unwrap() {
            assert!(
                b.neighbors(image)
                    .unwrap()
                    .contains(&p.images()[w as usize])
            );
        }
    }
}

#[test]
fn isomorphism_agrees_with_brute_force_and_survives_the_transporter_budget() {
    let mut rng = Rng(0x150);
    for n in 0..=6usize {
        let all = permutations(n);
        let pairs = n * n.saturating_sub(1) / 2;
        for _ in 0..(if n < 3 { 8 } else { 220 }) {
            let mask = |rng: &mut Rng| (rng.next() % (1u64 << pairs)) as u32;
            let colors = |rng: &mut Rng, colored: bool| -> Vec<u32> {
                (0..n)
                    .map(|_| if colored { rng.below(2) as u32 } else { 0 })
                    .collect()
            };
            let colored = rng.below(3) == 0;
            let (a, a_edges) = graph_from_mask(n, mask(&mut rng), colors(&mut rng, colored));
            // Half of the partners are relabellings of `a`, half are random.
            let b = if rng.below(2) == 0 {
                relabel(n, &a_edges, a.colors(), &rng.permutation(n))
            } else {
                graph_from_mask(n, mask(&mut rng), colors(&mut rng, colored)).0
            };
            let expected = brute_force_isomorphic(n, &a, &b, &all);
            let found = a.isomorphism_to(&b, SearchConfig::default()).unwrap();
            assert_eq!(found.is_some(), expected, "n={n}");
            if let Some(p) = found {
                assert_isomorphism(&a, &b, &p);
            }
        }
    }
    // Symmetric pairs that are far beyond the linear transporter budget when
    // they are not isomorphic: the canonical-form fallback decides them.
    let (n, edges, colors) = disjoint(&vec![part(5, cycle_edges(5)); 14]);
    let a = Graph::new(colors.clone(), &edges).unwrap();
    let same = relabel(n, &edges, &colors, &rng.permutation(n));
    let p = a
        .isomorphism_to(&same, SearchConfig::default())
        .unwrap()
        .unwrap();
    assert_isomorphism(&a, &same, &p);
    // 12 x C5 + C10: same degrees and edge count, not isomorphic.
    let mut parts = vec![part(5, cycle_edges(5)); 12];
    parts.push(part(10, cycle_edges(10)));
    let (m, other_edges, other_colors) = disjoint(&parts);
    assert_eq!(m, n);
    let different = relabel(m, &other_edges, &other_colors, &rng.permutation(m));
    assert_eq!(
        a.isomorphism_to(&different, SearchConfig::default())
            .unwrap(),
        None
    );
    assert_eq!(
        different
            .isomorphism_to(&a, SearchConfig::default())
            .unwrap(),
        None
    );
    // A user limit below the budget is still a limit, not a wrong answer.
    assert!(matches!(
        a.isomorphism_to(
            &different,
            SearchConfig {
                node_limit: 8,
                ..SearchConfig::default()
            }
        ),
        Err(Error::SearchLimit { .. })
    ));
    // Different sizes and edge counts are rejected without a search.
    let small = Graph::new(vec![0; 3], &[(0, 1)]).unwrap();
    assert_eq!(
        a.isomorphism_to(&small, SearchConfig::default()).unwrap(),
        None
    );
}

// ---------------------------------------------------------------------------
// Regular elementary abelian groups: the normalizer is AGL(d, p).
// ---------------------------------------------------------------------------

/// Translations of F_p^d on p^d points (point = base-p code of the vector).
fn translations(p: u32, d: u32) -> (usize, Vec<Permutation>) {
    let n = p.pow(d) as usize;
    let generators = (0..d)
        .map(|i| {
            let step = p.pow(i);
            Permutation::new(
                (0..n as u32)
                    .map(|x| {
                        let digit = x / step % p;
                        x - digit * step + (digit + 1) % p * step
                    })
                    .collect(),
            )
            .unwrap()
        })
        .collect();
    (n, generators)
}
fn affine_order(p: u32, d: u32) -> GroupOrder {
    let mut order = GroupOrder::from_u128(u128::from(p.pow(d)));
    for i in 0..d {
        order.multiply(p.pow(d) - p.pow(i));
    }
    order
}
fn conjugate_all(generators: &[Permutation], q: &Permutation) -> Vec<Permutation> {
    generators
        .iter()
        .map(|g| q.inverse().compose(g).unwrap().compose(q).unwrap())
        .collect()
}

#[test]
fn regular_elementary_abelian_normalizers_are_affine_groups() {
    let mut rng = Rng(0xA6F1);
    let config = SearchConfig::default();
    // Exhaustive comparison in S4, S8 and S9, on arbitrarily relabelled points
    // and with redundant, non-basis generating sets.
    for (p, d) in [(2u32, 2u32), (2, 3), (3, 2)] {
        let (n, standard) = translations(p, d);
        let all = permutations(n);
        for round in 0..4 {
            let q = rng.permutation(n);
            let mut generators = conjugate_all(&standard, &q);
            if round % 2 == 1 {
                // Products first: the basis must be extracted, not assumed.
                let product = generators[0].compose(&generators[1]).unwrap();
                generators.insert(0, product.clone());
                generators.insert(1, product.pow(-1));
            }
            let h = PermutationGroup::new(n, generators.clone()).unwrap();
            let h_elements = closure(n, &generators);
            assert_eq!(h_elements.len(), n);
            let normalizing: HashSet<_> = all
                .iter()
                .filter(|x| {
                    generators.iter().all(|g| {
                        h_elements.contains(&x.inverse().compose(g).unwrap().compose(x).unwrap())
                    })
                })
                .cloned()
                .collect();
            let full = h
                .regular_elementary_abelian_normalizer()
                .unwrap()
                .expect("regular elementary abelian");
            assert_eq!(full.order(), affine_order(p, d));
            assert_eq!(full.order().to_u128(), Some(normalizing.len() as u128));
            assert!(normalizing.iter().all(|x| full.contains(x).unwrap()));
            full.verify().unwrap();
            // Inside ambient groups: Sym(n), Alt(n), the group itself, the
            // affine group, and arbitrary groups that contain neither.
            let symmetric = PermutationGroup::new(
                n,
                vec![
                    Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
                    Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
                ],
            )
            .unwrap();
            let alternating = PermutationGroup::new(
                n,
                (2..n as u32)
                    .map(|k| Permutation::from_cycles(n, &[&[0, 1, k]]).unwrap())
                    .collect(),
            )
            .unwrap();
            let mut ambients = vec![symmetric, alternating, h.clone(), full.clone()];
            for _ in 0..4 {
                ambients.push(
                    PermutationGroup::new(n, vec![rng.permutation(n), rng.permutation(n).pow(2)])
                        .unwrap(),
                );
                // A proper subgroup of the affine group that still contains H.
                let mut partial = generators.clone();
                partial.push(
                    full.generators()
                        .nth(d as usize + rng.below(2))
                        .unwrap()
                        .clone(),
                );
                ambients.push(PermutationGroup::new(n, partial).unwrap());
            }
            for ambient in ambients {
                let expected: HashSet<_> = normalizing
                    .iter()
                    .filter(|x| ambient.contains(x).unwrap())
                    .cloned()
                    .collect();
                let result = normalizer(&ambient, &h, config).unwrap();
                assert_eq!(
                    result.group.order().to_u128(),
                    Some(expected.len() as u128),
                    "p={p} d={d}"
                );
                assert!(expected.iter().all(|x| result.group.contains(x).unwrap()));
                result.group.verify().unwrap();
            }
        }
    }
    // Larger ranks and primes: order, containment of H, and the normalizing
    // property of every generator; the point stabilizer is GL(d, p).
    for (p, d) in [(2u32, 4u32), (5, 2), (3, 3), (2, 5), (7, 2), (2, 6), (3, 4)] {
        let (n, standard) = translations(p, d);
        let q = rng.permutation(n);
        let generators = conjugate_all(&standard, &q);
        let h = PermutationGroup::new(n, generators.clone()).unwrap();
        let full = h.regular_elementary_abelian_normalizer().unwrap().unwrap();
        assert_eq!(full.order(), affine_order(p, d), "p={p} d={d}");
        assert!(h.is_subgroup_of(&full).unwrap());
        assert!(full.is_normal(&h).unwrap());
        assert!(full.stats().known_order_early_exits >= 1);
        let stabilizer = full.point_stabilizer(q.images()[0]).unwrap();
        let mut linear = GroupOrder::one();
        for i in 0..d {
            linear.multiply(p.pow(d) - p.pow(i));
        }
        assert_eq!(stabilizer.order(), linear);
        if n <= 32 {
            full.verify().unwrap();
        }
        // In Sym(n) the answer is the affine group, found without search.
        let symmetric = PermutationGroup::new(
            n,
            vec![
                Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap(),
                Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
            ],
        )
        .unwrap();
        let result = normalizer(&symmetric, &h, config).unwrap();
        assert_eq!(result.group.order(), affine_order(p, d));
        assert_eq!(result.stats.early_exits, 1);
        assert_eq!(result.stats.nodes, 0);
    }
}

#[test]
fn affine_normalizer_requires_every_hypothesis() {
    let none = |n: usize, generators: Vec<Permutation>| {
        let group = PermutationGroup::new(n, generators).unwrap();
        assert!(
            group
                .regular_elementary_abelian_normalizer()
                .unwrap()
                .is_none(),
            "order {}",
            group.order()
        );
        group
    };
    let cycles = |n: usize, cycles: &[&[u32]]| Permutation::from_cycles(n, cycles).unwrap();
    // Elementary abelian but not transitive.
    none(4, vec![cycles(4, &[&[0, 1]]), cycles(4, &[&[2, 3]])]);
    // Transitive elementary abelian needs order n: this one has a fixed point.
    none(
        5,
        vec![
            cycles(5, &[&[0, 1], &[2, 3]]),
            cycles(5, &[&[0, 2], &[1, 3]]),
        ],
    );
    // Regular and abelian, but cyclic: C9 and C4 (rank 1 is the cyclic path).
    let c9 = none(9, vec![cycles(9, &[&[0, 1, 2, 3, 4, 5, 6, 7, 8]])]);
    assert!(c9.regular_cyclic_normalizer().unwrap().is_some());
    none(4, vec![cycles(4, &[&[0, 1, 2, 3]])]);
    none(7, vec![cycles(7, &[&[0, 1, 2, 3, 4, 5, 6]])]);
    // Regular abelian of exponent 4: C4 x C2 on 8 points.
    none(
        8,
        vec![
            cycles(8, &[&[0, 1, 2, 3], &[4, 5, 6, 7]]),
            cycles(8, &[&[0, 4], &[1, 5], &[2, 6], &[3, 7]]),
        ],
    );
    // Regular but non-abelian: S3 acting on itself, and Q8.
    none(
        6,
        vec![
            cycles(6, &[&[0, 1, 2], &[3, 5, 4]]),
            cycles(6, &[&[0, 3], &[1, 4], &[2, 5]]),
        ],
    );
    // Regular of composite non-prime-power order: C6 = C2 x C3.
    none(
        6,
        vec![
            cycles(6, &[&[0, 1, 2], &[3, 4, 5]]),
            cycles(6, &[&[0, 3], &[1, 4], &[2, 5]]),
        ],
    );
    // Too small or trivial.
    none(1, vec![]);
    none(3, vec![cycles(3, &[&[0, 1, 2]])]);
    // The generic normalizer still answers all of these correctly.
    let n = 8;
    let h = PermutationGroup::new(
        n,
        vec![
            cycles(8, &[&[0, 1, 2, 3], &[4, 5, 6, 7]]),
            cycles(8, &[&[0, 4], &[1, 5], &[2, 6], &[3, 7]]),
        ],
    )
    .unwrap();
    let symmetric = PermutationGroup::new(
        n,
        vec![
            cycles(8, &[&[0, 1, 2, 3, 4, 5, 6, 7]]),
            cycles(8, &[&[0, 1]]),
        ],
    )
    .unwrap();
    // |Hol(C4 x C2)| = 8 * |Aut(C4 x C2)| = 8 * 8.
    let result = normalizer(&symmetric, &h, SearchConfig::default()).unwrap();
    assert_eq!(result.group.order().to_u128(), Some(64));
}

#[test]
fn sampled_audit_accepts_complete_chains_and_rejects_false_certificates() {
    let mut rng = Rng(0xA0D1);
    for n in 2..=9 {
        for count in 1..=3 {
            let generators: Vec<Permutation> = (0..count).map(|_| rng.permutation(n)).collect();
            let group = PermutationGroup::new(n, generators).unwrap();
            // Nothing to sample from a trivial group (no nonidentity input).
            let expected = if group.is_trivial() { 0 } else { 24 };
            assert_eq!(group.audit_sample(24, n as u64).unwrap(), expected);
        }
    }
    let graph = Graph::new(vec![0; 40], &cycle_edges(40)).unwrap();
    let structural = graph.analyze_structural(SearchConfig::default()).unwrap();
    assert_eq!(structural.automorphisms.audit_sample(64, 7).unwrap(), 64);
    // A false certificate: S4 claimed to have order 4. The direct chain on
    // base [0, 1, 2] reaches 4 at once, so the bound is (wrongly) attained
    // and the incomplete chain is accepted, exactly the contract violation
    // the audit exists for. It accepts 4 of the 24 elements.
    let s4 = vec![
        Permutation::from_cycles(4, &[&[0, 1, 2, 3]]).unwrap(),
        Permutation::from_cycles(4, &[&[0, 1]]).unwrap(),
    ];
    let wrong = PermutationGroup::with_base_and_order_bound(
        4,
        s4.clone(),
        &[0, 1, 2],
        &GroupOrder::from_u128(4),
    )
    .unwrap();
    assert_eq!(wrong.order().to_u128(), Some(4));
    assert!(matches!(
        wrong.audit_sample(32, 1),
        Err(Error::Verification(_))
    ));
    assert!(wrong.verify().is_err());
    // The certified constructor audits in debug builds (and with the
    // `audit-certificates` feature), so the same claim is an error there.
    let exact = PermutationGroup::with_base_and_exact_order(
        4,
        s4,
        &[0, 1, 2],
        Some(&GroupOrder::from_u128(4)),
    );
    assert_eq!(exact.is_err(), PermutationGroup::CERTIFICATES_AUDITED);
    // The facade feature forwards to the BSGS crate.
    assert_eq!(
        PermutationGroup::CERTIFICATES_AUDITED,
        cfg!(any(debug_assertions, feature = "audit-certificates"))
    );
}

fn relabel_digraph(arcs: &[(u32, u32, u32)], colors: &[u32], p: &Permutation) -> ColoredDigraph {
    let mut new_colors = vec![0; colors.len()];
    for (v, &c) in colors.iter().enumerate() {
        new_colors[p.images()[v] as usize] = c;
    }
    let new_arcs: Vec<_> = arcs
        .iter()
        .map(|&(a, b, c)| (p.images()[a as usize], p.images()[b as usize], c))
        .collect();
    ColoredDigraph::new(new_colors, &new_arcs).unwrap()
}

/// Every claim of one digraph structural result, against the generic engine.
fn check_digraph(arcs: &[(u32, u32, u32)], colors: &[u32], rng: &mut Rng) -> StructuralGraphResult {
    let n = colors.len();
    let digraph = ColoredDigraph::new(colors.to_vec(), arcs).unwrap();
    let structural = digraph.analyze_structural(SearchConfig::default()).unwrap();
    let generic = digraph.analyze(SearchConfig::default()).unwrap();
    same_group(&structural.automorphisms, &generic.automorphisms);
    for g in structural.automorphisms.generators() {
        assert!(digraph.is_automorphism(g).unwrap());
    }
    structural.automorphisms.verify().unwrap();
    let p = rng.permutation(n);
    let moved = relabel_digraph(arcs, colors, &p);
    let other = moved.analyze_structural(SearchConfig::default()).unwrap();
    assert_eq!(other.canonical_code, structural.canonical_code);
    // canonical_label(a) then inverse canonical_label(b) is an isomorphism a -> b.
    let isomorphism = structural
        .canonical_label
        .compose(&other.canonical_label.inverse())
        .unwrap();
    assert!(
        ColoredDigraphTransporter::new(&digraph, &moved)
            .unwrap()
            .is_satisfied(&isomorphism)
    );
    structural
}

#[test]
fn digraph_structure_matches_exhaustive_enumeration_of_small_digraphs() {
    let mut rng = Rng(0xD16A);
    for n in 0..=4usize {
        let all = permutations(n);
        let pairs: Vec<(u32, u32)> = (0..n as u32)
            .flat_map(|a| (0..n as u32).filter(move |&b| b != a).map(move |b| (a, b)))
            .collect();
        // n <= 3: every arc is absent, colour 0, colour 1 or both; n = 4: every
        // third digraph with one arc colour. Some get loops and vertex colours.
        let states = if n <= 3 { 4u64 } else { 2 };
        let total = states.pow(pairs.len() as u32);
        let step = if n == 4 { 3 } else { 1 };
        let mut by_structure = std::collections::HashMap::new();
        let mut by_search = std::collections::HashMap::new();
        let mut index = 0u64;
        while index < total {
            let mut arcs = vec![];
            let mut code = index;
            for &(a, b) in &pairs {
                let state = code % states;
                code /= states;
                if state & 1 == 1 {
                    arcs.push((a, b, 0));
                }
                if state & 2 == 2 {
                    arcs.push((a, b, 1));
                }
            }
            let colors: Vec<u32> = if index % 5 == 4 {
                (0..n).map(|_| rng.below(2) as u32).collect()
            } else {
                vec![0; n]
            };
            if index % 7 == 6 && n > 0 {
                let v = rng.below(n) as u32;
                arcs.push((v, v, 3));
                if index % 2 == 0 {
                    arcs.push((0, 0, 2));
                }
                arcs.sort_unstable();
                arcs.dedup();
            }
            let digraph = ColoredDigraph::new(colors.clone(), &arcs).unwrap();
            let result = digraph.analyze_structural(SearchConfig::default()).unwrap();
            let expected: HashSet<_> = all
                .iter()
                .filter(|p| digraph.is_automorphism(p).unwrap())
                .cloned()
                .collect();
            assert_certified(
                &result.automorphisms,
                &expected,
                &format!("n={n} index={index}"),
            );
            if index % 37 == 0 {
                check_digraph(&arcs, &colors, &mut rng);
            }
            let generic = digraph.analyze(SearchConfig::default()).unwrap();
            let class = by_structure.len();
            let s = *by_structure
                .entry(result.canonical_code.clone())
                .or_insert(class);
            let class = by_search.len();
            let g = *by_search.entry(generic.canonical_code).or_insert(class);
            // The two canonical forms induce the same isomorphism classes.
            assert_eq!(s, g, "n={n} index={index}");
            index += step;
        }
        assert_eq!(by_structure.len(), by_search.len());
    }
}

#[test]
fn digraph_unions_and_twins_agree_with_the_generic_search() {
    let mut rng = Rng(0xD1C7);
    let directed_cycle = |k: u32, color: u32| -> Vec<(u32, u32, u32)> {
        (0..k).map(|v| (v, (v + 1) % k, color)).collect()
    };
    // Disjoint unions of directed cycles, some isomorphic, some coloured.
    let mut arcs = vec![];
    let mut colors = vec![];
    for (copy, &(k, color)) in [(5, 0), (5, 0), (5, 1), (3, 0), (5, 0), (4, 2)]
        .iter()
        .enumerate()
    {
        let offset = colors.len() as u32;
        arcs.extend(
            directed_cycle(k, color)
                .into_iter()
                .map(|(a, b, c)| (a + offset, b + offset, c)),
        );
        colors.extend(std::iter::repeat_n(u32::from(copy == 3), k as usize));
    }
    let result = check_digraph(&arcs, &colors, &mut rng);
    assert_eq!(result.structure.union_nodes, 1);
    assert!(result.structure.isomorphic_copies >= 2);
    // Blow-ups: substitute classes for the vertices of a random digraph.
    // Each class is independent or carries one symmetric colour inside, and
    // arcs between classes are uniform, so class members are twins.
    for trial in 0..24 {
        let k = 2 + rng.below(5);
        let mut quotient = vec![];
        for a in 0..k as u32 {
            for b in 0..k as u32 {
                if a != b && rng.below(100) < 40 {
                    quotient.push((a, b, rng.below(2) as u32));
                }
            }
        }
        let sizes: Vec<usize> = (0..k).map(|_| 1 + rng.below(3)).collect();
        let inside: Vec<Option<u32>> = (0..k)
            .map(|_| {
                if rng.below(2) == 0 {
                    None
                } else {
                    Some(rng.below(2) as u32)
                }
            })
            .collect();
        let mut start = vec![0u32; k + 1];
        for v in 0..k {
            start[v + 1] = start[v] + sizes[v] as u32;
        }
        let mut arcs = vec![];
        for &(a, b, c) in &quotient {
            for x in start[a as usize]..start[a as usize + 1] {
                for y in start[b as usize]..start[b as usize + 1] {
                    arcs.push((x, y, c));
                }
            }
        }
        for v in 0..k {
            if let Some(c) = inside[v] {
                for x in start[v]..start[v + 1] {
                    for y in start[v]..start[v + 1] {
                        if x != y {
                            arcs.push((x, y, c));
                        }
                    }
                }
            }
        }
        let n = start[k] as usize;
        let colors: Vec<u32> = (0..n)
            .map(|v| u32::from(trial % 3 == 0 && v % 4 == 0))
            .collect();
        let result = check_digraph(&arcs, &colors, &mut rng);
        if sizes.iter().any(|&s| s > 1) && trial % 3 != 0 {
            // An isolated independent class splits into singleton
            // components first; otherwise the twin rule must fire.
            let s = &result.structure;
            assert!(s.twin_nodes + s.isomorphic_copies >= 1, "trial {trial}");
        }
    }
    // The Paley tournament on 7 vertices is indecomposable: one generic search.
    let n = 7u32;
    let arcs: Vec<_> = (0..n)
        .flat_map(|a| [1, 2, 4].map(|d| (a, (a + d) % n, 0)))
        .collect();
    let result = check_digraph(&arcs, &vec![0; n as usize], &mut rng);
    assert_eq!(result.structure.generic_searches, 1);
    assert_eq!(result.automorphisms.order().to_u128(), Some(21));
}

#[test]
fn digraph_twin_rule_handles_adjacent_and_one_way_arcs() {
    let mut rng = Rng(0xD1C8);
    // Complete symmetric digraph with two arc colours inside: one adjacent
    // twin class, no generic search, Sym(5).
    let arcs: Vec<_> = (0..5u32)
        .flat_map(|a| {
            (0..5u32)
                .filter(move |&b| b != a)
                .flat_map(move |b| [(a, b, 1), (a, b, 4)])
        })
        .collect();
    let result = check_digraph(&arcs, &[7; 5], &mut rng);
    assert_eq!(result.structure.twin_nodes, 1);
    assert_eq!(result.structure.generic_searches, 0);
    assert_eq!(result.automorphisms.order().to_u128(), Some(120));
    // One-way arcs between two vertices are not twins (swapping reverses
    // the arc); a transitive tournament is rigid.
    let tournament: Vec<_> = (0..6u32)
        .flat_map(|a| (a + 1..6).map(move |b| (a, b, 0)))
        .collect();
    let result = check_digraph(&tournament, &[0; 6], &mut rng);
    assert_eq!(result.automorphisms.order().to_u128(), Some(1));
    assert_eq!(result.structure.twin_nodes, 0);
    // An out-star: the leaves are non-adjacent twins of the centre's arcs.
    let star: Vec<_> = (1..9u32).map(|v| (0, v, 2)).collect();
    let result = check_digraph(&star, &[0; 9], &mut rng);
    assert_eq!(result.structure.twin_nodes, 1);
    assert_eq!(result.automorphisms.order().to_u128(), Some(40320));
}

/// Substitute `modules[i]` for vertex `i` of `quotient`.
fn substitute(quotient: &Piece, modules: &[Piece]) -> Piece {
    let (k, quotient_edges, _) = quotient;
    assert_eq!(*k, modules.len());
    let mut start = vec![0u32; k + 1];
    for (i, m) in modules.iter().enumerate() {
        start[i + 1] = start[i] + m.0 as u32;
    }
    let mut edges = vec![];
    let mut colors = vec![];
    for (i, (_, inner, inner_colors)) in modules.iter().enumerate() {
        edges.extend(inner.iter().map(|&(a, b)| (a + start[i], b + start[i])));
        colors.extend_from_slice(inner_colors);
    }
    for &(a, b) in quotient_edges {
        for x in start[a as usize]..start[a as usize + 1] {
            for y in start[b as usize]..start[b as usize + 1] {
                edges.push((x, y));
            }
        }
    }
    (start[*k] as usize, edges, colors)
}

#[test]
fn sparse_module_shortcuts_keep_coloured_leaf_modules_and_cycle_groups() {
    let mut rng = Rng(0x5A1E);
    // Each central vertex has a pair of differently coloured leaves. The
    // leaf pairs are modules, but the same-colour twin rule cannot merge them.
    let edges = [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)];
    let colored = check_structural(6, &edges, &[0, 1, 2, 0, 1, 2], &mut rng);
    assert_eq!(colored.automorphisms.order().to_u128(), Some(2));
    assert_eq!(colored.structure.twin_nodes, 0);
    assert_eq!(colored.structure.module_nodes, 1);

    for n in [5, 20, 64, 65, 96] {
        let cycle = check_structural(n, &cycle_edges(n as u32), &vec![0; n], &mut rng);
        assert_eq!(cycle.structure.module_nodes, 0);
        assert_eq!(cycle.automorphisms.order().to_u128(), Some(2 * n as u128));
        let path_edges: Vec<_> = (1..n as u32).map(|v| (v - 1, v)).collect();
        let path = check_structural(n, &path_edges, &vec![0; n], &mut rng);
        assert_eq!(path.structure.module_nodes, 0);
        assert_eq!(path.automorphisms.order().to_u128(), Some(2));
    }
}

#[test]
fn substituted_modules_agree_with_the_generic_search() {
    let mut rng = Rng(0x30D5);
    let petersen = part(
        10,
        vec![
            (0, 1),
            (1, 2),
            (2, 3),
            (3, 4),
            (4, 0),
            (5, 7),
            (7, 9),
            (9, 6),
            (6, 8),
            (8, 5),
            (0, 5),
            (1, 6),
            (2, 7),
            (3, 8),
            (4, 9),
        ],
    );
    let p4 = part(4, vec![(0, 1), (1, 2), (2, 3)]);
    let bull = part(5, vec![(0, 1), (1, 2), (2, 0), (1, 3), (2, 4)]);
    let c5 = part(5, cycle_edges(5));
    // Prime quotients, each with random modules: copies of one module, or
    // different modules, with colours, and modules that are themselves
    // decomposable (so the recursion continues inside them).
    for (index, quotient) in [p4.clone(), c5.clone(), bull.clone(), petersen.clone()]
        .iter()
        .enumerate()
    {
        for trial in 0..10 {
            let same = trial % 2 == 0;
            let template = part(3 + rng.below(3), random_edges(5, 50, &mut rng));
            let template = (
                template.0,
                template
                    .1
                    .into_iter()
                    .filter(|&(a, b)| (a as usize) < template.0 && (b as usize) < template.0)
                    .collect::<Vec<_>>(),
                vec![0; template.0],
            );
            let modules: Vec<Piece> = (0..quotient.0)
                .map(|_| {
                    let m = if same {
                        template.clone()
                    } else {
                        let size = 1 + rng.below(5);
                        part(size, random_edges(size, 50, &mut rng))
                    };
                    let colors = if trial % 3 == 0 {
                        (0..m.0).map(|_| rng.below(2) as u32).collect()
                    } else {
                        vec![0; m.0]
                    };
                    (m.0, m.1, colors)
                })
                .collect();
            let (n, edges, colors) = substitute(quotient, &modules);
            let result = check_structural(n, &edges, &colors, &mut rng);
            let s = &result.structure;
            // Identical modules on a quotient with a nontrivial automorphism
            // keep colour refinement from becoming discrete, so the module
            // rule is tried; an asymmetric substitution may be left to the
            // search whole (Aut is then trivial).
            if same && template.0 > 1 {
                assert!(
                    s.module_nodes + s.twin_nodes >= 1,
                    "quotient {index} trial {trial}"
                );
            }
        }
    }
    // A module rule that twins cannot replace: P4 substituted by P4s (no
    // two vertices are twins), and a nested substitution.
    let (n, edges, colors) = substitute(&p4, &vec![p4.clone(); 4]);
    let result = check_structural(n, &edges, &colors, &mut rng);
    assert_eq!(result.structure.twin_nodes, 0);
    assert_eq!(result.structure.module_nodes, 1);
    // Four module searches (one per copy) and one quotient search.
    assert_eq!(result.structure.generic_searches, 5);
    // Aut(P4[P4]) = Aut(P4) x| Aut(P4)^4: 2 * 2^4.
    assert_eq!(result.automorphisms.order().to_u128(), Some(32));
    let inner = substitute(&c5, &vec![p4.clone(); 5]);
    let (n, edges, colors) = substitute(&petersen, &vec![inner; 10]);
    let result = check_structural(n, &edges, &colors, &mut rng);
    assert_eq!(result.structure.module_nodes, 11);
    // |Aut| = 120 * (10 * 2^5)^10.
    let mut expected = GroupOrder::from_u128(120);
    for _ in 0..10 {
        expected.multiply_u128(10 * 32);
    }
    assert_eq!(result.automorphisms.order(), expected);
    // Prime graphs are left to the search whole.
    let prime = Graph::new(vec![0; 10], &petersen.1).unwrap();
    let result = prime.analyze_structural(SearchConfig::default()).unwrap();
    assert_eq!(result.structure.module_nodes, 0);
    assert_eq!(result.structure.generic_searches, 1);
}

#[test]
fn structural_codes_of_all_six_vertex_graphs_match_the_generic_classes() {
    // Every third graph on six labelled vertices, against the generic engine:
    // same group, and the same partition into isomorphism classes.
    let mut by_structure = std::collections::HashMap::new();
    let mut by_search = std::collections::HashMap::new();
    for mask in (0..1u32 << 15).step_by(3) {
        let (graph, _) = graph_from_mask(6, mask, vec![0; 6]);
        let structural = graph.analyze_structural(SearchConfig::default()).unwrap();
        let generic = graph.analyze(SearchConfig::default()).unwrap();
        assert_eq!(
            structural.automorphisms.order(),
            generic.automorphisms.order(),
            "mask={mask}"
        );
        for g in structural.automorphisms.generators() {
            assert!(graph.is_automorphism(g).unwrap(), "mask={mask}");
        }
        let class = by_structure.len();
        let s = *by_structure
            .entry(structural.canonical_code)
            .or_insert(class);
        let class = by_search.len();
        let g = *by_search.entry(generic.canonical_code).or_insert(class);
        assert_eq!(s, g, "mask={mask}");
    }
    assert_eq!(by_structure.len(), by_search.len());
}

/// A random coloured digraph built by nested substitution: leaves are small
/// random digraphs, and inner nodes join their children completely by a
/// symmetric label, order them linearly by an asymmetric one, or substitute
/// them into a directed cycle or the Paley tournament on 7 vertices.
type Built = (usize, Vec<(u32, u32, u32)>, Vec<u32>);
fn nested_digraph(rng: &mut Rng, depth: usize, budget: usize) -> Built {
    let leaf = depth == 0 || budget < 4 || rng.below(4) == 0;
    if leaf {
        let n = 1 + rng.below(3);
        let mut arcs = vec![];
        for a in 0..n as u32 {
            for b in 0..n as u32 {
                if a != b && rng.below(3) == 0 {
                    arcs.push((a, b, rng.below(2) as u32));
                }
            }
            if rng.below(6) == 0 {
                arcs.push((a, a, 8));
            }
        }
        let colors = (0..n).map(|_| rng.below(2) as u32).collect();
        return (n, arcs, colors);
    }
    let kind = rng.below(3);
    let k = match kind {
        2 => {
            if rng.below(2) == 0 {
                7
            } else {
                3 + rng.below(3)
            }
        }
        _ => 2 + rng.below(3),
    };
    let mut children: Vec<Built> = Vec::with_capacity(k);
    for i in 0..k {
        if i > 0 && rng.below(2) == 0 {
            // Isomorphic copies make wreath products and quotient symmetry.
            let copy = children[rng.below(i)].clone();
            children.push(copy);
        } else {
            children.push(nested_digraph(rng, depth - 1, budget / k));
        }
    }
    let mut start = vec![0u32; k + 1];
    for i in 0..k {
        start[i + 1] = start[i] + children[i].0 as u32;
    }
    let mut arcs = vec![];
    let mut colors = vec![];
    for (i, (_, inner, c)) in children.iter().enumerate() {
        arcs.extend(
            inner
                .iter()
                .map(|&(a, b, col)| (a + start[i], b + start[i], col)),
        );
        colors.extend_from_slice(c);
    }
    // Colours `forward` on arcs i -> j and `backward` on j -> i between
    // members of children i and j.
    let mut join = |i: usize, j: usize, forward: &[u32], backward: &[u32]| {
        for x in start[i]..start[i + 1] {
            for y in start[j]..start[j + 1] {
                arcs.extend(forward.iter().map(|&c| (x, y, c)));
                arcs.extend(backward.iter().map(|&c| (y, x, c)));
            }
        }
    };
    match kind {
        0 => {
            let label: Vec<u32> = if rng.below(2) == 0 {
                vec![3]
            } else {
                vec![3, 4]
            };
            for i in 0..k {
                for j in i + 1..k {
                    join(i, j, &label, &label);
                }
            }
        }
        1 => {
            let (forward, backward): (Vec<u32>, Vec<u32>) = match rng.below(3) {
                0 => (vec![5], vec![]),
                1 => (vec![5], vec![6]),
                _ => (vec![5, 6], vec![6]),
            };
            for i in 0..k {
                for j in i + 1..k {
                    join(i, j, &forward, &backward);
                }
            }
        }
        _ => {
            let paley = k == 7;
            for i in 0..k {
                if paley {
                    for d in [1, 2, 4] {
                        join(i, (i + d) % 7, &[7], &[]);
                    }
                } else {
                    join(i, (i + 1) % k, &[7], &[]);
                }
            }
        }
    }
    (start[k] as usize, arcs, colors)
}

#[test]
fn digraph_modules_agree_with_the_generic_search_and_relabelling() {
    let mut rng = Rng(0xD16D_0D05);
    let (mut modules, mut linear, mut joins) = (0, 0, 0);
    for trial in 0..160 {
        let (n, mut arcs, colors) = nested_digraph(&mut rng, 3, 60);
        arcs.sort_unstable();
        arcs.dedup();
        let result = check_digraph(&arcs, &colors, &mut rng);
        let s = &result.structure;
        modules += s.module_nodes;
        linear += s.linear_nodes;
        joins += s.join_nodes;
        assert!(
            n <= 1 || s.decomposed() || s.generic_searches == 1,
            "trial {trial}"
        );
    }
    assert!(
        modules >= 10 && linear >= 10 && joins >= 10,
        "{modules} {linear} {joins}"
    );
}

#[test]
fn digraph_linear_and_complete_roots_need_no_search() {
    let mut rng = Rng(0xD16D_0D06);
    // A transitive tournament is rigid; colour refinement is discrete, so
    // the module search is skipped and one cheap generic search runs.
    let tournament: Vec<_> = (0..40u32)
        .flat_map(|a| (a + 1..40).map(move |b| (a, b, 0)))
        .collect();
    let result = check_digraph(&tournament, &[0; 40], &mut rng);
    assert_eq!(result.structure.generic_searches, 1);
    assert_eq!(result.automorphisms.order().to_u128(), Some(1));
    // Three directed 5-cycles, ordered (C5 -> C5 -> C5) or joined both ways.
    let cycles: Vec<(u32, u32, u32)> = (0..3u32)
        .flat_map(|c| (0..5u32).map(move |v| (5 * c + v, 5 * c + (v + 1) % 5, 0)))
        .collect();
    for (symmetric, order) in [(false, 125u128), (true, 750)] {
        let mut arcs = cycles.clone();
        for x in 0..15u32 {
            for y in 0..15u32 {
                if x / 5 < y / 5 {
                    arcs.push((x, y, 1));
                    if symmetric {
                        arcs.push((y, x, 1));
                    }
                }
            }
        }
        let result = check_digraph(&arcs, &[0; 15], &mut rng);
        let s = &result.structure;
        assert_eq!(
            (s.linear_nodes, s.join_nodes),
            if symmetric { (0, 1) } else { (1, 0) }
        );
        assert_eq!(result.automorphisms.order().to_u128(), Some(order));
    }
}
