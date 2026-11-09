use caylex::*;

fn cycle(n: usize) -> Permutation {
    Permutation::new((0..n).map(|x| ((x + 1) % n) as u32).collect()).unwrap()
}

#[test]
fn cyclic_partial_maps_use_exact_translations_with_arbitrary_base_and_labels() {
    for n in [2, 6, 12, 17, 257] {
        let mut labels: Vec<_> = (0..n as u32).collect();
        // Deterministic conjugation with no requirement that n be prime.
        for i in 0..n {
            labels.swap(i, (i * 37 + 11) % n);
        }
        let q = Permutation::new(labels).unwrap();
        let c = q.inverse().compose(&cycle(n)).unwrap().compose(&q).unwrap();
        let base: Vec<_> = (0..n as u32).rev().collect();
        let generators = if n == 6 || n == 12 {
            // No input alone is an n-cycle; the complete group is still C_n.
            vec![c.pow(2), c.pow(3)]
        } else {
            vec![c.clone()]
        };
        let g = PermutationGroup::with_base(n, generators, &base).unwrap();
        let mut sifter = PrefixSifter::new(g.clone());
        for power in (0..n).rev() {
            let p = c.pow(power as i64);
            let targets: Vec<_> = base.iter().map(|&x| p.images()[x as usize]).collect();
            assert!(sifter.set_images(&targets[..1]).unwrap());
            assert_eq!(sifter.representative(), p.images());
            assert_eq!(sifter.inverse_representative(), p.inverse().images());
            assert!(sifter.allows_next(targets[1]));
            assert!(!sifter.allows_next(targets[0]));
            assert!(sifter.set_images(&targets[..2]).unwrap());
            assert!(sifter.set_images(&targets).unwrap());
            assert_eq!(sifter.representative(), p.images());
            assert!(sifter.set_images(&[]).unwrap());
            assert!(sifter.set_images(&targets).unwrap());
            let mut bad = targets;
            bad[1] = bad[0];
            assert!(!sifter.set_images(&bad[..2]).unwrap());
            assert!(sifter.set_images(&[]).unwrap());
        }
        assert!(sifter.set_images(&[n as u32]).is_err());
        assert!(sifter.set_images(&[]).unwrap());
        g.verify().unwrap();
    }
}

#[test]
fn known_suffix_symmetries_skip_redundant_prefix_closure() {
    let n = 10;
    let graph = Graph::new(vec![0; n], &[]).unwrap();
    let generators = (0..n as u32 - 1)
        .rev()
        .map(|point| Permutation::from_cycles(n, &[&[point, point + 1]]).unwrap())
        .collect();
    let known = PermutationGroup::new(n, generators).unwrap();
    let seeded = graph
        .analyze_with_automorphisms(&known, SearchConfig::default())
        .unwrap();
    let generic = graph.analyze(SearchConfig::default()).unwrap();
    assert_eq!(seeded.stats.leaves, 1);
    assert_eq!(seeded.stats.prefix_closure_products, 0);
    assert_eq!(seeded.canonical_code, generic.canonical_code);
    assert_eq!(seeded.automorphisms.order(), generic.automorphisms.order());
    assert_eq!(seeded.automorphisms.order().to_u128(), Some(3_628_800));
    seeded.automorphisms.verify().unwrap();
}

#[test]
fn uniform_graph_seeds_preserve_codes_and_full_groups_against_unpruned_search() {
    for n in 4..=7 {
        for complete in [false, true] {
            let edges: Vec<_> = if complete {
                (0..n as u32)
                    .flat_map(|v| (v + 1..n as u32).map(move |w| (v, w)))
                    .collect()
            } else {
                vec![]
            };
            for colors in [vec![11; n], (0..n).map(|v| (v % 2) as u32).collect()] {
                let graph = Graph::new(colors, &edges).unwrap();
                let fast = graph.analyze(SearchConfig::default()).unwrap();
                if n == 4 && graph.colors().iter().all(|&c| c == 11) {
                    assert_eq!(fast.stats.leaves, 1);
                }
                let slow = graph
                    .analyze(SearchConfig {
                        orbit_pruning: false,
                        trace_pruning: false,
                        coset_pruning: false,
                        ..SearchConfig::default()
                    })
                    .unwrap();
                assert_eq!(fast.canonical_code, slow.canonical_code);
                assert_eq!(fast.automorphisms.order(), slow.automorphisms.order());
                for p in fast.automorphisms.generators() {
                    assert!(graph.is_automorphism(p).unwrap());
                }
                fast.automorphisms.verify().unwrap();
            }
        }
    }
    let graph = Graph::new(vec![0; 64], &[]).unwrap();
    assert!(matches!(
        graph.analyze(SearchConfig {
            time_limit_ms: Some(0),
            ..SearchConfig::default()
        }),
        Err(Error::TimeLimit { .. })
    ));
    assert!(
        graph
            .analyze(SearchConfig {
                memory_limit_bytes: Some(1),
                ..SearchConfig::default()
            })
            .is_err()
    );
    assert!(
        graph
            .analyze(SearchConfig {
                node_limit: 1,
                ..SearchConfig::default()
            })
            .is_err()
    );
}

#[test]
fn certified_chains_keep_slps_and_remain_complete_after_growth_and_base_swaps() {
    for n in 3..=9 {
        let identity = Permutation::identity(n).unwrap();
        let c = cycle(n);
        let inputs = vec![identity, c.clone(), c.clone()];
        let mut group = PermutationGroup::with_base(n, inputs.clone(), &[n as u32 - 1]).unwrap();
        assert_eq!(group.stats().schreier_candidates, 0);
        assert!(group.stats().known_order_early_exits > 0);
        for k in 0..n {
            let p = c.pow(k as i64);
            let slp = group.factorize_in_input_generators(&p).unwrap().unwrap();
            assert_eq!(slp.evaluate(&inputs).unwrap(), p);
        }
        group.verify().unwrap();
        let swap = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
        group.adjoin_generator(swap.clone()).unwrap();
        let expected: u128 = (1..=n as u128).product();
        assert_eq!(group.order().to_u128(), Some(expected));
        let rebased = group.rebased(&[1, n as u32 - 1, 0]).unwrap();
        rebased.verify().unwrap();
        let mut grown_inputs = inputs;
        grown_inputs.push(swap.clone());
        let witness = rebased
            .factorize_in_input_generators(&swap)
            .unwrap()
            .unwrap();
        assert_eq!(witness.evaluate(&grown_inputs).unwrap(), swap);

        let adjacent: Vec<_> = (0..n as u32 - 1)
            .map(|x| Permutation::from_cycles(n, &[&[x, x + 1]]).unwrap())
            .collect();
        let symmetric = PermutationGroup::new(n, adjacent.clone()).unwrap();
        assert_eq!(symmetric.order().to_u128(), Some(expected));
        assert_eq!(symmetric.stats().schreier_candidates, 0);
        symmetric.verify().unwrap();
        assert_eq!(
            symmetric
                .factorize_in_input_generators(&c)
                .unwrap()
                .unwrap()
                .evaluate(&adjacent)
                .unwrap(),
            c
        );
    }
    // One generator with unequal cycles is not a regular cycle: lcm(3,2)=6,
    // even though its first orbit has size only 3.
    let p = Permutation::from_cycles(5, &[&[0, 1, 2], &[3, 4]]).unwrap();
    let g = PermutationGroup::new(5, vec![p.clone()]).unwrap();
    assert_eq!(g.order().to_u128(), Some(6));
    g.verify().unwrap();
    for k in 0..6 {
        assert!(g.contains(&p.pow(k)).unwrap());
    }
}
