use caylex::*;
use std::time::Duration;

fn cycle(n: usize) -> Permutation {
    Permutation::new((0..n).map(|x| ((x + 1) % n) as u32).collect()).unwrap()
}

#[test]
fn triviality_and_series_do_not_depend_on_redundant_base_points() {
    for n in 1..=6 {
        let base: Vec<_> = (0..n as u32).rev().collect();
        let g = PermutationGroup::with_base(n, vec![], &base).unwrap();
        assert!(g.is_trivial());
        assert!(g.is_solvable().unwrap());
        assert!(g.is_nilpotent().unwrap());
        assert!(
            g.derived_series()
                .unwrap()
                .iter()
                .all(PermutationGroup::is_trivial)
        );
        assert!(
            g.lower_central_series()
                .unwrap()
                .iter()
                .all(PermutationGroup::is_trivial)
        );
        let c = PermutationGroup::with_base(n, vec![cycle(n)], &base).unwrap();
        let stabilizer = c.pointwise_stabilizer(&[base[0]]).unwrap();
        assert!(stabilizer.is_trivial());
        assert!(stabilizer.is_solvable().unwrap());
        assert!(stabilizer.is_nilpotent().unwrap());
    }
}

#[test]
fn cyclic_twelve_has_both_minimal_block_systems() {
    let g = PermutationGroup::new(12, vec![cycle(12)]).unwrap();
    let mut expected = vec![
        (0..12).map(|x| x % 4).collect::<Vec<_>>(),
        (0..12).map(|x| x % 6).collect(),
    ];
    expected.sort();
    assert_eq!(g.minimal_block_systems().unwrap(), expected);
}

#[test]
fn arbitrary_precision_factorization_never_labels_a_composite_remainder_prime() {
    let p = GroupOrder::from_u128(100_003);
    let q = GroupOrder::from_u128(100_019);
    let mut n = GroupOrder::one();
    for _ in 0..4 {
        n.multiply_order(&p);
        n.multiply_order(&q);
    }
    assert!(n.to_u128().is_none());
    assert_eq!(n.factorize(), vec![(p, 4), (q, 4)]);
}

#[test]
fn enumeration_and_block_search_honor_an_expired_outer_deadline() {
    let group = PermutationGroup::new(12, vec![cycle(12)]).unwrap();
    let scope = ResourceScope::enter(ResourceLimits {
        time_limit_ms: Some(1),
        ..ResourceLimits::default()
    })
    .unwrap();
    std::thread::sleep(Duration::from_millis(5));
    assert!(matches!(group.elements(12), Err(Error::TimeLimit { .. })));
    assert!(matches!(
        group.minimal_block_systems(),
        Err(Error::TimeLimit { .. })
    ));
    assert!(matches!(
        GroupOrder::from_u128(100_003).try_factorize(),
        Err(Error::TimeLimit { .. })
    ));
    drop(scope);
    assert_eq!(group.elements(12).unwrap().unwrap().len(), 12);
}

#[test]
fn word_tuple_and_partial_map_operations_honor_outer_resource_limits() {
    let generator = cycle(12);
    let group = PermutationGroup::with_base(12, vec![generator.clone()], &[7, 0]).unwrap();
    let word = group.factorize(&generator).unwrap().unwrap();
    let slp = group
        .factorize_in_input_generators(&generator)
        .unwrap()
        .unwrap();
    let mut sifter = PrefixSifter::new(group.clone());
    for limits in [
        ResourceLimits {
            time_limit_ms: Some(1),
            memory_limit_bytes: None,
        },
        ResourceLimits {
            time_limit_ms: None,
            memory_limit_bytes: Some(1),
        },
    ] {
        if limits.memory_limit_bytes.is_some() {
            // A too-small memory budget is rejected before any operation.
            assert!(ResourceScope::enter(limits).is_err());
            continue;
        }
        let scope = ResourceScope::enter(limits).unwrap();
        std::thread::sleep(Duration::from_millis(5));
        assert!(matches!(
            group.evaluate_word(&word),
            Err(Error::TimeLimit { .. })
        ));
        assert!(matches!(
            group.canonical_tuple(&[11, 11, 2]),
            Err(Error::TimeLimit { .. })
        ));
        assert!(matches!(
            sifter.set_images(&[8]),
            Err(Error::TimeLimit { .. })
        ));
        assert!(matches!(
            slp.evaluate(std::slice::from_ref(&generator)),
            Err(Error::TimeLimit { .. })
        ));
        drop(scope);
    }
    assert_eq!(group.evaluate_word(&word).unwrap(), generator);
    assert_eq!(
        group.canonical_tuple(&[11, 11, 2]).unwrap().0,
        vec![0, 0, 3]
    );
    assert!(sifter.set_images(&[8]).unwrap());
    assert_eq!(
        slp.evaluate(std::slice::from_ref(&generator)).unwrap(),
        generator
    );
}

fn brute_minimal_blocks(n: usize, generators: &[Permutation]) -> Vec<Vec<u32>> {
    fn partitions(prefix: &mut Vec<u32>, n: usize, out: &mut Vec<Vec<u32>>) {
        if prefix.len() == n {
            out.push(prefix.clone());
            return;
        }
        let max = prefix.iter().copied().max().unwrap_or(0);
        for color in 0..=max + 1 {
            prefix.push(color);
            partitions(prefix, n, out);
            prefix.pop();
        }
    }
    let mut orbit = std::collections::BTreeSet::from([0u32]);
    loop {
        let old = orbit.len();
        for g in generators {
            for x in orbit.clone() {
                orbit.insert(g.images()[x as usize]);
            }
        }
        if orbit.len() == old {
            break;
        }
    }
    if orbit.len() != n {
        return vec![];
    }
    let mut all = Vec::new();
    partitions(&mut vec![0], n, &mut all);
    let invariant: Vec<_> = all
        .into_iter()
        .filter(|labels| {
            let classes = *labels.iter().max().unwrap() as usize + 1;
            classes > 1
                && classes < n
                && generators.iter().all(|g| {
                    (0..n).all(|a| {
                        (0..n).all(|b| {
                            labels[a] != labels[b]
                                || labels[g.images()[a] as usize] == labels[g.images()[b] as usize]
                        })
                    })
                })
        })
        .collect();
    invariant
        .iter()
        .filter(|labels| {
            !invariant.iter().any(|finer| {
                let a = labels.iter().filter(|&&v| v == 0).count();
                let b = finer.iter().filter(|&&v| v == 0).count();
                b < a && (0..n).all(|v| finer[v] != 0 || labels[v] == 0)
            })
        })
        .cloned()
        .collect()
}

#[test]
fn block_systems_match_independent_enumeration_of_all_partitions() {
    for n in 3..=7 {
        let reflection = Permutation::new((0..n).map(|v| ((n - v) % n) as u32).collect()).unwrap();
        let swap = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
        for generators in [
            vec![cycle(n)],
            vec![cycle(n), reflection],
            vec![cycle(n), swap.clone()],
            vec![swap],
        ] {
            let expected = brute_minimal_blocks(n, &generators);
            let base: Vec<_> = (0..n as u32).rev().collect();
            let g = PermutationGroup::with_base(n, generators, &base).unwrap();
            assert_eq!(g.minimal_block_systems().unwrap(), expected, "degree {n}");
            assert_eq!(
                g.is_primitive().unwrap(),
                g.is_transitive() && expected.is_empty()
            );
        }
    }
}

#[test]
fn undersized_hosts_still_report_the_actual_automorphism_group() {
    use realization::native::{analyse, copies::Probe, graph::Graph as NativeGraph};
    let probe = Probe::new(&NativeGraph::complete(7)).unwrap();
    for n in 0..=6 {
        let host = NativeGraph::complete(n);
        let fast = realization::analyze_native(&probe, &host, SearchConfig::default()).unwrap();
        let legacy = analyse::analyse(&probe, &host, &analyse::AnalyseOpts::default());
        for result in [&fast.result, &legacy] {
            assert_eq!(result.ncopies, 0);
            assert_eq!(result.aut_size, (1..=n as u128).product::<u128>());
            assert_eq!(result.orbits_of_b, usize::from(n != 0));
            assert!(result.f0.is_none());
        }
    }
}

#[test]
fn lagrange_indices_remain_exact_beyond_u128() {
    let n = 36;
    let g = PermutationGroup::new(
        n,
        vec![cycle(n), Permutation::from_cycles(n, &[&[0, 1]]).unwrap()],
    )
    .unwrap();
    assert!(g.order().to_u128().is_none());
    let h = g.point_stabilizer(17).unwrap();
    assert!(h.order().to_u128().is_none());
    assert_eq!(g.index_of(&h).unwrap().unwrap().to_u128(), Some(36));
    let trivial = PermutationGroup::with_base(n, vec![], &[34, 0, 17]).unwrap();
    assert_eq!(g.index_of(&trivial).unwrap().unwrap(), g.order());
}
