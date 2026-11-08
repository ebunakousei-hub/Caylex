use caylex::*;

#[test]
fn large_regular_cyclic_search_has_a_short_reference_base() {
    let n = 300;
    let cycle = Permutation::from_cycles(n, &[&(0..n as u32).collect::<Vec<_>>()]).unwrap();
    let h = PermutationGroup::new(n, vec![cycle]).unwrap();
    let intersection = intersection(
        &h,
        &h,
        SearchConfig {
            depth_limit: 2,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(intersection.group.order().to_u128(), Some(300));
    assert_eq!(intersection.rbase.points.len(), 1);
    assert!(intersection.stats.nodes < 30);
    let holomorph = h.regular_cyclic_normalizer().unwrap().unwrap();
    assert_eq!(holomorph.order().to_u128(), Some(24_000));
    let normalizer = normalizer(
        &holomorph,
        &h,
        SearchConfig {
            depth_limit: 8,
            ..SearchConfig::default()
        },
    )
    .unwrap();
    assert_eq!(normalizer.group.order(), holomorph.order());
    assert!(normalizer.rbase.points.len() <= 8);
    normalizer.group.verify().unwrap();
}

#[test]
fn generators_fixing_the_root_must_still_extend_its_group() {
    let mut g =
        PermutationGroup::new(3, vec![Permutation::from_cycles(3, &[&[0, 1]]).unwrap()]).unwrap();
    assert_eq!(g.orbits(), vec![vec![0, 1], vec![2]]);
    g.adjoin_generator(Permutation::from_cycles(3, &[&[1, 2]]).unwrap())
        .unwrap();
    assert_eq!(g.order().to_u128(), Some(6));
    assert_eq!(g.orbits(), vec![vec![0, 1, 2]]);
    assert!(g.is_transitive());
    g.verify().unwrap();
    assert!(!PermutationGroup::new(0, vec![]).unwrap().is_transitive());
}

#[test]
fn normalizer_constraints_match_the_definition_across_sibling_branches() {
    let cycle = Permutation::from_cycles(6, &[&[0, 1, 2, 3, 4, 5]]).unwrap();
    let symmetric = PermutationGroup::new(
        6,
        vec![
            cycle.clone(),
            Permutation::from_cycles(6, &[&[0, 1]]).unwrap(),
        ],
    )
    .unwrap();
    let q = Permutation::new(vec![4, 1, 5, 2, 0, 3]).unwrap();
    let reflection = Permutation::new(vec![0, 5, 4, 3, 2, 1]).unwrap();
    let conjugate = |p: &Permutation| q.inverse().compose(p).unwrap().compose(&q).unwrap();
    for generators in [vec![conjugate(&cycle)], vec![cycle.clone(), reflection]] {
        let h = PermutationGroup::new(6, generators).unwrap();
        let answer = normalizer(&symmetric, &h, SearchConfig::default()).unwrap();
        fn enumerate(v: &mut [u32], i: usize, h: &PermutationGroup, answer: &PermutationGroup) {
            if i == v.len() {
                let p = Permutation::new(v.to_vec()).unwrap();
                let expected = h.generators().all(|g| {
                    h.contains(&p.inverse().compose(g).unwrap().compose(&p).unwrap())
                        .unwrap()
                });
                assert_eq!(answer.contains(&p).unwrap(), expected);
                return;
            }
            for j in i..v.len() {
                v.swap(i, j);
                enumerate(v, i + 1, h, answer);
                v.swap(i, j);
            }
        }
        enumerate(&mut [0, 1, 2, 3, 4, 5], 0, &h, &answer.group);
    }
}

#[test]
fn coloured_directed_transporters_compose_with_group_constraints() {
    let edges = vec![(0, 0, 9), (0, 1, 3), (1, 2, 4), (2, 3, 3), (3, 0, 4)];
    let left = ColoredDigraph::new(vec![0; 4], &edges).unwrap();
    let q = Permutation::new(vec![2, 0, 3, 1]).unwrap();
    let mapped: Vec<_> = edges
        .iter()
        .map(|&(a, b, c)| (q.images()[a as usize], q.images()[b as usize], c))
        .collect();
    let right = ColoredDigraph::new(vec![0; 4], &mapped).unwrap();
    let transporter = ColoredDigraphTransporter::new(&left, &right).unwrap();
    let found = left
        .isomorphism_to(&right, SearchConfig::default())
        .unwrap()
        .unwrap();
    assert!(transporter.is_satisfied(&found));
    let group = PermutationGroup::new(4, vec![q]).unwrap();
    let in_group = GroupRefiner::new(&group);
    let answer = SearchProblem::new(4)
        .with_refiner(&in_group)
        .unwrap()
        .with_refiner(&transporter)
        .unwrap()
        .transporter(SearchConfig::default())
        .unwrap()
        .permutation
        .unwrap();
    assert!(group.contains(&answer).unwrap() && transporter.is_satisfied(&answer));
    let wrong = ColoredDigraph::new(vec![0; 4], &[(0, 0, 8)]).unwrap();
    assert!(
        left.isomorphism_to(&wrong, SearchConfig::default())
            .unwrap()
            .is_none()
    );
}
