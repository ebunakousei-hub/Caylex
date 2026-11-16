use caylex::*;
use std::collections::{HashSet, VecDeque};
fn perms(n: usize) -> Vec<Permutation> {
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
fn closure(n: usize, generators: &[Permutation]) -> HashSet<Permutation> {
    let id = Permutation::identity(n).unwrap();
    let mut found = HashSet::from([id.clone()]);
    let mut queue = VecDeque::from([id]);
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
fn check(group: &PermutationGroup, all: &[Permutation], expected: &HashSet<Permutation>) {
    assert_eq!(group.order().to_u128(), Some(expected.len() as u128));
    for p in all {
        assert_eq!(group.contains(p).unwrap(), expected.contains(p));
    }
    group.verify().unwrap();
}
#[test]
fn composed_group_constraints_match_independent_enumeration() {
    let n = 5;
    let all = perms(n);
    let cycle = Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4]]).unwrap();
    let swap = Permutation::from_cycles(n, &[&[0, 1]]).unwrap();
    let examples = vec![
        vec![],
        vec![cycle.clone()],
        vec![swap.clone()],
        vec![cycle.clone(), swap],
        vec![
            Permutation::from_cycles(n, &[&[0, 1], &[2, 3]]).unwrap(),
            Permutation::from_cycles(n, &[&[0, 2], &[1, 3]]).unwrap(),
        ],
    ];
    for input_g in &examples {
        for input_h in &examples {
            let g = PermutationGroup::new(n, input_g.clone()).unwrap();
            let h = PermutationGroup::new(n, input_h.clone()).unwrap();
            let elements = closure(n, input_g);
            let h_elements = closure(n, input_h);
            let common: HashSet<_> = elements.intersection(&h_elements).cloned().collect();
            let result = intersection(&g, &h, SearchConfig::default()).unwrap();
            check(&result.group, &all, &common);
            // Exactly one of: a searched result with its single BSGS
            // construction, or a containment proved without any search.
            assert_eq!(result.stats.group_rebuilds + result.stats.early_exits, 1);
            let center: HashSet<_> = elements
                .iter()
                .filter(|p| {
                    input_h
                        .iter()
                        .all(|q| p.compose(q).unwrap() == q.compose(p).unwrap())
                })
                .cloned()
                .collect();
            check(
                &centralizer(&g, &h, SearchConfig::default()).unwrap().group,
                &all,
                &center,
            );
            let normal: HashSet<_> = elements
                .iter()
                .filter(|p| {
                    input_h.iter().all(|q| {
                        h_elements.contains(&p.inverse().compose(q).unwrap().compose(p).unwrap())
                    })
                })
                .cloned()
                .collect();
            check(
                &normalizer(&g, &h, SearchConfig::default()).unwrap().group,
                &all,
                &normal,
            );
        }
    }
}
#[test]
fn set_tuple_stabilizers_and_transporters_are_exact() {
    let n = 5;
    let all = perms(n);
    for gens in [
        vec![Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4]]).unwrap()],
        vec![
            Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4]]).unwrap(),
            Permutation::from_cycles(n, &[&[0, 1]]).unwrap(),
        ],
    ] {
        let g = PermutationGroup::new(n, gens.clone()).unwrap();
        let elements = closure(n, &gens);
        for set in [vec![], vec![0], vec![0, 2], vec![0, 1, 2, 3, 4]] {
            let expected: HashSet<_> = elements
                .iter()
                .filter(|p| set.iter().all(|&x| set.contains(&p.images()[x as usize])))
                .cloned()
                .collect();
            check(
                &set_stabilizer(&g, &set, SearchConfig::default())
                    .unwrap()
                    .group,
                &all,
                &expected,
            );
        }
        for (left, right) in [
            (vec![0, 2], vec![1, 3]),
            (vec![], vec![]),
            (vec![0], vec![1, 2]),
        ] {
            let predicate = |p: &Permutation| {
                left.len() == right.len()
                    && left
                        .iter()
                        .all(|&x| right.contains(&p.images()[x as usize]))
            };
            let result = set_transporter(&g, &left, &right, SearchConfig::default()).unwrap();
            assert_eq!(result.permutation.is_some(), elements.iter().any(predicate));
            if let Some(p) = result.permutation {
                assert!(elements.contains(&p) && predicate(&p));
            }
        }
        for (left, right) in [
            (vec![0, 2], vec![1, 3]),
            (vec![0, 0], vec![1, 2]),
            (vec![0, 0], vec![2, 2]),
            (vec![], vec![]),
        ] {
            let predicate = |p: &Permutation| {
                left.len() == right.len()
                    && left
                        .iter()
                        .zip(&right)
                        .all(|(&x, &y)| p.images()[x as usize] == y)
            };
            let result = tuple_transporter(&g, &left, &right, SearchConfig::default()).unwrap();
            assert_eq!(result.permutation.is_some(), elements.iter().any(predicate));
            if let Some(p) = result.permutation {
                assert!(elements.contains(&p) && predicate(&p));
            }
        }
        let fixed: HashSet<_> = elements
            .iter()
            .filter(|p| p.images()[0] == 0 && p.images()[2] == 2)
            .cloned()
            .collect();
        check(
            &tuple_stabilizer(&g, &[0, 2, 0], SearchConfig::default())
                .unwrap()
                .group,
            &all,
            &fixed,
        );
    }
}
#[test]
fn graph_and_group_membership_and_set_constraints_compose() {
    let n = 6;
    let graph = Graph::new(
        vec![0; n],
        &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
    )
    .unwrap();
    let g = PermutationGroup::new(
        n,
        vec![Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4, 5]]).unwrap()],
    )
    .unwrap();
    let membership = GroupRefiner::new(&g);
    let set = SetRefiner::stabilizer(n, &[0, 3]).unwrap();
    let result = SearchProblem::new(n)
        .with_refiner(&membership)
        .unwrap()
        .with_refiner(&graph)
        .unwrap()
        .with_refiner(&set)
        .unwrap()
        .subgroup(SearchConfig::default())
        .unwrap();
    assert_eq!(result.group.order().to_u128(), Some(2));
    assert_eq!(result.stats.group_rebuilds, 1);
    let q = Permutation::from_cycles(n, &[&[0, 1, 2, 3, 4, 5]]).unwrap();
    let mut edges = vec![];
    for v in 0..n as u32 {
        for &w in graph.neighbors(v).unwrap() {
            if v < w {
                edges.push((q.images()[v as usize], q.images()[w as usize]));
            }
        }
    }
    let other = Graph::new(vec![0; n], &edges).unwrap();
    let pair = GraphTransporter::new(&graph, &other).unwrap();
    let result = SearchProblem::new(n)
        .with_refiner(&membership)
        .unwrap()
        .with_refiner(&pair)
        .unwrap()
        .transporter(SearchConfig::default())
        .unwrap();
    assert!(result.permutation.is_some());
    assert_eq!(result.stats.group_rebuilds, 0);
}
#[test]
fn directed_edge_colors_and_loops_match_all_permutations() {
    let n = 5;
    let all = perms(n);
    for seed in 0..30u32 {
        let mut edges = vec![];
        for a in 0..n as u32 {
            for b in 0..n as u32 {
                if (a * 17 + b * 7 + seed * 11) % 5 < 2 {
                    edges.push((a, b, (a + b + seed) % 2));
                }
            }
        }
        let colors: Vec<_> = (0..n as u32).map(|v| (v + seed) % 2).collect();
        let graph = ColoredDigraph::new(colors.clone(), &edges).unwrap();
        let expected: HashSet<_> = all
            .iter()
            .filter(|p| graph.is_automorphism(p).unwrap())
            .cloned()
            .collect();
        let result = graph.analyze(SearchConfig::default()).unwrap();
        check(&result.automorphisms, &all, &expected);
        let q = &all[(seed as usize * 13) % all.len()];
        let mut relabeled_colors = vec![0; n];
        for v in 0..n {
            relabeled_colors[q.images()[v] as usize] = colors[v];
        }
        let relabeled_edges: Vec<_> = edges
            .iter()
            .map(|&(a, b, c)| (q.images()[a as usize], q.images()[b as usize], c))
            .collect();
        let other = ColoredDigraph::new(relabeled_colors, &relabeled_edges).unwrap();
        assert_eq!(
            result.canonical_code,
            other
                .analyze(SearchConfig::default())
                .unwrap()
                .canonical_code
        );
        let unpruned = graph
            .analyze(SearchConfig {
                trace_pruning: false,
                orbit_pruning: false,
                ..SearchConfig::default()
            })
            .unwrap();
        assert_eq!(result.canonical_code, unpruned.canonical_code);
        assert_eq!(result.automorphisms.order(), unpruned.automorphisms.order());
    }
}

#[test]
fn transporter_constraints_cannot_be_misreported_as_subgroups() {
    let set = SetRefiner::new(4, &[0], &[1]).unwrap();
    assert!(matches!(
        SearchProblem::new(4)
            .with_refiner(&set)
            .unwrap()
            .subgroup(SearchConfig::default()),
        Err(Error::InvalidConstraint(_))
    ));
    let tuple = TupleRefiner::new(4, &[0, 1], &[1, 0]).unwrap();
    assert!(
        SearchProblem::new(4)
            .with_refiner(&tuple)
            .unwrap()
            .subgroup(SearchConfig::default())
            .is_err()
    );
    assert!(SetRefiner::stabilizer(4, &[0, 0]).is_err());
    assert!(TupleRefiner::stabilizer(4, &[4]).is_err());
}
