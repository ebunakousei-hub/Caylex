//! Graph backtracking with extra vertices and composite constraints, against
//! exhaustive enumeration of all permutations.
use caylex::*;
use std::collections::HashSet;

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

fn symmetric(n: usize) -> PermutationGroup {
    let mut generators = vec![];
    if n > 1 {
        generators
            .push(Permutation::new((0..n as u32).map(|v| (v + 1) % n as u32).collect()).unwrap());
        let mut swap: Vec<u32> = (0..n as u32).collect();
        swap.swap(0, 1);
        generators.push(Permutation::new(swap).unwrap());
    }
    PermutationGroup::new(n, generators).unwrap()
}

/// A random composite object of the given depth on `n` points.
fn random_structure(n: usize, depth: usize, rng: &mut Rng) -> Structure {
    if depth == 0 || rng.below(5) == 0 {
        return if rng.below(6) == 0 {
            Structure::Constant(rng.below(3) as u64)
        } else {
            Structure::Point(rng.below(n) as u32)
        };
    }
    let len = rng.below(4);
    let items = (0..len)
        .map(|_| random_structure(n, depth - 1, rng))
        .collect();
    if rng.below(2) == 0 {
        Structure::Set(items)
    } else {
        Structure::Tuple(items)
    }
}

fn set(items: Vec<Structure>) -> Structure {
    Structure::Set(items)
}
fn tuple(items: Vec<Structure>) -> Structure {
    Structure::Tuple(items)
}
fn points(xs: &[u32]) -> Vec<Structure> {
    xs.iter().map(|&x| Structure::Point(x)).collect()
}

fn same_group(group: &PermutationGroup, expected: &HashSet<Permutation>, context: &str) {
    assert_eq!(
        group.order().to_u128(),
        Some(expected.len() as u128),
        "{context}"
    );
    for p in expected {
        assert!(group.contains(p).unwrap(), "{context}");
    }
    group.verify().unwrap();
}

#[test]
fn composite_stabilizers_and_transporters_match_enumeration() {
    let mut rng = Rng(0xE87A);
    for n in 1..=6 {
        let all = permutations(n);
        let sym = symmetric(n);
        for trial in 0..40 {
            let object = random_structure(n, 1 + trial % 3, &mut rng);
            // Ambient groups: Sym(n) and a random subgroup.
            let random =
                PermutationGroup::new(n, vec![rng.permutation(n), rng.permutation(n)]).unwrap();
            for ambient in [&sym, &random] {
                let members: Vec<&Permutation> = all
                    .iter()
                    .filter(|p| ambient.contains(p).unwrap())
                    .collect();
                let expected: HashSet<Permutation> = members
                    .iter()
                    .filter(|p| object.image(p) == object.normalized())
                    .map(|p| (*p).clone())
                    .collect();
                let result =
                    structure_stabilizer(ambient, &object, SearchConfig::default()).unwrap();
                same_group(&result.group, &expected, &format!("n={n} {object:?}"));
                // Transporter to a random image (must exist) and to a random
                // object (exists exactly when some member maps onto it).
                let g = members[rng.below(members.len())];
                let image = object.image(g);
                let found =
                    structure_transporter(ambient, &object, &image, SearchConfig::default())
                        .unwrap()
                        .permutation
                        .expect("an image is reachable");
                assert!(ambient.contains(&found).unwrap());
                assert_eq!(object.image(&found), image);
                let other = random_structure(n, 1 + trial % 3, &mut rng);
                let reachable = members
                    .iter()
                    .any(|p| object.image(p) == other.normalized());
                let answer =
                    structure_transporter(ambient, &object, &other, SearchConfig::default())
                        .unwrap()
                        .permutation;
                assert_eq!(answer.is_some(), reachable, "n={n} {object:?} -> {other:?}");
                if let Some(p) = answer {
                    assert_eq!(object.image(&p), other.normalized());
                }
            }
        }
    }
}

#[test]
fn sets_of_sets_and_coloured_hypergraphs() {
    // The Fano plane as a set of lines: its stabilizer in Sym(7) is PSL(3,2).
    let lines = [
        [0, 1, 3],
        [1, 2, 4],
        [2, 3, 5],
        [3, 4, 6],
        [4, 5, 0],
        [5, 6, 1],
        [6, 0, 2],
    ];
    let fano = set(lines.iter().map(|l| set(points(l))).collect());
    let result = structure_stabilizer(&symmetric(7), &fano, SearchConfig::default()).unwrap();
    assert_eq!(result.group.order().to_u128(), Some(168));
    result.group.verify().unwrap();
    // The same lines as a hypergraph with extra vertices given directly.
    let n = 7usize;
    let mut colors = vec![0u32; n];
    let mut arcs = vec![];
    for (i, line) in lines.iter().enumerate() {
        colors.push(1);
        for &x in line {
            arcs.push(((n + i) as u32, x, 0));
        }
    }
    let digraph =
        extra_vertex_digraph_stabilizer(&symmetric(7), &colors, &arcs, SearchConfig::default())
            .unwrap();
    assert_eq!(digraph.group.order().to_u128(), Some(168));
    // Two-level extra vertices: lines grouped into two coloured classes
    // (a "set of sets of sets" with colours as constants).
    let coloured = set(vec![
        tuple(vec![
            Structure::Constant(1),
            set(lines[..3].iter().map(|l| set(points(l))).collect()),
        ]),
        tuple(vec![
            Structure::Constant(2),
            set(lines[3..].iter().map(|l| set(points(l))).collect()),
        ]),
    ]);
    let all = permutations(7);
    let expected: HashSet<Permutation> = all
        .iter()
        .filter(|p| coloured.image(p) == coloured.normalized())
        .cloned()
        .collect();
    let result = structure_stabilizer(&symmetric(7), &coloured, SearchConfig::default()).unwrap();
    same_group(&result.group, &expected, "coloured Fano classes");
}

#[test]
fn extra_vertex_digraphs_match_enumeration() {
    let mut rng = Rng(0xD1E7);
    for n in 2..=6usize {
        let all = permutations(n);
        for trial in 0..20 {
            let extra = 1 + rng.below(4);
            let total = n + extra;
            let colors: Vec<u32> = (0..total)
                .map(|v| {
                    if v < n {
                        u32::from(trial % 4 == 0 && v == 0)
                    } else {
                        1 + rng.below(2) as u32
                    }
                })
                .collect();
            let mut arcs = vec![];
            for a in 0..total as u32 {
                for b in 0..total as u32 {
                    for color in 0..2 {
                        if rng.below(100) < 18 {
                            arcs.push((a, b, color));
                        }
                    }
                }
            }
            let digraph = ColoredDigraph::new(colors.clone(), &arcs).unwrap();
            // g extends iff some automorphism of the whole digraph restricts to g.
            let extensions = permutations(extra);
            let expected: HashSet<Permutation> = all
                .iter()
                .filter(|p| {
                    let mut images: Vec<u32> = p.images().to_vec();
                    images.extend(n as u32..total as u32);
                    // Search over extensions: the restriction of Aut to the
                    // points is a group, so test membership of some extension
                    // by brute force over the extra vertices.
                    extensions.iter().any(|q| {
                        let mut full = images.clone();
                        for (i, &w) in q.images().iter().enumerate() {
                            full[n + i] = n as u32 + w;
                        }
                        digraph
                            .is_automorphism(&Permutation::new(full).unwrap())
                            .unwrap()
                    })
                })
                .cloned()
                .collect();
            let result = extra_vertex_digraph_stabilizer(
                &symmetric(n),
                &colors,
                &arcs,
                SearchConfig::default(),
            )
            .unwrap();
            same_group(&result.group, &expected, &format!("n={n} trial={trial}"));
        }
    }
}

#[test]
fn a_nested_leaf_error_is_not_a_rejected_permutation() {
    struct Fallible;
    impl Refiner for Fallible {
        fn degree(&self) -> usize {
            1
        }
        fn refine(&self, _: &mut Partition, _: Side, _: &mut RefinementContext<'_>) -> bool {
            true
        }
        fn is_satisfied(&self, _: &Permutation) -> bool {
            false
        }
        fn try_is_satisfied(&self, _: &Permutation) -> Result<bool> {
            Err(Error::SearchLimit { nodes: 1, limit: 1 })
        }
    }
    let refiner = Fallible;
    let problem = SearchProblem::new(1).with_refiner(&refiner).unwrap();
    assert!(matches!(
        problem.transporter(SearchConfig::default()),
        Err(Error::SearchLimit { .. })
    ));
    assert!(matches!(
        problem.subgroup(SearchConfig::default()),
        Err(Error::SearchLimit { .. })
    ));
}

#[test]
fn digraph_transporters_can_relabel_extra_vertices_and_reject_wrong_arc_colours() {
    let left_colors = [0, 1, 2, 3, 3];
    let left_arcs = [(0, 3, 0), (0, 3, 1), (3, 4, 2), (4, 1, 3), (4, 4, 4)];
    let relabel = [1, 2, 0, 4, 3];
    let mut right_colors = [0; 5];
    for (v, &color) in left_colors.iter().enumerate() {
        right_colors[relabel[v] as usize] = color;
    }
    let mut right_arcs = left_arcs.map(|(a, b, c)| (relabel[a as usize], relabel[b as usize], c));
    let search = |arcs: &[(u32, u32, u32)]| {
        let refiner = ExtraVertexRefiner::digraph_transporter(
            3,
            (&left_colors, &left_arcs),
            (&right_colors, arcs),
        )
        .unwrap();
        SearchProblem::new(3)
            .with_refiner(&refiner)
            .unwrap()
            .transporter(SearchConfig::default())
            .unwrap()
            .permutation
    };
    assert_eq!(search(&right_arcs).unwrap().images(), &relabel[..3]);
    right_arcs[4].2 += 1;
    assert!(search(&right_arcs).is_none());
}

#[test]
fn composite_constraints_combine_with_other_refiners_and_canonical_forms() {
    let mut rng = Rng(0xC0AB);
    for n in 3..=6usize {
        let all = permutations(n);
        for _ in 0..10 {
            // Stabilizer of a graph AND a set system, inside a random group.
            let edges: Vec<(u32, u32)> = (0..n as u32)
                .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
                .filter(|_| rng.below(2) == 0)
                .collect();
            let graph = Graph::new(vec![0; n], &edges).unwrap();
            let object = set((0..3)
                .map(|_| set(points(&[rng.below(n) as u32, rng.below(n) as u32])))
                .collect());
            let extra = ExtraVertexRefiner::structure(n, &object).unwrap();
            let ambient = symmetric(n);
            let in_group = GroupRefiner::new(&ambient);
            let result = SearchProblem::new(n)
                .with_refiner(&in_group)
                .unwrap()
                .with_refiner(&graph)
                .unwrap()
                .with_refiner(&extra)
                .unwrap()
                .subgroup(SearchConfig::default())
                .unwrap();
            let expected: HashSet<Permutation> = all
                .iter()
                .filter(|p| {
                    graph.is_automorphism(p).unwrap() && object.image(p) == object.normalized()
                })
                .cloned()
                .collect();
            same_group(&result.group, &expected, "graph and set system");
            // Canonical images: equal codes exactly on one orbit.
            let g = rng.permutation(n);
            let moved = object.image(&g);
            let code = |s: &Structure| {
                canonical_in_group(
                    &ambient,
                    &ExtraVertexRefiner::structure(n, s).unwrap(),
                    SearchConfig::default(),
                )
                .unwrap()
                .canonical_code
            };
            assert_eq!(code(&object), code(&moved));
            let other = set((0..3)
                .map(|_| set(points(&[rng.below(n) as u32, rng.below(n) as u32])))
                .collect());
            let same_orbit = all.iter().any(|p| object.image(p) == other.normalized());
            assert_eq!(code(&object) == code(&other), same_orbit);
        }
    }
}
