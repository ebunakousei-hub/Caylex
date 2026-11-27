//! Conjugacy classes, `Aut(G)` and group isomorphism against group theory:
//! symmetric, alternating, cyclic, dihedral, elementary abelian and
//! quaternion groups, `M11`, `M12`, and `PSL(2, 7) ≅ GL(3, 2)` in different
//! actions; non-isomorphic groups of equal order; every returned map is
//! checked to be a homomorphism on random elements.
use caylex_bsgs::PermutationGroup;
use caylex_core::GroupOrder;
use caylex_permutation::Permutation;
use caylex_search::{
    AutomorphismMethod, AutomorphismOptions, automorphism_group, conjugacy_classes,
    conjugating_element, isomorphism,
};

fn options() -> AutomorphismOptions {
    AutomorphismOptions::default()
}
fn perm(images: Vec<u32>) -> Permutation {
    Permutation::new(images).unwrap()
}
/// From 1-based cycles.
fn cycles(n: usize, cycles: &[&[u32]]) -> Permutation {
    let zero: Vec<Vec<u32>> = cycles
        .iter()
        .map(|c| c.iter().map(|&x| x - 1).collect())
        .collect();
    let refs: Vec<&[u32]> = zero.iter().map(Vec::as_slice).collect();
    Permutation::from_cycles(n, &refs).unwrap()
}
fn group(n: usize, generators: Vec<Permutation>) -> PermutationGroup {
    PermutationGroup::new(n, generators).unwrap()
}
fn symmetric(n: usize) -> PermutationGroup {
    let mut c: Vec<u32> = (1..n as u32).collect();
    c.push(0);
    let mut t: Vec<u32> = (0..n as u32).collect();
    t.swap(0, 1);
    group(n, vec![perm(c), perm(t)])
}
fn alternating(n: usize) -> PermutationGroup {
    let three = perm([1, 2, 0].into_iter().chain(3..n as u32).collect());
    let long = if n % 2 == 1 {
        perm((1..n as u32).chain([0]).collect())
    } else {
        perm([0].into_iter().chain(2..n as u32).chain([1]).collect())
    };
    group(n, vec![three, long])
}
fn cyclic(n: usize) -> PermutationGroup {
    group(n, vec![perm((1..n as u32).chain([0]).collect())])
}
fn dihedral(n: usize) -> PermutationGroup {
    let reflection = perm((0..n as u32).map(|x| (n as u32 - x) % n as u32).collect());
    group(
        n,
        vec![perm((1..n as u32).chain([0]).collect()), reflection],
    )
}
/// `C2^k` acting on `2k` points by disjoint transpositions.
fn elementary_abelian(k: usize) -> PermutationGroup {
    group(
        2 * k,
        (0..k)
            .map(|i| {
                let mut p: Vec<u32> = (0..2 * k as u32).collect();
                p.swap(2 * i, 2 * i + 1);
                perm(p)
            })
            .collect(),
    )
}
/// `Q8` in its regular action: elements `±1, ±i, ±j, ±k` as `0..8`.
fn quaternion() -> PermutationGroup {
    // Element (s, u): sign s ∈ {0, 1}, unit u ∈ {1, i, j, k} = 0..4.
    let mul = |(s, u): (u32, u32), (t, v): (u32, u32)| -> (u32, u32) {
        let table = [
            [(0, 0), (0, 1), (0, 2), (0, 3)],
            [(0, 1), (1, 0), (0, 3), (1, 2)],
            [(0, 2), (1, 3), (1, 0), (0, 1)],
            [(0, 3), (0, 2), (1, 1), (1, 0)],
        ];
        let (r, w) = table[u as usize][v as usize];
        ((s + t + r) % 2, w)
    };
    let code = |(s, u): (u32, u32)| s * 4 + u;
    let right = |g: (u32, u32)| perm((0..8).map(|x| code(mul((x / 4, x % 4), g))).collect());
    group(8, vec![right((0, 1)), right((0, 2))])
}
fn mathieu11() -> PermutationGroup {
    group(
        11,
        vec![
            cycles(11, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
            cycles(11, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
        ],
    )
}
fn mathieu12() -> PermutationGroup {
    group(
        12,
        vec![
            cycles(12, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
            cycles(12, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
            cycles(
                12,
                &[&[1, 12], &[2, 11], &[3, 6], &[4, 8], &[5, 9], &[7, 10]],
            ),
        ],
    )
}
/// `GL(3, 2)` on the 7 non-zero vectors of `F2^3` (vector `v` is point `v-1`).
fn gl32() -> PermutationGroup {
    let act = |m: [[u32; 3]; 3]| {
        perm(
            (1..8u32)
                .map(|v| {
                    let bits = [v & 1, v >> 1 & 1, v >> 2 & 1];
                    let w: u32 = (0..3)
                        .map(|r| ((0..3).map(|c| m[r][c] * bits[c]).sum::<u32>() % 2) << r)
                        .sum();
                    w - 1
                })
                .collect(),
        )
    };
    group(
        7,
        vec![
            act([[1, 1, 0], [0, 1, 0], [0, 0, 1]]),
            act([[0, 0, 1], [1, 0, 0], [0, 1, 0]]),
        ],
    )
}
/// `PSL(2, 7)` on the projective line `F7 ∪ {∞}` (`∞` is point 7).
fn psl27() -> PermutationGroup {
    let inf = 7u32;
    let mobius = |f: &dyn Fn(u32) -> u32| perm((0..8).map(f).collect());
    let inverse = |x: u32| (1..7).find(|y| x * y % 7 == 1).unwrap();
    group(
        8,
        vec![
            mobius(&|x| if x == inf { inf } else { (x + 1) % 7 }),
            mobius(&|x| {
                if x == inf {
                    0
                } else if x == 0 {
                    inf
                } else {
                    (7 - inverse(x)) % 7
                }
            }),
        ],
    )
}
struct Rng(u64);
impl Rng {
    fn element(&mut self, g: &PermutationGroup) -> Permutation {
        // A random word in the generators.
        let generators: Vec<&Permutation> = g.generators().collect();
        let mut x = Permutation::identity(g.degree()).unwrap();
        for _ in 0..30 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            x = x
                .compose(generators[(self.0 >> 33) as usize % generators.len()])
                .unwrap();
        }
        x
    }
}
fn order(n: u128) -> GroupOrder {
    GroupOrder::from_u128(n)
}

#[test]
fn class_counts_match_known_values() {
    // k(S_n) is the number of partitions of n; k(M11) = 10; k(M12) = 15.
    for (n, k) in [(3, 3), (4, 5), (5, 7), (6, 11), (8, 22), (10, 42)] {
        assert_eq!(
            conjugacy_classes(&symmetric(n), &options()).unwrap().len(),
            k,
            "k(S{n})"
        );
    }
    assert_eq!(
        conjugacy_classes(&mathieu11(), &options()).unwrap().len(),
        10
    );
    assert_eq!(
        conjugacy_classes(&mathieu12(), &options()).unwrap().len(),
        15
    );
    assert_eq!(
        conjugacy_classes(&cyclic(30), &options()).unwrap().len(),
        30
    );
    let x = cycles(6, &[&[1, 2, 3], &[4, 5]]);
    let y = cycles(6, &[&[2, 6], &[1, 4, 3]]);
    let c = conjugating_element(&symmetric(6), &x, &y, Default::default())
        .unwrap()
        .unwrap();
    assert_eq!(c.inverse().compose(&x).unwrap().compose(&c).unwrap(), y);
    // Conjugate in S6 but not in A6? (3-cycles are conjugate in A6.)
    assert!(
        conjugating_element(
            &alternating(6),
            &cycles(6, &[&[1, 2, 3]]),
            &cycles(6, &[&[1, 3, 2]]),
            Default::default()
        )
        .unwrap()
        .is_some()
    );
}

#[test]
fn automorphism_orders_match_group_theory() {
    let factorial = |n: u128| (1..=n).product::<u128>();
    let cases: Vec<(&str, PermutationGroup, u128, u128)> = vec![
        ("S3", symmetric(3), 6, 1),
        ("S4", symmetric(4), 24, 1),
        ("S5", symmetric(5), 120, 1),
        ("S6", symmetric(6), 1440, 2),
        ("S7", symmetric(7), 5040, 1),
        ("S12", symmetric(12), factorial(12), 1),
        ("A4", alternating(4), 24, 2),
        ("A5", alternating(5), 120, 2),
        ("A6", alternating(6), 1440, 4),
        ("A7", alternating(7), 5040, 2),
        ("C12", cyclic(12), 4, 4),
        ("C30", cyclic(30), 8, 8),
        ("D4", dihedral(4), 8, 2),
        ("D5", dihedral(5), 20, 2),
        ("D6", dihedral(6), 12, 2),
        ("C2^4", elementary_abelian(4), 20160, 20160),
        ("C2^5", elementary_abelian(5), 9_999_360, 9_999_360),
        ("Q8", quaternion(), 24, 6),
        ("M11", mathieu11(), 7920, 1),
        ("M12", mathieu12(), 190_080, 2),
        ("GL(3,2)", gl32(), 336, 2),
    ];
    let mut rng = Rng(1);
    for (name, g, aut, out) in cases {
        let a = automorphism_group(&g, &options()).unwrap();
        assert_eq!(a.order(), order(aut), "|Aut({name})|");
        assert_eq!(a.outer_order(), order(out), "|Out({name})|");
        // Every generator is an automorphism on random elements, and maps
        // the group into itself.
        for generator in a.group().generators() {
            for _ in 0..3 {
                let (x, y) = (rng.element(&g), rng.element(&g));
                let fx = a.apply(generator, &x).unwrap().unwrap();
                let fy = a.apply(generator, &y).unwrap().unwrap();
                let fxy = a
                    .apply(generator, &x.compose(&y).unwrap())
                    .unwrap()
                    .unwrap();
                assert_eq!(fx.compose(&fy).unwrap(), fxy, "{name}");
                assert!(g.contains(&fx).unwrap());
            }
        }
    }
}

#[test]
fn isomorphisms_between_actions() {
    let mut rng = Rng(2);
    // PSL(2,7) on 8 points and GL(3,2) on 7 points.
    let (g, h) = (psl27(), gl32());
    assert_eq!(g.order(), h.order());
    let phi = isomorphism(&g, &h, &options())
        .unwrap()
        .expect("PSL(2,7) ≅ GL(3,2)");
    for _ in 0..10 {
        let (x, y) = (rng.element(&g), rng.element(&g));
        let (fx, fy) = (
            phi.apply(&x).unwrap().unwrap(),
            phi.apply(&y).unwrap().unwrap(),
        );
        assert_eq!(
            fx.compose(&fy).unwrap(),
            phi.apply(&x.compose(&y).unwrap()).unwrap().unwrap()
        );
        assert!(h.contains(&fx).unwrap());
    }
    // S5 and A5 on 5 points and on the 10 two-subsets.
    let s5 = symmetric(5);
    let pairs: Vec<(u32, u32)> = (0..5)
        .flat_map(|a| (a + 1..5).map(move |b| (a, b)))
        .collect();
    let on_pairs = |p: &Permutation| {
        perm(
            pairs
                .iter()
                .map(|&(a, b)| {
                    let (x, y) = (p.images()[a as usize], p.images()[b as usize]);
                    pairs
                        .iter()
                        .position(|&q| q == (x.min(y), x.max(y)))
                        .unwrap() as u32
                })
                .collect(),
        )
    };
    let s5_pairs = group(10, s5.generators().map(on_pairs).collect());
    assert!(isomorphism(&s5, &s5_pairs, &options()).unwrap().is_some());
    let a5 = alternating(5);
    let a5_pairs = group(10, a5.generators().map(on_pairs).collect());
    assert!(isomorphism(&a5_pairs, &a5, &options()).unwrap().is_some());
    // M12 and its image under a relabelling of points.
    let m12 = mathieu12();
    let sigma = rng.element(&symmetric(12));
    let relabelled = group(
        12,
        m12.generators()
            .map(|p| sigma.inverse().compose(p).unwrap().compose(&sigma).unwrap())
            .collect(),
    );
    assert!(
        isomorphism(&m12, &relabelled, &options())
            .unwrap()
            .is_some()
    );
}

#[test]
fn non_isomorphic_groups_of_equal_order() {
    // Order 8: C8, C4 × C2, D4, Q8, C2^3.
    let c4c2 = group(
        6,
        vec![perm(vec![1, 2, 3, 0, 4, 5]), perm(vec![0, 1, 2, 3, 5, 4])],
    );
    let eight = [
        cyclic(8),
        c4c2,
        dihedral(4),
        quaternion(),
        elementary_abelian(3),
    ];
    for i in 0..eight.len() {
        for j in 0..eight.len() {
            let iso = isomorphism(&eight[i], &eight[j], &options()).unwrap();
            assert_eq!(iso.is_some(), i == j, "groups {i} and {j}");
        }
    }
    // Order 24: S4 and SL(2,3) (= Q8 ⋊ C3), and C2 × A4.
    let sl23 = {
        // SL(2,3) acting on the 8 non-zero vectors of F3^2.
        let vectors: Vec<(u32, u32)> = (0..3)
            .flat_map(|a| (0..3).map(move |b| (a, b)))
            .filter(|&v| v != (0, 0))
            .collect();
        let act = |m: [[u32; 2]; 2]| {
            perm(
                vectors
                    .iter()
                    .map(|&(a, b)| {
                        let w = (
                            (m[0][0] * a + m[0][1] * b) % 3,
                            (m[1][0] * a + m[1][1] * b) % 3,
                        );
                        vectors.iter().position(|&v| v == w).unwrap() as u32
                    })
                    .collect(),
            )
        };
        group(8, vec![act([[1, 1], [0, 1]]), act([[1, 0], [1, 1]])])
    };
    assert_eq!(sl23.order(), order(24));
    let a4c2 = {
        let a4 = alternating(4);
        let mut gens: Vec<Permutation> = a4
            .generators()
            .map(|p| perm(p.images().iter().copied().chain([4, 5]).collect()))
            .collect();
        gens.push(perm(vec![0, 1, 2, 3, 5, 4]));
        group(6, gens)
    };
    let s4 = symmetric(4);
    assert!(isomorphism(&s4, &sl23, &options()).unwrap().is_none());
    assert!(isomorphism(&s4, &a4c2, &options()).unwrap().is_none());
    assert!(isomorphism(&sl23, &a4c2, &options()).unwrap().is_none());
    assert_eq!(
        automorphism_group(&sl23, &options()).unwrap().order(),
        order(24)
    );
}

/// The tuple search against the partition backtrack on `Y × Y` (both
/// forced): equal `|Aut|` and `|Out|` on every group, including
/// those with large `Out` (`C2^k`, `Q8`), and the same isomorphism answers.
#[test]
fn tuple_search_agrees_with_partition_backtrack() {
    let tuple = options().with_method(AutomorphismMethod::TupleSearch);
    let partition = options().with_method(AutomorphismMethod::PartitionBacktrack);
    let c2c8 = group(
        10,
        vec![
            perm(vec![1, 0, 2, 3, 4, 5, 6, 7, 8, 9]),
            perm(vec![0, 1, 3, 4, 5, 6, 7, 8, 9, 2]),
        ],
    );
    let groups = [
        symmetric(5),
        symmetric(6),
        alternating(6),
        cyclic(30),
        dihedral(6),
        elementary_abelian(4),
        elementary_abelian(6),
        quaternion(),
        mathieu11(),
        gl32(),
        c2c8,
    ];
    let mut rng = Rng(4);
    for g in &groups {
        let (a, b) = (
            automorphism_group(g, &partition).unwrap(),
            automorphism_group(g, &tuple).unwrap(),
        );
        assert_eq!(a.order(), b.order(), "|G| = {}", g.order());
        assert_eq!(a.outer_order(), b.outer_order());
        for generator in b.group().generators() {
            let (x, y) = (rng.element(g), rng.element(g));
            let fxy = b
                .apply(generator, &x.compose(&y).unwrap())
                .unwrap()
                .unwrap();
            let (fx, fy) = (
                b.apply(generator, &x).unwrap().unwrap(),
                b.apply(generator, &y).unwrap().unwrap(),
            );
            assert_eq!(fx.compose(&fy).unwrap(), fxy);
        }
    }
    assert!(isomorphism(&psl27(), &gl32(), &tuple).unwrap().is_some());
    assert!(
        isomorphism(&dihedral(4), &quaternion(), &tuple)
            .unwrap()
            .is_none()
    );
    // C2^8: |GL(8, 2)| = 5348063769211699200, by the tuple search.
    assert_eq!(
        automorphism_group(&elementary_abelian(8), &tuple)
            .unwrap()
            .order()
            .to_string(),
        "5348063769211699200"
    );
}

/// Classes by enumeration (small groups) agree with random search.
#[test]
fn enumerated_and_random_classes_agree() {
    let random = options().with_max_class_enumeration(0);
    for g in [
        symmetric(6),
        mathieu11(),
        quaternion(),
        elementary_abelian(5),
        dihedral(10),
    ] {
        let (a, b) = (
            conjugacy_classes(&g, &options()).unwrap(),
            conjugacy_classes(&g, &random).unwrap(),
        );
        let key = |c: &caylex_search::ConjugacyClass| (c.element_order.clone(), c.size.clone());
        let mut ka: Vec<_> = a.iter().map(key).collect();
        let mut kb: Vec<_> = b.iter().map(key).collect();
        ka.sort();
        kb.sort();
        assert_eq!(ka, kb);
    }
}
