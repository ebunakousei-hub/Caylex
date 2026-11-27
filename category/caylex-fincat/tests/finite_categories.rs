//! Phase 1b acceptance (category/docs/architecture.md §5): on posets,
//! preorders, monoids, groups and groupoids, the canonical forms count the
//! isomorphism classes (OEIS), `|Aut(C)|` agrees with a brute force or with
//! group theory, isomorphisms are certified, and skeleton forms decide
//! equivalence.
use caylex_cset::Budget;
use caylex_fincat::{Error, FinCatData, FunctorMap, ValidatedFinCat};
use std::collections::HashSet;

fn budget() -> Budget {
    Budget::default()
}

/// Every reflexive and transitive relation on `0..n` (antisymmetric too if
/// `partial`), as a bit matrix `r[a * n + b]`.
fn preorders(n: usize, partial: bool) -> Vec<Vec<bool>> {
    let pairs: Vec<(usize, usize)> = (0..n)
        .flat_map(|a| (0..n).filter(move |&b| b != a).map(move |b| (a, b)))
        .collect();
    let mut out = vec![];
    for mask in 0u64..1 << pairs.len() {
        let mut r = vec![false; n * n];
        for a in 0..n {
            r[a * n + a] = true;
        }
        for (i, &(a, b)) in pairs.iter().enumerate() {
            r[a * n + b] = mask >> i & 1 == 1;
        }
        let transitive = (0..n).all(|a| {
            (0..n).all(|b| !r[a * n + b] || (0..n).all(|c| !r[b * n + c] || r[a * n + c]))
        });
        let antisymmetric =
            (0..n).all(|a| (0..n).all(|b| a == b || !(r[a * n + b] && r[b * n + a])));
        if transitive && (!partial || antisymmetric) {
            out.push(r);
        }
    }
    out
}
fn preorder_category(n: usize, r: &[bool]) -> ValidatedFinCat {
    ValidatedFinCat::preorder(n, |a, b| r[a as usize * n + b as usize]).unwrap()
}

/// `|Aut(C)|` by brute force: every bijection of objects, extended by every
/// bijection of each hom-set onto the corresponding one, checked by
/// definition.
fn brute_force_automorphisms(c: &ValidatedFinCat) -> u128 {
    let (o, m) = (c.object_count(), c.morphism_count());
    let mut count = 0;
    for sigma in permutations(o) {
        // Assign morphisms one by one to an unused morphism with the image
        // endpoints.
        let mut tau = vec![u32::MAX; m];
        let mut used = vec![false; m];
        fn extend(
            c: &ValidatedFinCat,
            sigma: &[u32],
            tau: &mut Vec<u32>,
            used: &mut Vec<bool>,
            f: usize,
            count: &mut u128,
        ) {
            if f == tau.len() {
                let map = FunctorMap {
                    objects: sigma.to_vec(),
                    morphisms: tau.clone(),
                };
                *count += u128::from(map.is_isomorphism(c, c));
                return;
            }
            let (dom, cod) = (
                sigma[c.dom(f as u32) as usize],
                sigma[c.cod(f as u32) as usize],
            );
            for &g in c.leaving(dom) {
                if c.cod(g) == cod && !used[g as usize] {
                    used[g as usize] = true;
                    tau[f] = g;
                    extend(c, sigma, tau, used, f + 1, count);
                    used[g as usize] = false;
                }
            }
        }
        extend(c, &sigma, &mut tau, &mut used, 0, &mut count);
    }
    count
}
fn permutations(n: usize) -> Vec<Vec<u32>> {
    let mut all = vec![vec![]];
    for _ in 0..n {
        all = all
            .into_iter()
            .flat_map(|p: Vec<u32>| {
                (0..n as u32)
                    .filter(|x| !p.contains(x))
                    .map(|x| {
                        let mut q = p.clone();
                        q.push(x);
                        q
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
    }
    all
}

/// Posets: OEIS A000112 (1, 2, 5, 16, 63), with |Aut| by brute force.
#[test]
fn posets_match_a000112() {
    let known = [1, 2, 5, 16, 63];
    let largest = if cfg!(debug_assertions) { 4 } else { 5 };
    for n in 1..=largest {
        let mut forms = HashSet::new();
        for r in preorders(n, true) {
            let c = preorder_category(n, &r);
            let analysis = c.analyze(&budget()).unwrap();
            if n <= 4 {
                assert_eq!(
                    analysis.automorphisms.order().to_u128(),
                    Some(brute_force_automorphisms(&c))
                );
            }
            forms.insert(analysis.canonical_form);
        }
        assert_eq!(forms.len(), known[n - 1], "n = {n}");
    }
}

/// Preorders: up to isomorphism OEIS A001930 (1, 3, 9, 33); up to
/// equivalence, a preorder is its poset of classes, and every poset on at
/// most `n` points occurs, so there are 1, 3, 8, 24 classes (partial sums
/// of A000112).
#[test]
fn preorders_count_isomorphism_and_equivalence_classes() {
    let isomorphism = [1, 3, 9, 33];
    let equivalence = [1, 3, 8, 24];
    for n in 1..=4 {
        let (mut forms, mut skeletons) = (HashSet::new(), HashSet::new());
        for r in preorders(n, false) {
            let c = preorder_category(n, &r);
            forms.insert(c.analyze(&budget()).unwrap().canonical_form);
            let skeleton = c.skeleton().unwrap();
            // The skeleton of a preorder is a poset: no two objects isomorphic.
            assert_eq!(
                skeleton.category.skeleton().unwrap().representatives.len(),
                skeleton.representatives.len()
            );
            skeletons.insert(c.skeleton_canonical_form(&budget()).unwrap());
        }
        assert_eq!(forms.len(), isomorphism[n - 1], "isomorphism, n = {n}");
        assert_eq!(skeletons.len(), equivalence[n - 1], "equivalence, n = {n}");
    }
}

/// Monoids: OEIS A058129 (1, 2, 7, 35). The unit is element 0; every other
/// product is enumerated, and `ValidatedFinCat::monoid` must accept exactly
/// the associative tables.
#[test]
fn monoids_match_a058129() {
    let known = [1, 2, 7, 35];
    let largest = if cfg!(debug_assertions) { 3 } else { 4 };
    for n in 1..=largest {
        let free = (n - 1) * (n - 1);
        let mut forms = HashSet::new();
        for code in 0..(n as u64).pow(free as u32) {
            let mut table: Vec<Vec<u32>> = (0..n)
                .map(|a| {
                    (0..n)
                        .map(|b| {
                            if a == 0 {
                                b as u32
                            } else if b == 0 {
                                a as u32
                            } else {
                                0
                            }
                        })
                        .collect()
                })
                .collect();
            // The products of non-units, digit by digit in base n.
            let mut rest = code;
            for row in table.iter_mut().skip(1) {
                for entry in row.iter_mut().skip(1) {
                    *entry = (rest % n as u64) as u32;
                    rest /= n as u64;
                }
            }
            let associative = (0..n).all(|a| {
                (0..n).all(|b| {
                    (0..n).all(|c| table[table[a][b] as usize][c] == table[a][table[b][c] as usize])
                })
            });
            match ValidatedFinCat::monoid(&table, 0) {
                Ok(c) => {
                    assert!(associative);
                    let analysis = c.analyze(&budget()).unwrap();
                    if n <= 3 {
                        assert_eq!(
                            analysis.automorphisms.order().to_u128(),
                            Some(brute_force_automorphisms(&c))
                        );
                    }
                    forms.insert(analysis.canonical_form);
                }
                Err(e) => {
                    assert!(!associative, "{e}");
                    assert!(matches!(e, Error::Associativity { .. }));
                }
            }
        }
        assert_eq!(forms.len(), known[n - 1], "n = {n}");
    }
}

/// The multiplication table of a permutation group given by its elements.
fn group_table(elements: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let index = |p: &Vec<u32>| elements.iter().position(|q| q == p).unwrap() as u32;
    elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index(&a.iter().map(|&x| b[x as usize]).collect()))
                .collect()
        })
        .collect()
}
fn closure(generators: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n = generators[0].len();
    let mut elements = vec![(0..n as u32).collect::<Vec<_>>()];
    let mut i = 0;
    while i < elements.len() {
        for g in generators {
            let p: Vec<u32> = elements[i].iter().map(|&x| g[x as usize]).collect();
            if !elements.contains(&p) {
                elements.push(p);
            }
        }
        i += 1;
    }
    elements
}

/// `Aut(BG) = Aut(G)`: φ(n) for cyclic groups; 6 for V4 and S3; 8 for D4;
/// 24 for Q8.
#[test]
fn group_automorphisms_match_group_theory() {
    let phi = |n: u32| {
        (1..=n)
            .filter(|&k| (1..=k).rev().find(|d| n % d == 0 && k % d == 0) == Some(1))
            .count() as u128
    };
    for n in 1..=12u32 {
        let table: Vec<Vec<u32>> = (0..n)
            .map(|a| (0..n).map(|b| (a + b) % n).collect())
            .collect();
        let c = ValidatedFinCat::monoid(&table, 0).unwrap();
        assert_eq!(
            c.analyze(&budget())
                .unwrap()
                .automorphisms
                .order()
                .to_u128(),
            Some(phi(n)),
            "C{n}"
        );
    }
    let cases: [(&str, Vec<Vec<u32>>, usize, u128); 3] = [
        ("V4", vec![vec![1, 0, 3, 2], vec![2, 3, 0, 1]], 4, 6),
        ("S3", vec![vec![1, 2, 0], vec![1, 0, 2]], 6, 6),
        ("D4", vec![vec![1, 2, 3, 0], vec![3, 2, 1, 0]], 8, 8),
    ];
    for (name, generators, size, order) in cases {
        let elements = closure(&generators);
        assert_eq!(elements.len(), size, "{name}");
        let c = ValidatedFinCat::monoid(&group_table(&elements), 0).unwrap();
        assert_eq!(
            c.analyze(&budget())
                .unwrap()
                .automorphisms
                .order()
                .to_u128(),
            Some(order),
            "{name}"
        );
    }
    let q8 = ValidatedFinCat::monoid(&quaternion_table(), 0).unwrap();
    assert_eq!(
        q8.analyze(&budget())
            .unwrap()
            .automorphisms
            .order()
            .to_u128(),
        Some(24)
    );
}

/// The quaternion group from its definition: element `4 s + u` is
/// `(-1)^s u` with `u` in `1, i, j, k`, and `ij = k`, `jk = i`, `ki = j`,
/// `i² = j² = k² = -1`.
fn quaternion_table() -> Vec<Vec<u32>> {
    // unit[u][v] = (sign, w) with u v = (-1)^sign w.
    let unit = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 0), (0, 3), (1, 2)],
        [(0, 2), (1, 3), (1, 0), (0, 1)],
        [(0, 3), (0, 2), (1, 1), (1, 0)],
    ];
    (0..8)
        .map(|a: usize| {
            (0..8)
                .map(|b: usize| {
                    let (sign, w) = unit[a % 4][b % 4];
                    (((a / 4) ^ (b / 4) ^ sign) * 4 + w) as u32
                })
                .collect()
        })
        .collect()
}

/// The groupoid with `k` objects and vertex group `G` (one morphism
/// `(a, g, b)` per pair of objects and element of `G`).
fn groupoid(k: usize, table: &[Vec<u32>]) -> ValidatedFinCat {
    let g = table.len();
    let id = |a: usize, x: usize, b: usize| ((a * g + x) * k + b) as u32;
    let m = k * g * k;
    let (mut dom, mut cod) = (vec![0; m], vec![0; m]);
    let mut compose = vec![None; m * m];
    for a in 0..k {
        for x in 0..g {
            for b in 0..k {
                dom[id(a, x, b) as usize] = a as u32;
                cod[id(a, x, b) as usize] = b as u32;
                for y in 0..g {
                    for c in 0..k {
                        compose[id(a, x, b) as usize * m + id(b, y, c) as usize] =
                            Some(id(a, table[x][y] as usize, c));
                    }
                }
            }
        }
    }
    ValidatedFinCat::new(FinCatData {
        objects: k,
        dom,
        cod,
        identity: (0..k).map(|a| id(a, 0, a)).collect(),
        compose,
    })
    .unwrap()
}

/// Connected groupoids are equivalent to their vertex group, and not
/// isomorphic to it; the indiscrete category on `k` objects is equivalent
/// to the terminal category; non-isomorphic groups stay inequivalent.
#[test]
fn skeletons_decide_equivalence() {
    let c3: Vec<Vec<u32>> = (0..3)
        .map(|a| (0..3).map(|b| (a + b) % 3).collect())
        .collect();
    let trivial = vec![vec![0]];
    let bc3 = ValidatedFinCat::monoid(&c3, 0).unwrap();
    let terminal = ValidatedFinCat::monoid(&trivial, 0).unwrap();
    for k in 1..=4 {
        let g = groupoid(k, &c3);
        assert!(g.is_equivalent_to(&bc3, &budget()).unwrap(), "k = {k}");
        assert_eq!(g.isomorphism_to(&bc3, &budget()).unwrap().is_some(), k == 1);
        let indiscrete = groupoid(k, &trivial);
        assert!(indiscrete.is_equivalent_to(&terminal, &budget()).unwrap());
        // An automorphism is fixed by its permutation of objects (k!), its
        // automorphism of the vertex group at object 0 (|Aut G| = 2), and
        // the images of chosen morphisms 0 -> a for a != 0 (|G| each), all
        // free: k! |G|^(k-1) |Aut G|. Brute force for k <= 2.
        let factorial: u128 = (1..=k as u128).product();
        let order = g
            .analyze(&budget())
            .unwrap()
            .automorphisms
            .order()
            .to_u128();
        assert_eq!(
            order,
            Some(factorial * 3u128.pow(k as u32 - 1) * 2),
            "k = {k}"
        );
        if k <= 2 {
            assert_eq!(order, Some(brute_force_automorphisms(&g)));
        }
        assert!(!g.is_equivalent_to(&terminal, &budget()).unwrap());
    }
    let skeleton = groupoid(3, &c3).skeleton().unwrap();
    assert_eq!(skeleton.representatives, vec![0]);
    assert_eq!(skeleton.class_of, vec![0, 0, 0]);
    assert_eq!(skeleton.category.morphism_count(), 3);
}

/// Random relabellings of objects and morphisms keep the canonical form and
/// the order of `Aut`, and the returned isomorphism is certified.
#[test]
fn relabelling_and_certified_isomorphisms() {
    let mut state = 11u64;
    let mut below = |n: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % n as u64) as usize
    };
    let shuffle = |n: usize, below: &mut dyn FnMut(usize) -> usize| {
        let mut p: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            p.swap(i, below(i + 1));
        }
        p
    };
    let s3 = group_table(&closure(&[vec![1, 2, 0], vec![1, 0, 2]]));
    let mut categories: Vec<ValidatedFinCat> = preorders(4, false)
        .into_iter()
        .step_by(37)
        .map(|r| preorder_category(4, &r))
        .collect();
    categories.push(groupoid(3, &s3));
    categories.push(ValidatedFinCat::monoid(&s3, 0).unwrap());
    for c in categories {
        let d = c.to_data();
        let (o, m) = (d.objects, d.dom.len());
        let (sigma, tau) = (shuffle(o, &mut below), shuffle(m, &mut below));
        let mut inverse = vec![0u32; m];
        for (f, &t) in tau.iter().enumerate() {
            inverse[t as usize] = f as u32;
        }
        // Morphism tau[f] of the copy is f of the original.
        let image = FinCatData {
            objects: o,
            dom: (0..m)
                .map(|t| sigma[d.dom[inverse[t] as usize] as usize])
                .collect(),
            cod: (0..m)
                .map(|t| sigma[d.cod[inverse[t] as usize] as usize])
                .collect(),
            identity: {
                let mut identity = vec![0; o];
                for a in 0..o {
                    identity[sigma[a] as usize] = tau[d.identity[a] as usize];
                }
                identity
            },
            compose: (0..m * m)
                .map(|i| {
                    let (s, t) = (inverse[i / m] as usize, inverse[i % m] as usize);
                    d.compose[s * m + t].map(|h| tau[h as usize])
                })
                .collect(),
        };
        let copy = ValidatedFinCat::new(image).unwrap();
        let (a, b) = (
            c.analyze(&budget()).unwrap(),
            copy.analyze(&budget()).unwrap(),
        );
        assert_eq!(a.canonical_form, b.canonical_form);
        assert_eq!(a.automorphisms.order(), b.automorphisms.order());
        let map = c
            .isomorphism_to(&copy, &budget())
            .unwrap()
            .expect("isomorphic");
        assert!(map.is_isomorphism(&c, &copy));
        for generator in c.automorphism_generators(&a.automorphisms).unwrap() {
            assert!(generator.is_isomorphism(&c, &c));
        }
    }
}

/// Ill-formed tables are rejected with the failing axiom.
#[test]
fn validation_names_the_failing_axiom() {
    // A two-element "monoid" whose unit is not a unit.
    assert!(matches!(
        ValidatedFinCat::monoid(&[vec![0, 0], vec![1, 1]], 0),
        Err(Error::IdentityLaw { .. })
    ));
    // Not reflexive.
    assert!(ValidatedFinCat::preorder(2, |a, b| a < b).is_err());
    // Not transitive: 0 <= 1 <= 2 but not 0 <= 2.
    assert!(matches!(
        ValidatedFinCat::preorder(3, |a, b| a == b || (a, b) == (0, 1) || (a, b) == (1, 2)),
        Err(Error::CompositionDomain { .. })
    ));
    // A composite with the wrong endpoints: two objects, f: 0 -> 1, and
    // id_0 ; f declared as id_0.
    let bad = FinCatData {
        objects: 2,
        dom: vec![0, 1, 0],
        cod: vec![0, 1, 1],
        identity: vec![0, 1],
        compose: vec![
            Some(0),
            None,
            Some(0),
            None,
            Some(1),
            None,
            None,
            Some(2),
            None,
        ],
    };
    assert!(matches!(
        ValidatedFinCat::new(bad),
        Err(Error::CompositeEndpoints { .. })
    ));
}

/// Every category with `objects` objects and `extra` non-identity
/// morphisms: all endpoints for the extra morphisms and all composition
/// tables (each non-identity composite any morphism with the right
/// endpoints), kept when `ValidatedFinCat::new` accepts them.
fn all_categories(objects: usize, extra: usize) -> Vec<ValidatedFinCat> {
    let m = objects + extra;
    let mut out = vec![];
    for ends in 0..(objects * objects).pow(extra as u32) {
        let (mut dom, mut cod): (Vec<u32>, Vec<u32>) =
            ((0..objects as u32).collect(), (0..objects as u32).collect());
        let mut rest = ends;
        for _ in 0..extra {
            dom.push((rest % objects) as u32);
            cod.push((rest / objects % objects) as u32);
            rest /= objects * objects;
        }
        // Composable non-identity pairs and the candidates for each composite.
        let pairs: Vec<(usize, usize)> = (objects..m)
            .flat_map(|f| (objects..m).map(move |g| (f, g)))
            .filter(|&(f, g)| cod[f] == dom[g])
            .collect();
        let candidates: Vec<Vec<u32>> = pairs
            .iter()
            .map(|&(f, g)| {
                (0..m as u32)
                    .filter(|&h| dom[h as usize] == dom[f] && cod[h as usize] == cod[g])
                    .collect()
            })
            .collect();
        if candidates.iter().any(Vec::is_empty) {
            continue;
        }
        let total: usize = candidates.iter().map(Vec::len).product();
        for choice in 0..total {
            let mut compose = vec![None; m * m];
            for f in 0..m {
                for g in 0..m {
                    if cod[f] == dom[g] {
                        // Identity laws fix every composite with an identity.
                        if f < objects {
                            compose[f * m + g] = Some(g as u32);
                        } else if g < objects {
                            compose[f * m + g] = Some(f as u32);
                        }
                    }
                }
            }
            let mut rest = choice;
            for (&(f, g), options) in pairs.iter().zip(&candidates) {
                compose[f * m + g] = Some(options[rest % options.len()]);
                rest /= options.len();
            }
            let data = FinCatData {
                objects,
                dom: dom.clone(),
                cod: cod.clone(),
                identity: (0..objects as u32).collect(),
                compose,
            };
            if let Ok(c) = ValidatedFinCat::new(data) {
                out.push(c);
            }
        }
    }
    out
}

/// The least relabelling of a category over all bijections of objects and
/// of morphisms (a complete invariant by definition).
fn least_relabelling(c: &ValidatedFinCat) -> FinCatData {
    let d = c.to_data();
    let (o, m) = (d.objects, d.dom.len());
    let mut least: Option<FinCatData> = None;
    for sigma in permutations(o) {
        for tau in permutations(m) {
            let mut image = FinCatData {
                objects: o,
                dom: vec![0; m],
                cod: vec![0; m],
                identity: vec![0; o],
                compose: vec![None; m * m],
            };
            for f in 0..m {
                image.dom[tau[f] as usize] = sigma[d.dom[f] as usize];
                image.cod[tau[f] as usize] = sigma[d.cod[f] as usize];
                for g in 0..m {
                    image.compose[tau[f] as usize * m + tau[g] as usize] =
                        d.compose[f * m + g].map(|h| tau[h as usize]);
                }
            }
            for a in 0..o {
                image.identity[sigma[a] as usize] = tau[d.identity[a] as usize];
            }
            let key = (&image.dom, &image.cod, &image.identity, &image.compose);
            if least
                .as_ref()
                .is_none_or(|l| key < (&l.dom, &l.cod, &l.identity, &l.compose))
            {
                least = Some(image);
            }
        }
    }
    least.unwrap()
}

/// All categories with one or two objects and few non-identity morphisms:
/// canonical forms count the same classes as the brute force, and `|Aut|`
/// agrees with the brute force.
#[test]
fn all_small_categories_match_the_brute_force() {
    let sizes: &[(usize, usize)] = if cfg!(debug_assertions) {
        &[(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    } else {
        &[
            (1, 0),
            (1, 1),
            (1, 2),
            (1, 3),
            (2, 0),
            (2, 1),
            (2, 2),
            (2, 3),
        ]
    };
    for &(objects, extra) in sizes {
        let (mut forms, mut least) = (HashSet::new(), HashSet::new());
        let all = all_categories(objects, extra);
        for c in &all {
            let analysis = c.analyze(&budget()).unwrap();
            assert_eq!(
                analysis.automorphisms.order().to_u128(),
                Some(brute_force_automorphisms(c)),
                "{:?}",
                c.to_data()
            );
            forms.insert(analysis.canonical_form);
            least.insert(least_relabelling(c));
        }
        assert_eq!(forms.len(), least.len(), "objects {objects}, extra {extra}");
        println!(
            "objects {objects}, extra morphisms {extra}: {} categories, {} classes",
            all.len(),
            forms.len()
        );
    }
}
