//! The algorithms of 2026-11-27 (category/docs/performance-2026-11-27.md)
//! at sizes the brute-force tests of `finite_categories.rs` cannot reach:
//! Light's associativity test against a direct check of every triple, the
//! greedy generating set against an independent closure, and the
//! composition refiner against group theory, relabelling and
//! non-isomorphic pairs with equal invariants.
use caylex_cset::Budget;
use caylex_fincat::{Error, FinCatData, ValidatedFinCat};

fn budget() -> Budget {
    Budget::default()
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn shuffle(&mut self, n: usize) -> Vec<u32> {
        let mut p: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            p.swap(i, self.below(i + 1));
        }
        p
    }
}

/// The multiplication table of the closure of permutation generators
/// (`a ; b` = `a` then `b`), with the identity first.
fn group_table(generators: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n = generators[0].len();
    let mut elements = vec![(0..n as u32).collect::<Vec<u32>>()];
    let mut index = std::collections::HashMap::new();
    index.insert(elements[0].clone(), 0u32);
    let mut i = 0;
    while i < elements.len() {
        for g in generators {
            let p: Vec<u32> = (0..n).map(|x| g[elements[i][x] as usize]).collect();
            if !index.contains_key(&p) {
                index.insert(p.clone(), elements.len() as u32);
                elements.push(p);
            }
        }
        i += 1;
    }
    elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index[&(0..n).map(|x| b[a[x] as usize]).collect::<Vec<u32>>()])
                .collect()
        })
        .collect()
}
fn cyclic(n: u32) -> Vec<Vec<u32>> {
    (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect()
}
fn elementary_abelian(k: u32) -> Vec<Vec<u32>> {
    (0..1 << k)
        .map(|a| (0..1 << k).map(|b| a ^ b).collect())
        .collect()
}
fn symmetric(n: usize) -> Vec<Vec<u32>> {
    let mut cycle: Vec<u32> = (1..n as u32).collect();
    cycle.push(0);
    let mut swap: Vec<u32> = (0..n as u32).collect();
    swap.swap(0, 1);
    group_table(&[cycle, swap])
}
/// `Z/p × Z/q` twisted: `(i, j)(k, l) = (i + s^j k, j + l)` with `s` of
/// multiplicative order dividing `q` mod `p`.
fn semidirect(p: u32, q: u32, s: u32) -> Vec<Vec<u32>> {
    let power = |j: u32| (0..j).fold(1, |acc, _| acc * s % p);
    let n = p * q;
    (0..n)
        .map(|a| {
            let (i, j) = (a % p, a / p);
            (0..n)
                .map(|b| {
                    let (k, l) = (b % p, b / p);
                    (i + power(j) * k) % p + ((j + l) % q) * p
                })
                .collect()
        })
        .collect()
}
/// The connected groupoid with `k` objects and vertex group `table`.
fn groupoid(k: usize, table: &[Vec<u32>]) -> ValidatedFinCat {
    let g = table.len();
    let id = |a: usize, x: usize, b: usize| ((a * k + b) * g + x) as u32;
    let (mut dom, mut cod) = (vec![], vec![]);
    for a in 0..k {
        for b in 0..k {
            for _ in 0..g {
                dom.push(a as u32);
                cod.push(b as u32);
            }
        }
    }
    let identity = (0..k).map(|a| id(a, 0, a)).collect();
    ValidatedFinCat::from_fn(k, dom, cod, identity, |f, h| {
        let (f, h) = (f as usize, h as usize);
        let ((a, b), x) = ((f / g / k, f / g % k), f % g);
        let ((b2, c), y) = ((h / g / k, h / g % k), h % g);
        (b == b2).then(|| id(a, table[x][y] as usize, c))
    })
    .unwrap()
}
fn phi(n: u64) -> u64 {
    (1..=n).filter(|&k| gcd(k, n) == 1).count() as u64
}
fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}
fn order(c: &ValidatedFinCat) -> String {
    c.analyze(&budget())
        .unwrap()
        .automorphisms
        .order()
        .to_string()
}

/// Associativity of a square table, every triple, independently.
fn associative(m: usize, compose: &[Option<u32>]) -> bool {
    (0..m).all(|f| {
        (0..m).all(|g| {
            compose[f * m + g].is_none_or(|fg| {
                (0..m).all(|h| {
                    compose[g * m + h].is_none_or(|gh| {
                        compose[fg as usize * m + h] == compose[f * m + gh as usize]
                    })
                })
            })
        })
    })
}

/// Tables that keep the endpoints and identity laws but change one
/// composite are accepted exactly when they are associative, on the
/// square-table path and the `from_fn` path, below and above the size where
/// `new` checks every triple in place.
#[test]
fn light_test_agrees_with_every_triple() {
    let mut rng = Rng(7);
    let mut sources: Vec<ValidatedFinCat> = vec![
        ValidatedFinCat::monoid(&cyclic(12), 0).unwrap(),
        ValidatedFinCat::monoid(&symmetric(4), 0).unwrap(),
        ValidatedFinCat::monoid(&elementary_abelian(5), 0).unwrap(),
        groupoid(3, &cyclic(3)),
        groupoid(2, &symmetric(3)),
        ValidatedFinCat::preorder(6, |a, b| a <= b).unwrap(),
    ];
    if !cfg!(debug_assertions) {
        sources.push(ValidatedFinCat::monoid(&semidirect(7, 3, 2), 0).unwrap());
    }
    let (mut accepted, mut rejected) = (0, 0);
    for c in &sources {
        let data = c.to_data();
        let m = data.dom.len();
        for _ in 0..40 {
            let mut changed = data.clone();
            let (f, g) = (rng.below(m), rng.below(m));
            let Some(h) = changed.compose[f * m + g] else {
                continue;
            };
            if c.is_identity(f as u32) || c.is_identity(g as u32) {
                continue;
            }
            // Another morphism with the endpoints of `f ; g`.
            let same: Vec<u32> = (0..m as u32)
                .filter(|&x| {
                    x != h
                        && data.dom[x as usize] == data.dom[f]
                        && data.cod[x as usize] == data.cod[g]
                })
                .collect();
            if same.is_empty() {
                continue;
            }
            changed.compose[f * m + g] = Some(same[rng.below(same.len())]);
            let expected = associative(m, &changed.compose);
            let square = ValidatedFinCat::new(changed.clone());
            let compose = changed.compose.clone();
            let by_fn = ValidatedFinCat::from_fn(
                changed.objects,
                changed.dom.clone(),
                changed.cod.clone(),
                changed.identity.clone(),
                |a, b| compose[a as usize * m + b as usize],
            );
            for result in [&square, &by_fn] {
                match result {
                    Ok(_) => assert!(expected),
                    Err(Error::Associativity {
                        first,
                        second,
                        third,
                    }) => {
                        assert!(!expected);
                        let (a, b, d) = (*first as usize, *second as usize, *third as usize);
                        let ab = compose[a * m + b].unwrap() as usize;
                        let bd = compose[b * m + d].unwrap() as usize;
                        assert_ne!(compose[ab * m + d], compose[a * m + bd], "a real witness");
                    }
                    Err(e) => panic!("unexpected {e}"),
                }
            }
            if expected {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
    }
    assert!(rejected > 50, "{rejected} rejected");
    let _ = accepted;
}

/// Every non-identity morphism is a composite of the greedy generating set
/// (checked by a closure under composition on both sides, independent of
/// the left-to-right construction), no generator is a composite of the
/// earlier ones, and for groups `|S| ≤ log₂ |G|`.
#[test]
fn generating_sets_generate_and_are_small() {
    let groups = [
        cyclic(30),
        elementary_abelian(5),
        symmetric(4),
        semidirect(7, 3, 2),
    ];
    let mut categories: Vec<(ValidatedFinCat, bool)> = groups
        .iter()
        .map(|t| (ValidatedFinCat::monoid(t, 0).unwrap(), true))
        .collect();
    categories.push((ValidatedFinCat::preorder(7, |a, b| a <= b).unwrap(), false));
    categories.push((ValidatedFinCat::preorder(5, |_, _| true).unwrap(), false));
    categories.push((groupoid(3, &symmetric(3)), false));
    for (c, is_group) in categories {
        let s = c.generating_set();
        let closure = |generators: &[u32]| {
            let mut reached = vec![false; c.morphism_count()];
            for &g in generators {
                reached[g as usize] = true;
            }
            loop {
                let mut grew = false;
                for f in 0..c.morphism_count() as u32 {
                    for g in 0..c.morphism_count() as u32 {
                        if reached[f as usize] && reached[g as usize] {
                            if let Some(h) = c.then(f, g) {
                                grew |= !std::mem::replace(&mut reached[h as usize], true);
                            }
                        }
                    }
                }
                if !grew {
                    return reached;
                }
            }
        };
        let all = closure(s);
        assert!((0..c.morphism_count() as u32).all(|f| c.is_identity(f) || all[f as usize]));
        for i in 0..s.len() {
            assert!(
                !closure(&s[..i])[s[i] as usize],
                "generator {i} is redundant"
            );
        }
        if is_group {
            assert!(1usize << s.len() <= c.morphism_count(), "|S| = {}", s.len());
            // Pruning leaves no member that the others generate (a group of
            // order at least 3 has no irreducible element, and the pruning
            // budget is ample for these sizes).
            if c.morphism_count() >= 3 {
                for i in 0..s.len() {
                    let others: Vec<u32> = s.iter().copied().filter(|&g| g != s[i]).collect();
                    let generated = closure(&others);
                    assert!(
                        (0..c.morphism_count() as u32)
                            .any(|f| !c.is_identity(f) && !generated[f as usize]),
                        "generator {i} is redundant among the others"
                    );
                }
            }
        }
        // The by-domain index lists the same set.
        let mut by_domain: Vec<u32> = (0..c.object_count() as u32)
            .flat_map(|a| {
                assert!(c.generators_leaving(a).iter().all(|&g| c.dom(g) == a));
                c.generators_leaving(a).to_vec()
            })
            .collect();
        let mut sorted = s.to_vec();
        by_domain.sort_unstable();
        sorted.sort_unstable();
        assert_eq!(by_domain, sorted);
    }
    // For a finite poset the generating set is exactly the covering pairs,
    // the unique minimal one (the irreducible morphisms).
    let covers = |n: u32, leq: &dyn Fn(u32, u32) -> bool| {
        let lt = |a: u32, b: u32| a != b && leq(a, b);
        (0..n)
            .flat_map(|a| (0..n).map(move |b| (a, b)))
            .filter(|&(a, b)| lt(a, b) && !(0..n).any(|z| lt(a, z) && lt(z, b)))
            .count()
    };
    type Order<'a> = &'a dyn Fn(u32, u32) -> bool;
    let posets: [(u32, Order); 4] = [
        (60, &|a, b| a <= b),
        (16, &|a, b| a & b == a),
        (30, &|a, b| b % (a + 1) == a),
        (24, &|a, b| {
            a == b || (a < 12 && b >= 12 && (a + b) % 3 != 0)
        }),
    ];
    for (n, leq) in posets {
        let c = ValidatedFinCat::preorder(n as usize, leq).unwrap();
        assert_eq!(c.generating_set().len(), covers(n, leq));
    }
}

/// `|Aut(C)|` from group theory and combinatorics at sizes beyond the
/// brute force.
#[test]
fn automorphism_orders_at_scale() {
    let top = if cfg!(debug_assertions) { 40 } else { 160 };
    for n in 1..=top {
        let c = ValidatedFinCat::monoid(&cyclic(n), 0).unwrap();
        assert_eq!(order(&c), phi(u64::from(n)).to_string(), "Aut(C{n})");
    }
    // |GL(k, 2)|.
    for (k, gl) in [(2, 6u64), (3, 168), (4, 20160), (5, 9_999_360)] {
        let c = ValidatedFinCat::monoid(&elementary_abelian(k), 0).unwrap();
        assert_eq!(order(&c), gl.to_string(), "Aut(C2^{k})");
    }
    for (n, aut) in [(3, 6), (4, 24), (5, 120)] {
        let c = ValidatedFinCat::monoid(&symmetric(n), 0).unwrap();
        assert_eq!(order(&c), aut.to_string(), "Aut(S{n})");
    }
    // Z/7 ⋊ Z/3: Aut is the holomorph of Z/7, of order 42.
    assert_eq!(
        order(&ValidatedFinCat::monoid(&semidirect(7, 3, 2), 0).unwrap()),
        "42"
    );
    let factorial = |n: u128| (1..=n).product::<u128>();
    for n in [1usize, 6, 12] {
        let codiscrete = ValidatedFinCat::preorder(n, |_, _| true).unwrap();
        let discrete = ValidatedFinCat::preorder(n, |a, b| a == b).unwrap();
        let chain = ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap();
        assert_eq!(order(&codiscrete), factorial(n as u128).to_string());
        assert_eq!(order(&discrete), factorial(n as u128).to_string());
        assert_eq!(order(&chain), "1");
    }
    // Connected groupoids: k! · |G|^(k-1) · |Aut(G)|.
    for (k, table, aut) in [
        (5, cyclic(3), 2u128),
        (4, symmetric(3), 6),
        (3, cyclic(5), 4),
    ] {
        let g = table.len() as u128;
        let expected = factorial(k as u128) * g.pow(k as u32 - 1) * aut;
        assert_eq!(order(&groupoid(k, &table)), expected.to_string());
    }
}

/// The relabelled copy of a category.
fn relabel(c: &ValidatedFinCat, rng: &mut Rng) -> ValidatedFinCat {
    let d = c.to_data();
    let (o, m) = (d.objects, d.dom.len());
    let (sigma, tau) = (rng.shuffle(o), rng.shuffle(m));
    let mut inverse = vec![0u32; m];
    for (f, &t) in tau.iter().enumerate() {
        inverse[t as usize] = f as u32;
    }
    let mut identity = vec![0; o];
    for a in 0..o {
        identity[sigma[a] as usize] = tau[d.identity[a] as usize];
    }
    ValidatedFinCat::new(FinCatData {
        objects: o,
        dom: (0..m)
            .map(|t| sigma[d.dom[inverse[t] as usize] as usize])
            .collect(),
        cod: (0..m)
            .map(|t| sigma[d.cod[inverse[t] as usize] as usize])
            .collect(),
        identity,
        compose: (0..m * m)
            .map(|i| {
                let (s, t) = (inverse[i / m] as usize, inverse[i % m] as usize);
                d.compose[s * m + t].map(|h| tau[h as usize])
            })
            .collect(),
    })
    .unwrap()
}

/// Canonical forms are invariant under relabelling, with every parent
/// state kept and with none kept below the root (both refinement paths),
/// isomorphisms are certified, and generators are automorphisms.
#[test]
fn relabelling_invariance_at_scale() {
    let mut rng = Rng(2026);
    let mut categories = vec![
        ValidatedFinCat::monoid(&cyclic(60), 0).unwrap(),
        ValidatedFinCat::monoid(&symmetric(4), 0).unwrap(),
        ValidatedFinCat::monoid(&elementary_abelian(4), 0).unwrap(),
        groupoid(4, &cyclic(3)),
        ValidatedFinCat::preorder(9, |a, b| a & b == a).unwrap(),
        ValidatedFinCat::preorder(8, |a, b| a / 3 <= b / 3).unwrap(),
    ];
    if !cfg!(debug_assertions) {
        categories.push(ValidatedFinCat::monoid(&symmetric(5), 0).unwrap());
        categories.push(groupoid(5, &symmetric(3)));
    }
    for c in categories {
        for keep in [None, Some(1)] {
            let a = c.analyze_keeping(&budget(), keep).unwrap();
            for generator in c.automorphism_generators(&a.automorphisms).unwrap() {
                assert!(generator.is_isomorphism(&c, &c));
            }
            for _ in 0..2 {
                let copy = relabel(&c, &mut rng);
                let b = copy.analyze_keeping(&budget(), keep).unwrap();
                assert_eq!(a.canonical_form, b.canonical_form);
                assert_eq!(a.automorphisms.order(), b.automorphisms.order());
            }
        }
        let copy = relabel(&c, &mut rng);
        let map = c
            .isomorphism_to(&copy, &budget())
            .unwrap()
            .expect("isomorphic");
        assert!(map.is_isomorphism(&c, &copy));
    }
}

/// Non-isomorphic categories with equal initial colours get distinct
/// forms: the groups `C4 × C4` and `C4 ⋊ C4` have the same element orders
/// (3 of order 2, 12 of order 4); `C2 × C8` is added as a third group of
/// order 16.
#[test]
fn distinct_forms_for_equal_invariants() {
    let product = |a: &[Vec<u32>], b: &[Vec<u32>]| -> Vec<Vec<u32>> {
        let (p, q) = (a.len(), b.len());
        (0..p * q)
            .map(|x| {
                (0..p * q)
                    .map(|y| a[x / q][y / q] * q as u32 + b[x % q][y % q])
                    .collect()
            })
            .collect()
    };
    let c4c4 = product(&cyclic(4), &cyclic(4));
    let twisted = semidirect(4, 4, 3);
    let c2c8 = product(&cyclic(2), &cyclic(8));
    let tables = [c4c4, twisted, c2c8];
    let forms: Vec<_> = tables
        .iter()
        .map(|t| {
            ValidatedFinCat::monoid(t, 0)
                .unwrap()
                .analyze(&budget())
                .unwrap()
                .canonical_form
        })
        .collect();
    for i in 0..forms.len() {
        for j in 0..i {
            assert_ne!(forms[i], forms[j], "tables {i} and {j}");
        }
    }
    // |Aut(C4 × C4)| = |GL(2, Z/4)| = 96.
    assert_eq!(
        order(&ValidatedFinCat::monoid(&tables[0], 0).unwrap()),
        "96"
    );
}
