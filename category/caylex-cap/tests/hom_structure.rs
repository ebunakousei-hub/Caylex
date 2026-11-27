//! Homomorphism structures: their laws by definition
//! (`check::homomorphism_structure`) for finite sets, matrices, finite
//! categories and `C`-sets by listing; the lifts and colifts derived from
//! them against brute force (so `C`-sets and finite categories get lifts);
//! and `ν(f)` as the position of `f` in the listed hom-set.
use caylex_cap::hom_structure::derived;
use caylex_cap::{
    ByListing, CSet, Category, Copresheaves, FinMap, FinSets, FiniteCategory, FiniteHomSets,
    HasHomomorphismStructure, HasLifts, Matrix, MatrixCategory, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

fn graphs() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

fn some_graphs(category: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    vec![
        graph(category, 1, vec![0], vec![0]),
        graph(category, 2, vec![0], vec![1]),
        graph(category, 2, vec![0, 0], vec![1, 1]),
        graph(category, 2, vec![], vec![]),
    ]
}

fn finite_categories() -> Vec<FiniteCategory> {
    let chain = ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap();
    let cyclic = ValidatedFinCat::monoid(
        &(0..3)
            .map(|a| (0..3).map(|b| (a + b) % 3).collect())
            .collect::<Vec<_>>(),
        0,
    )
    .unwrap();
    // `{0, 1}` under multiplication: an idempotent, not a group.
    let idempotent = ValidatedFinCat::monoid(&[vec![0, 0], vec![0, 1]], 1).unwrap();
    vec![
        FiniteCategory::new(Arc::new(chain)),
        FiniteCategory::new(Arc::new(cyclic)),
        FiniteCategory::new(Arc::new(idempotent)),
        FiniteCategory::new(graphs()),
    ]
}

#[test]
fn laws() {
    check::homomorphism_structure(&FinSets, &[0, 1, 2], LIMIT).unwrap();
    for p in [2, 3] {
        let m = MatrixCategory::new(p).unwrap();
        check::homomorphism_structure(&m, &[0, 1], LIMIT).unwrap();
    }
    check::homomorphism_structure(&MatrixCategory::new(2).unwrap(), &[1, 2], LIMIT).unwrap();
    for k in finite_categories() {
        let objects: Vec<u32> = (0..k.category().object_count() as u32).collect();
        check::homomorphism_structure(&k, &objects, LIMIT).unwrap();
        check::homomorphism_structure(&ByListing::new(k.clone(), LIMIT), &objects, LIMIT).unwrap();
    }
    let g = graphs();
    let csets = ByListing::new(Copresheaves::new(Arc::clone(&g)), LIMIT);
    check::homomorphism_structure(&csets, &some_graphs(&g)[..3], LIMIT).unwrap();
    check::homomorphism_structure(&ByListing::new(FinSets, LIMIT), &[0, 1, 2], LIMIT).unwrap();
}

/// `ν(f)` is the position of `f` in the listed hom-set, and `H(a, b)` its
/// size, in every instance whose listing it numbers.
#[test]
fn positions_and_sizes() {
    for (a, b) in [(0, 3), (2, 3), (3, 2), (1, 0)] {
        let listed = FinSets.morphisms(&a, &b, LIMIT).unwrap();
        assert_eq!(
            FinSets.hom_structure_on_objects(&a, &b).unwrap(),
            listed.len()
        );
        for (i, f) in listed.iter().enumerate() {
            assert_eq!(FinSets.interpret_morphism(f).unwrap().images(), &[i as u32]);
        }
    }
    for k in finite_categories() {
        let objects = k.category().object_count() as u32;
        for a in 0..objects {
            for b in 0..objects {
                let listed = k.morphisms(&a, &b, LIMIT).unwrap();
                assert_eq!(k.hom_structure_on_objects(&a, &b).unwrap(), listed.len());
                for (i, f) in listed.iter().enumerate() {
                    assert_eq!(k.interpret_morphism(f).unwrap().images(), &[i as u32]);
                }
            }
        }
    }
}

/// Lifts derived from the homomorphism structure exist exactly when brute
/// force finds one, and solve their equation: for finite categories,
/// `C`-sets (by listing), finite sets (against their direct lifts) and
/// matrices (the linear structure).
#[test]
fn lifts_from_the_structure() {
    fn agree<C: FiniteHomSets + HasLifts>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
        limit: usize,
    ) {
        // `l ; beta = alpha`.
        let found = c.lift(alpha, beta).unwrap();
        let exists = c
            .morphisms(&c.source(alpha), &c.source(beta), limit)
            .unwrap()
            .iter()
            .any(|l| {
                c.pre_compose(l, beta)
                    .is_ok_and(|lb| c.is_equal_for_morphisms(&lb, alpha))
            });
        assert_eq!(found.is_some(), exists);
        if let Some(l) = found {
            assert!(c.is_equal_for_morphisms(&c.pre_compose(&l, beta).unwrap(), alpha));
        }
    }
    fn coagree<C: FiniteHomSets + HasLifts>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
        limit: usize,
    ) {
        // `beta ; l = alpha`.
        let found = c.colift(alpha, beta).unwrap();
        let exists = c
            .morphisms(&c.range(beta), &c.range(alpha), limit)
            .unwrap()
            .iter()
            .any(|l| {
                c.pre_compose(beta, l)
                    .is_ok_and(|bl| c.is_equal_for_morphisms(&bl, alpha))
            });
        assert_eq!(found.is_some(), exists);
        if let Some(l) = found {
            assert!(c.is_equal_for_morphisms(&c.pre_compose(beta, &l).unwrap(), alpha));
        }
    }
    for k in finite_categories() {
        let n = k.category().morphism_count() as u32;
        for alpha in 0..n {
            for beta in 0..n {
                if k.range(&alpha) == k.range(&beta) {
                    agree(&k, &alpha, &beta, LIMIT);
                }
                if k.source(&alpha) == k.source(&beta) {
                    coagree(&k, &alpha, &beta, LIMIT);
                }
            }
        }
    }
    let g = graphs();
    let csets = ByListing::new(Copresheaves::new(Arc::clone(&g)), LIMIT);
    let x = some_graphs(&g);
    for a in &x {
        for b in &x {
            for c in &x {
                for alpha in csets.morphisms(a, c, LIMIT).unwrap() {
                    for beta in csets.morphisms(b, c, LIMIT).unwrap() {
                        agree(&csets, &alpha, &beta, LIMIT);
                    }
                }
                for alpha in csets.morphisms(a, c, LIMIT).unwrap() {
                    for beta in csets.morphisms(a, b, LIMIT).unwrap() {
                        coagree(&csets, &alpha, &beta, LIMIT);
                    }
                }
            }
        }
    }
    // Finite sets: the derived lifts against the direct ones.
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                for alpha in FinSets.morphisms(&a, &c, LIMIT).unwrap() {
                    for beta in FinSets.morphisms(&b, &c, LIMIT).unwrap() {
                        let direct = FinSets.lift(&alpha, &beta).unwrap();
                        let derived = derived::lift(&FinSets, &alpha, &beta).unwrap();
                        assert_eq!(direct.is_some(), derived.is_some());
                        if let Some(l) = derived {
                            assert_eq!(FinSets.pre_compose(&l, &beta).unwrap(), alpha);
                        }
                    }
                }
            }
        }
    }
    // Matrices: lifts through the linear structure, as solutions of the
    // vectorized system.
    let m = MatrixCategory::new(3).unwrap();
    let all = |r: usize, c: usize| m.morphisms(&r, &c, LIMIT).unwrap();
    for (a, b, c) in [(1, 2, 1), (2, 1, 2), (1, 1, 2), (2, 2, 1)] {
        for alpha in all(a, c).iter().step_by(5) {
            for beta in all(b, c).iter().step_by(3) {
                let derived: Option<Matrix> = derived::lift(&m, alpha, beta).unwrap();
                assert_eq!(derived.is_some(), m.lift(alpha, beta).unwrap().is_some());
                if let Some(l) = derived {
                    assert_eq!(&m.pre_compose(&l, beta).unwrap(), alpha);
                }
            }
        }
    }
    let point = FinMap::new(1, 4, vec![2]).unwrap();
    assert!(FinSets.interpret_as_morphism(&2, &3, &point).is_err());
}
