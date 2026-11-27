//! Every construction against its universal property, checked by
//! definition (`caylex_cap::check`: for each test object, `Hom(T, limit)`
//! is in bijection with the cones from `T`, and the universal morphism is
//! the preimage), and the category axioms, on finite sets, on `C`-sets and
//! on finite categories; derived constructions against direct ones.
use caylex_cap::limits::derived;
use caylex_cap::structure::cartesian_uncurry;
use caylex_cap::{
    CartesianClosed, Category, Copresheaves, Error, FinMap, FinSets, FiniteCategory, FiniteHomSets,
    HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts, HasImages,
    HasInitialObject, HasLifts, HasPushouts, HasSubobjectClassifier, HasTerminalObject,
    IsomorphismTests, NaturalMap, Opposite, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
}

#[test]
fn finite_sets_axioms_and_limits() {
    let objects = [0usize, 1, 2, 3];
    check::category_axioms(&FinSets, &objects, LIMIT).unwrap();
    check::category_axioms(&Opposite(FinSets), &objects, LIMIT).unwrap();
    let tests = [0usize, 1, 2, 3];
    check::terminal_object(&FinSets, &tests, LIMIT).unwrap();
    check::initial_object(&FinSets, &tests, LIMIT).unwrap();
    for factors in [vec![], vec![2], vec![2, 3], vec![0, 2], vec![2, 1, 2]] {
        check::direct_product(&FinSets, &factors, &[0, 1, 2], LIMIT).unwrap();
        check::coproduct(&FinSets, &factors, &[0, 1, 2], LIMIT).unwrap();
    }
    let mut rng = Rng(1);
    for _ in 0..40 {
        let (a, b) = (rng.below(4) as usize, 1 + rng.below(3) as usize);
        let k = 1 + rng.below(3) as usize;
        let parallel: Vec<FinMap> = (0..k).map(|_| rng.map(a, b)).collect();
        check::equalizer(&FinSets, &parallel, &tests, LIMIT).unwrap();
        check::coequalizer(&FinSets, &parallel, &tests, LIMIT).unwrap();
        // Cospans and spans of two or three maps.
        let base = 1 + rng.below(3) as usize;
        let cospan: Vec<FinMap> = (0..k)
            .map(|_| {
                let n = rng.below(4) as usize;
                rng.map(n, base)
            })
            .collect();
        check::fiber_product(&FinSets, &cospan, &[0, 1, 2], LIMIT).unwrap();
        let span: Vec<FinMap> = (0..k)
            .map(|_| {
                let n = 1 + rng.below(3) as usize;
                rng.map(base, n)
            })
            .collect();
        check::pushout(&FinSets, &span, &[0, 1, 2, 3], LIMIT).unwrap();
        // The derivations give the same cones, element for element.
        let derived_fp =
            derived::fiber_product_from_product_and_equalizer(&FinSets, &cospan).unwrap();
        assert_eq!(derived_fp.cone, FinSets.fiber_product(&cospan).unwrap());
        let derived_po = derived::pushout_from_coproduct_and_coequalizer(&FinSets, &span).unwrap();
        assert_eq!(derived_po.cone, FinSets.pushout(&span).unwrap());
        // So do their universal morphisms, on every cone from a test set.
        let p = FinSets.fiber_product(&cospan).unwrap();
        for t in 0..3usize {
            let homs: Vec<Vec<FinMap>> = cospan
                .iter()
                .map(|f| FinSets.morphisms(&t, &f.source(), LIMIT).unwrap())
                .collect();
            if homs.iter().any(Vec::is_empty) {
                continue;
            }
            let tau: Vec<FinMap> = homs
                .iter()
                .map(|h| h[rng.below(h.len()) as usize].clone())
                .collect();
            let direct = FinSets.universal_morphism_into_fiber_product(&cospan, &p, &tau);
            let via = derived::universal_morphism_into_derived_fiber_product(
                &FinSets,
                &derived_fp,
                &t,
                &tau,
            );
            assert_eq!(direct.ok(), via.ok());
        }
    }
}

#[test]
fn finite_sets_morphism_classes_images_and_lifts() {
    let mut rng = Rng(2);
    for _ in 0..200 {
        let (a, b) = (rng.below(5) as usize, rng.below(5) as usize);
        let f = rng.map(a, b.max(usize::from(a > 0)));
        // Mono and epi directly and by kernel and cokernel pairs.
        assert_eq!(
            FinSets.is_monomorphism(&f).unwrap(),
            derived::is_monomorphism_by_kernel_pair(&FinSets, &f).unwrap()
        );
        assert_eq!(
            FinSets.is_epimorphism(&f).unwrap(),
            derived::is_epimorphism_by_cokernel_pair(&FinSets, &f).unwrap()
        );
        if FinSets.is_isomorphism(&f).unwrap() {
            let g = FinSets.inverse(&f).unwrap();
            let id = FinSets.identity_morphism(&f.source());
            assert_eq!(FinSets.pre_compose(&f, &g).unwrap(), id);
        } else {
            assert!(matches!(FinSets.inverse(&f), Err(Error::NotInvertible)));
        }
        // f = coastriction ; embedding, epi then mono.
        let image = FinSets.image_factorization(&f).unwrap();
        assert_eq!(
            FinSets
                .pre_compose(&image.coastriction, &image.embedding)
                .unwrap(),
            f
        );
        assert!(FinSets.is_epimorphism(&image.coastriction).unwrap());
        assert!(FinSets.is_monomorphism(&image.embedding).unwrap());
    }
    // Lifts and colifts exist exactly when some morphism works, and work.
    for _ in 0..200 {
        let (a, b, c) = (
            rng.below(4) as usize,
            rng.below(4) as usize,
            1 + rng.below(3) as usize,
        );
        let alpha = rng.map(a, c);
        let beta = rng.map(b, c);
        let exists = FinSets
            .morphisms(&a, &b, LIMIT)
            .unwrap()
            .iter()
            .any(|l| FinSets.pre_compose(l, &beta).unwrap() == alpha);
        let lift = FinSets.lift(&alpha, &beta).unwrap();
        assert_eq!(lift.is_some(), exists);
        if let Some(l) = lift {
            assert_eq!(FinSets.pre_compose(&l, &beta).unwrap(), alpha);
        }
        // The range may be empty only with an empty source.
        let range = (rng.below(4) as usize).max(usize::from(a > 0));
        let alpha = rng.map(a, range);
        let beta = rng.map(a, b.max(usize::from(a > 0)));
        let exists = FinSets
            .morphisms(&beta.range(), &range, LIMIT)
            .unwrap()
            .iter()
            .any(|l| FinSets.pre_compose(&beta, l).unwrap() == alpha);
        let colift = FinSets.colift(&alpha, &beta).unwrap();
        assert_eq!(colift.is_some(), exists, "colift {alpha:?} {beta:?}");
        if let Some(l) = colift {
            assert_eq!(FinSets.pre_compose(&beta, &l).unwrap(), alpha);
        }
    }
}

#[test]
fn finite_sets_are_cartesian_closed_with_a_subobject_classifier() {
    // λ: Hom(X × A, B) → Hom(X, B^A) is a bijection, (λf × id) ; ev = f,
    // and uncurrying inverts it.
    for (x, a, b) in [
        (0usize, 2usize, 2usize),
        (1, 0, 3),
        (2, 2, 2),
        (2, 1, 3),
        (1, 3, 2),
        (2, 2, 0),
    ] {
        let product = FinSets.direct_product(&[x, a]).unwrap();
        let exp = FinSets.exponential(&a, &b).unwrap();
        let all = FinSets.morphisms(&product.vertex, &b, LIMIT).unwrap();
        let mut seen = std::collections::HashSet::new();
        for f in &all {
            let lambda = FinSets.cartesian_lambda(&product, &b, f).unwrap();
            assert_eq!((lambda.source(), lambda.range()), (x, exp));
            assert!(seen.insert(lambda.clone()), "λ is injective");
            assert_eq!(&cartesian_uncurry(&FinSets, &a, &b, &lambda).unwrap(), f);
        }
        assert_eq!(
            seen.len(),
            FinSets.morphisms(&x, &exp, LIMIT).unwrap().len()
        );
    }
    // Every χ: A → Ω classifies one subobject, the pullback of true along
    // χ, and every monomorphism has its classifying map.
    let truth = FinSets.truth_morphism().unwrap();
    for a in 0..5usize {
        for chi in FinSets.morphisms(&a, &2, LIMIT).unwrap() {
            let m = FinSets.subobject(&chi).unwrap();
            assert!(FinSets.is_monomorphism(&m).unwrap());
            assert_eq!(FinSets.classifying_morphism(&m).unwrap(), chi);
            let pullback = FinSets
                .fiber_product(&[chi.clone(), truth.clone()])
                .unwrap();
            assert_eq!(pullback.legs[0], m);
        }
    }
    let not_mono = FinMap::new(2, 1, vec![0, 0]).unwrap();
    assert!(matches!(
        FinSets.classifying_morphism(&not_mono),
        Err(Error::NotMonomorphism)
    ));
}

#[test]
fn universal_morphisms_reject_non_cones() {
    let f = FinMap::new(2, 2, vec![0, 1]).unwrap();
    let g = FinMap::new(2, 2, vec![1, 0]).unwrap();
    let equalizer = FinSets.equalizer(&[f.clone(), g.clone()]).unwrap();
    assert_eq!(equalizer.vertex, 0);
    let identity = FinSets.identity_morphism(&2);
    assert!(matches!(
        FinSets.universal_morphism_into_equalizer(&[f.clone(), g.clone()], &equalizer, &identity),
        Err(Error::NotACone)
    ));
    let coequalizer = FinSets.coequalizer(&[f.clone(), g]).unwrap();
    assert_eq!(coequalizer.vertex, 1);
    assert!(matches!(
        FinSets.universal_morphism_from_coequalizer(
            &[f.clone(), FinMap::new(2, 2, vec![1, 0]).unwrap()],
            &coequalizer,
            &identity
        ),
        Err(Error::NotACone)
    ));
    assert!(matches!(
        FinSets.pre_compose(&f, &FinMap::new(3, 1, vec![0; 3]).unwrap()),
        Err(Error::NotComposable)
    ));
    assert!(matches!(
        FinMap::new(2, 1, vec![0, 1]),
        Err(Error::OutOfRange { .. })
    ));
}

/// The parallel pair `E ⇉ V` (its `C`-sets are directed graphs) and `BC2`
/// (sets with an involution).
fn graphs() -> Arc<ValidatedFinCat> {
    // Objects E = 0, V = 1; morphisms: id_E, id_V, s, t.
    let dom = vec![0, 1, 0, 0];
    let cod = vec![0, 1, 1, 1];
    Arc::new(
        ValidatedFinCat::from_fn(2, dom.clone(), cod.clone(), vec![0, 1], |f, g| {
            match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            }
        })
        .unwrap(),
    )
}
fn involutions() -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::monoid(&[vec![0, 1], vec![1, 0]], 0).unwrap())
}

fn random_graph(
    c: &Arc<ValidatedFinCat>,
    rng: &mut Rng,
    vertices: usize,
    edges: usize,
) -> Arc<Copresheaf> {
    let s: Vec<u32> = (0..edges).map(|_| rng.below(vertices)).collect();
    let t: Vec<u32> = (0..edges).map(|_| rng.below(vertices)).collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![edges, vertices], &[2, 3], vec![s, t]).unwrap())
}
fn random_involution(c: &Arc<ValidatedFinCat>, rng: &mut Rng, n: usize) -> Arc<Copresheaf> {
    // Pair up a random prefix of the points.
    let mut map: Vec<u32> = (0..n as u32).collect();
    let pairs = rng.below(n / 2 + 1) as usize;
    for p in 0..pairs {
        map.swap(2 * p, 2 * p + 1);
    }
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![n], &[1], vec![map]).unwrap())
}

#[test]
fn c_sets_limits_and_colimits_are_universal() {
    let mut rng = Rng(3);
    for c in [graphs(), involutions()] {
        let cat = Copresheaves::new(Arc::clone(&c));
        let is_graph = c.object_count() == 2;
        let sample = |rng: &mut Rng| {
            if is_graph {
                let v = 1 + rng.below(2) as usize;
                let e = rng.below(3) as usize;
                random_graph(&c, rng, v, e)
            } else {
                let n = rng.below(4) as usize;
                random_involution(&c, rng, n)
            }
        };
        let objects: Vec<_> = (0..4).map(|_| sample(&mut rng)).collect();
        check::category_axioms(&cat, &objects, LIMIT).unwrap();
        check::terminal_object(&cat, &objects, LIMIT).unwrap();
        check::initial_object(&cat, &objects, LIMIT).unwrap();
        for _ in 0..6 {
            let (x, y) = (sample(&mut rng), sample(&mut rng));
            check::direct_product(&cat, &[x.clone(), y.clone()], &objects, LIMIT).unwrap();
            check::coproduct(&cat, &[x.clone(), y.clone()], &objects, LIMIT).unwrap();
            let homs = cat.morphisms(&x, &y, LIMIT).unwrap();
            if homs.is_empty() {
                continue;
            }
            let pick = |rng: &mut Rng| homs[rng.below(homs.len()) as usize].clone();
            let pair = [pick(&mut rng), pick(&mut rng)];
            check::equalizer(&cat, &pair, &objects, LIMIT).unwrap();
            check::coequalizer(&cat, &pair, &objects, LIMIT).unwrap();
            // A cospan x → y ← x' and a span y ← x → y.
            check::fiber_product(&cat, &pair, &objects, LIMIT).unwrap();
            check::pushout(&cat, &pair, &objects, LIMIT).unwrap();
            for f in &homs {
                assert_eq!(
                    cat.is_monomorphism(f).unwrap(),
                    derived::is_monomorphism_by_kernel_pair(&cat, f).unwrap()
                );
                assert_eq!(
                    cat.is_epimorphism(f).unwrap(),
                    derived::is_epimorphism_by_cokernel_pair(&cat, f).unwrap()
                );
                if cat.is_isomorphism(f).unwrap() {
                    let g = cat.inverse(f).unwrap();
                    assert!(cat.is_equal_for_morphisms(
                        &cat.pre_compose(f, &g).unwrap(),
                        &cat.identity_morphism(&x)
                    ));
                }
            }
        }
    }
}

#[test]
fn natural_maps_are_checked() {
    let c = involutions();
    let x = Arc::new(Copresheaf::extend(Arc::clone(&c), vec![2], &[1], vec![vec![1, 0]]).unwrap());
    let y = Arc::new(Copresheaf::extend(Arc::clone(&c), vec![2], &[1], vec![vec![0, 1]]).unwrap());
    // The swap to the identity involution is not equivariant unless constant.
    assert!(NaturalMap::new(Arc::clone(&x), Arc::clone(&y), vec![vec![0, 1]]).is_err());
    assert!(NaturalMap::new(Arc::clone(&x), Arc::clone(&y), vec![vec![1, 1]]).is_ok());
    let other = Arc::new(Copresheaf::terminal(graphs()));
    assert!(matches!(
        NaturalMap::new(x, other, vec![vec![0, 0]]),
        Err(Error::CategoryMismatch)
    ));
}

#[test]
fn finite_categories_limits_by_search() {
    // The subsets of {0, 1, 2} under inclusion: products are
    // intersections, coproducts unions, 7 is terminal and 0 initial.
    let subsets = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(8, |a, b| a & b == a).unwrap(),
    ));
    let objects: Vec<u32> = (0..8).collect();
    check::category_axioms(&subsets, &objects, LIMIT).unwrap();
    assert_eq!(subsets.terminal_object().unwrap(), 7);
    assert_eq!(subsets.initial_object().unwrap(), 0);
    check::terminal_object(&subsets, &objects, LIMIT).unwrap();
    check::initial_object(&subsets, &objects, LIMIT).unwrap();
    for a in 0..8u32 {
        for b in 0..8u32 {
            assert_eq!(subsets.direct_product(&[a, b]).unwrap().vertex, a & b);
            assert_eq!(subsets.coproduct(&[a, b]).unwrap().vertex, a | b);
        }
    }
    check::direct_product(&subsets, &[3, 6], &objects, LIMIT).unwrap();
    check::coproduct(&subsets, &[1, 2, 4], &objects, LIMIT).unwrap();
    // The discrete category on two objects has no product of them.
    let discrete = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(2, |a, b| a == b).unwrap(),
    ));
    assert!(matches!(
        discrete.direct_product(&[0, 1]),
        Err(Error::DoesNotExist(_))
    ));
    assert!(matches!(
        discrete.terminal_object(),
        Err(Error::DoesNotExist(_))
    ));
    // In BC3, equalizers exist exactly for equal pairs (a group cancels).
    let table: Vec<Vec<u32>> = (0..3u32)
        .map(|a| (0..3).map(|b| (a + b) % 3).collect())
        .collect();
    let bc3 = FiniteCategory::new(Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap()));
    for (f, g) in [(1u32, 1u32), (1, 2), (0, 1)] {
        let found = bc3.equalizer(&[f, g]);
        assert_eq!(found.is_ok(), f == g);
        if f == g {
            check::equalizer(&bc3, &[f, g], &[0], LIMIT).unwrap();
            check::coequalizer(&bc3, &[f, g], &[0], LIMIT).unwrap();
        }
    }
    // Fiber products in the subset lattice are intersections too.
    let into_seven: Vec<u32> = [3u32, 5]
        .iter()
        .map(|&a| subsets.morphisms(&a, &7, LIMIT).unwrap()[0])
        .collect();
    let p = subsets.fiber_product(&into_seven).unwrap();
    assert_eq!(p.vertex, 1);
    check::fiber_product(&subsets, &into_seven, &objects, LIMIT).unwrap();
}

/// The checks reject cones that are not limits: a vertex too small or too
/// large for a product, legs that do not reach the factors, and a
/// non-terminal object.
#[test]
fn checks_reject_non_limits() {
    let real = FinSets.direct_product(&[2, 2]).unwrap();
    let universal = |test: &usize, tau: &[FinMap]| {
        FinSets.universal_morphism_into_direct_product(&real, test, tau)
    };
    let any = |_: &[FinMap]| true;
    assert!(
        check::universal_cone(
            &FinSets,
            &real,
            &[2, 2],
            &any,
            &universal,
            &[0, 1, 2],
            LIMIT
        )
        .is_ok()
    );
    // Three elements with surjective legs: not injective on cones from 1.
    let small = caylex_cap::Cone {
        vertex: 3usize,
        legs: vec![
            FinMap::new(3, 2, vec![0, 1, 1]).unwrap(),
            FinMap::new(3, 2, vec![0, 0, 1]).unwrap(),
        ],
    };
    let failed = check::universal_cone(&FinSets, &small, &[2, 2], &any, &universal, &[1], LIMIT);
    assert!(matches!(failed, Err(Error::UniversalPropertyFails(_))));
    // Five elements: too many morphisms from 1.
    let large = caylex_cap::Cone {
        vertex: 5usize,
        legs: vec![
            FinMap::new(5, 2, vec![0, 0, 1, 1, 0]).unwrap(),
            FinMap::new(5, 2, vec![0, 1, 0, 1, 0]).unwrap(),
        ],
    };
    let failed = check::universal_cone(&FinSets, &large, &[2, 2], &any, &universal, &[1], LIMIT);
    assert!(matches!(failed, Err(Error::UniversalPropertyFails(_))));
    // Legs to the wrong objects.
    let failed = check::universal_cone(&FinSets, &real, &[2, 3], &any, &universal, &[1], LIMIT);
    assert!(matches!(failed, Err(Error::UniversalPropertyFails(_))));
    // 2 is not terminal: two morphisms from 1.
    let two = caylex_cap::Cone {
        vertex: 2usize,
        legs: vec![],
    };
    let into = |test: &usize, _: &[FinMap]| Ok(FinMap::new(*test, 2, vec![0; *test]).unwrap());
    let failed = check::universal_cone(&FinSets, &two, &[], &any, &into, &[1], LIMIT);
    assert!(matches!(failed, Err(Error::UniversalPropertyFails(_))));
}
