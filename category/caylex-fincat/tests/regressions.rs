//! Regression tests for the optimisation round: functor properties against
//! their definitions, deep family searches (no recursion), bounded
//! enumerations, and errors (not panics) on bad input.
use caylex_fincat::{
    Copresheaf, DeloopedGroup, Error, FinFunctor, FinTransformation, ValidatedFinCat,
};
use caylex_permutation::Permutation;
use std::collections::HashSet;
use std::sync::Arc;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n as u64) as u32
    }
}

/// `(faithful, full)` by definition: every hom-set map, element by element.
fn brute(f: &FinFunctor) -> (bool, bool) {
    let (c, d) = (f.source(), f.target());
    let (mut faithful, mut full) = (true, true);
    for a in 0..c.object_count() as u32 {
        for b in 0..c.object_count() as u32 {
            let hom: Vec<u32> = c
                .leaving(a)
                .iter()
                .copied()
                .filter(|&g| c.cod(g) == b)
                .collect();
            let images: HashSet<u32> = hom.iter().map(|&g| f.morphism(g)).collect();
            faithful &= images.len() == hom.len();
            let (fa, fb) = (f.object(a), f.object(b));
            let target = d.leaving(fa).iter().filter(|&&h| d.cod(h) == fb).count();
            full &= images.len() == target;
        }
    }
    (faithful, full)
}

fn group(elements: &[Vec<u32>]) -> Arc<ValidatedFinCat> {
    let index = |p: &Vec<u32>| elements.iter().position(|q| q == p).unwrap() as u32;
    let table: Vec<Vec<u32>> = elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index(&a.iter().map(|&x| b[x as usize]).collect()))
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// The discrete category on `n` objects, built without the `n²` index of
/// `preorder`.
fn discrete(n: usize) -> Arc<ValidatedFinCat> {
    let ids: Vec<u32> = (0..n as u32).collect();
    Arc::new(ValidatedFinCat::from_fn(n, ids.clone(), ids.clone(), ids, |f, _| Some(f)).unwrap())
}

#[test]
fn full_and_faithful_match_the_definition() {
    let mut rng = Rng(5);
    let mut checked = 0;
    // Monotone maps between random preorders (thin, so the object map
    // determines the functor).
    for _ in 0..200 {
        let (n, k) = (1 + rng.below(6) as usize, 1 + rng.below(5) as usize);
        let random_order = |rng: &mut Rng, n: usize| {
            // Random pairs a < b, then the reflexive transitive closure.
            let mut leq: Vec<Vec<bool>> = (0..n)
                .map(|a| {
                    (0..n)
                        .map(|b| a == b || (a < b && rng.below(3) == 0))
                        .collect()
                })
                .collect();
            for z in 0..n {
                for a in 0..n {
                    for b in 0..n {
                        if leq[a][z] && leq[z][b] {
                            leq[a][b] = true;
                        }
                    }
                }
            }
            leq
        };
        let (lc, ld) = (random_order(&mut rng, n), random_order(&mut rng, k));
        let c = Arc::new(ValidatedFinCat::preorder(n, |a, b| lc[a as usize][b as usize]).unwrap());
        let d = Arc::new(ValidatedFinCat::preorder(k, |a, b| ld[a as usize][b as usize]).unwrap());
        let objects: Vec<u32> = (0..n).map(|_| rng.below(k)).collect();
        let hom = |cat: &ValidatedFinCat, a: u32, b: u32| {
            cat.leaving(a).iter().copied().find(|&g| cat.cod(g) == b)
        };
        let Some(morphisms) = (0..c.morphism_count() as u32)
            .map(|g| hom(&d, objects[c.dom(g) as usize], objects[c.cod(g) as usize]))
            .collect::<Option<Vec<u32>>>()
        else {
            continue; // not monotone
        };
        let f = FinFunctor::new(Arc::clone(&c), Arc::clone(&d), objects, morphisms).unwrap();
        assert_eq!((f.is_faithful(), f.is_full()), brute(&f));
        checked += 1;
    }
    // Every homomorphism from S3 to S3, C2 and the trivial group, found by
    // trying all images of the generators.
    let s3 = group(&[
        vec![0, 1, 2],
        vec![1, 0, 2],
        vec![0, 2, 1],
        vec![2, 1, 0],
        vec![1, 2, 0],
        vec![2, 0, 1],
    ]);
    let targets = [
        Arc::clone(&s3),
        group(&[vec![0, 1], vec![1, 0]]),
        group(&[vec![0]]),
    ];
    let generators = s3.generating_set().to_vec();
    for d in targets {
        let m = d.morphism_count() as u32;
        let mut images = vec![0u32; generators.len()];
        loop {
            if let Ok(f) = FinFunctor::extend(
                Arc::clone(&s3),
                Arc::clone(&d),
                vec![0],
                &generators,
                &images,
            ) {
                assert_eq!((f.is_faithful(), f.is_full()), brute(&f));
                checked += 1;
            }
            // Next tuple of images.
            let mut i = 0;
            while i < images.len() && images[i] + 1 == m {
                images[i] = 0;
                i += 1;
            }
            if i == images.len() {
                break;
            }
            images[i] += 1;
        }
    }
    assert!(checked > 100, "{checked}");
}

#[test]
fn deep_and_large_family_searches() {
    // 200000 branching nodes: the search is iterative, so this is not a
    // stack overflow.
    let c = discrete(200_000);
    let one = Copresheaf::terminal(Arc::clone(&c));
    assert_eq!(one.limit(10).unwrap().len(), 1);
    assert_eq!(one.homomorphisms(&one, 10).unwrap().len(), 1);
    // 2^20 families exceed a bound of 1000: an error, not an allocation.
    let c = discrete(20);
    let two = Copresheaf::new(Arc::clone(&c), vec![2; 20], vec![vec![0, 1]; 20]).unwrap();
    assert!(matches!(two.limit(1000), Err(Error::LimitExceeded { .. })));
    let id = FinFunctor::identity(Arc::clone(&c));
    assert!(matches!(
        two.right_kan(&id, 1),
        Err(Error::LimitExceeded { .. })
    ));
    assert_eq!(two.limit(1 << 20).unwrap().len(), 1 << 20);
}

#[test]
fn bad_input_is_an_error() {
    let c = Arc::new(ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap());
    let generators = c.generating_set().to_vec();
    // A generator that is not a morphism.
    assert!(matches!(
        FinFunctor::extend(Arc::clone(&c), Arc::clone(&c), vec![0, 1, 2], &[99], &[0]),
        Err(Error::OutOfRange { .. })
    ));
    assert!(matches!(
        Copresheaf::extend(Arc::clone(&c), vec![1, 1, 1], &[99], vec![vec![0]]),
        Err(Error::OutOfRange { .. })
    ));
    // Too few sets.
    assert!(matches!(
        Copresheaf::extend(Arc::clone(&c), vec![1], &generators, vec![vec![0], vec![0]]),
        Err(Error::WrongLength { .. })
    ));
    // A map value out of range is reported as such.
    assert!(matches!(
        Copresheaf::extend(
            Arc::clone(&c),
            vec![1, 1, 1],
            &generators,
            vec![vec![5], vec![0]]
        ),
        Err(Error::OutOfRange { .. })
    ));
    // Automorphisms of another category.
    let other = ValidatedFinCat::preorder(4, |_, _| true).unwrap();
    let a = other.analyze(&Default::default()).unwrap();
    assert!(matches!(
        c.automorphism_generators(&a.automorphisms),
        Err(Error::CategoryMismatch)
    ));
    // A component with the wrong endpoints names its object.
    let id = FinFunctor::identity(Arc::clone(&c));
    let wrong = vec![c.identity(0), c.identity(0), c.identity(2)];
    assert!(matches!(
        FinTransformation::new(id.clone(), id, wrong),
        Err(Error::ComponentEndpoints { object: 1 })
    ));
}

#[test]
fn group_actions_keep_their_degree() {
    // A group given by no generators still acts on the whole set.
    let g = DeloopedGroup::new(3, vec![]).unwrap();
    let x = g.action(5, vec![]).unwrap();
    let image = x.act(&g.identity()).unwrap().unwrap();
    assert_eq!(image.degree(), 5);
    // The natural action is the group itself.
    let s3 = DeloopedGroup::new(
        3,
        vec![
            Permutation::new(vec![1, 0, 2]).unwrap(),
            Permutation::new(vec![1, 2, 0]).unwrap(),
        ],
    )
    .unwrap();
    let natural = s3.natural_action();
    assert_eq!(natural.image().order(), s3.group().order());
    assert_eq!(natural.orbits(), vec![vec![0, 1, 2]]);
}

#[test]
fn equivalence_shortcuts_agree() {
    // Categories of different sizes are told apart before any search.
    let (a, b) = (
        ValidatedFinCat::preorder(3, |x, y| x <= y).unwrap(),
        ValidatedFinCat::preorder(4, |x, y| x <= y).unwrap(),
    );
    assert!(a.isomorphism_to(&b, &Default::default()).unwrap().is_none());
    assert!(!a.is_equivalent_to(&b, &Default::default()).unwrap());
    // The codiscrete category on 4 objects is equivalent to a point.
    let (point, codiscrete) = (
        ValidatedFinCat::preorder(1, |_, _| true).unwrap(),
        ValidatedFinCat::preorder(4, |_, _| true).unwrap(),
    );
    assert!(
        codiscrete
            .is_equivalent_to(&point, &Default::default())
            .unwrap()
    );
    // A skeleton of a skeletal category is the category itself.
    let s = a.skeleton().unwrap();
    assert_eq!(s.category, a);
    assert_eq!(s.class_of, vec![0, 1, 2]);
}

#[test]
fn time_limits_reach_construction_and_checks() {
    use caylex_core::resources::FaultInjection;
    // A checked construction (a monoid of more than 16 elements goes
    // through `from_fn`) and a proven one (a preorder: its extra checks run
    // only in debug builds, and a resource limit there only ends them).
    let table: Vec<Vec<u32>> = (0..40u32)
        .map(|a| (0..40u32).map(|b| (a + b) % 40).collect())
        .collect();
    let monoid = || ValidatedFinCat::monoid(&table, 0).map(|c| c.morphism_count());
    let preorder = || ValidatedFinCat::preorder(30, |a, b| a <= b).map(|c| c.morphism_count());
    let count = |run: &dyn Fn() -> Result<usize, Error>| {
        let fault = FaultInjection::counting();
        run().unwrap();
        fault.checkpoints()
    };
    let fails_at = |run: &dyn Fn() -> Result<usize, Error>, at: u64| {
        let _fault = FaultInjection::fail_at(at);
        matches!(
            run(),
            Err(Error::Engine(caylex_core::Error::TimeLimit { .. }))
        )
    };
    let last = count(&monoid);
    assert!(last > 40, "{last}");
    // The first checkpoint is in the table, the last in Light's test.
    assert!(fails_at(&monoid, 1) && fails_at(&monoid, last));
    assert!(count(&preorder) > 0 && fails_at(&preorder, 1));
}

#[test]
fn isomorphisms_to_many_agrees_with_one_at_a_time() {
    let budget = Default::default();
    let chain = ValidatedFinCat::preorder(4, |a, b| a <= b).unwrap();
    let reversed = ValidatedFinCat::preorder(4, |a, b| a >= b).unwrap();
    let subsets = ValidatedFinCat::preorder(4, |a, b| a & b == a).unwrap();
    let small = ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap();
    let others = [&reversed, &subsets, &small, &chain];
    let together = chain.isomorphisms_to(&others, &budget).unwrap();
    for (other, map) in others.iter().zip(&together) {
        let alone = chain.isomorphism_to(other, &budget).unwrap();
        assert_eq!(map.is_some(), alone.is_some());
        if let Some(map) = map {
            assert!(map.is_isomorphism(&chain, other));
        }
    }
    assert_eq!(
        together.iter().map(Option::is_some).collect::<Vec<_>>(),
        vec![true, false, false, true]
    );
}
