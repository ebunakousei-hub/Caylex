//! The search for limits in finite categories against the brute force it
//! replaced, on random preorders, random monoids and random categories of
//! finite sets and maps (built with `ValidatedFinCat::from_fn`), and on
//! families of known categories: existence must agree, the cone found must
//! be the same, and it must pass `caylex_cap::check`. Then the checks
//! against cones, universal morphisms and categories that are wrong.
use caylex_cap::search::{self, ConeCondition};
use caylex_cap::{
    Category, Cone, Error, FinMap, FinSets, FiniteCategory, FiniteHomSets, FiniteObjects,
    HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts,
    HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests, Opposite, Result, check,
};
use caylex_fincat::ValidatedFinCat;
use std::collections::HashMap;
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
}

/// The search as it was: every vertex, every family of legs, every test
/// object, with the composites compared pairwise.
mod brute {
    use super::*;

    pub type Found<C> = Option<Cone<<C as Category>::Object, <C as Category>::Morphism>>;

    pub fn limit<C: FiniteHomSets + FiniteObjects>(
        c: &C,
        ends: &[C::Object],
        is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    ) -> Found<C> {
        let objects = c.objects();
        let cones_from: Vec<Vec<Vec<C::Morphism>>> =
            objects.iter().map(|t| cones(c, t, ends, is_cone)).collect();
        for (p, candidates) in objects.iter().zip(&cones_from) {
            'legs: for legs in candidates {
                for (t, cones) in objects.iter().zip(&cones_from) {
                    let into = c.morphisms(t, p, LIMIT).unwrap();
                    if into.len() != cones.len() {
                        continue 'legs;
                    }
                    let images: Vec<Vec<C::Morphism>> = into
                        .iter()
                        .map(|u| legs.iter().map(|l| c.pre_compose(u, l).unwrap()).collect())
                        .collect();
                    for (i, a) in images.iter().enumerate() {
                        if images[..i].iter().any(|b| same(c, a, b)) {
                            continue 'legs;
                        }
                    }
                }
                return Some(Cone {
                    vertex: p.clone(),
                    legs: legs.clone(),
                });
            }
        }
        None
    }

    fn cones<C: FiniteHomSets>(
        c: &C,
        t: &C::Object,
        ends: &[C::Object],
        is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    ) -> Vec<Vec<C::Morphism>> {
        let homs: Vec<Vec<C::Morphism>> = ends
            .iter()
            .map(|e| c.morphisms(t, e, LIMIT).unwrap())
            .collect();
        let mut out = Vec::new();
        if homs.iter().any(Vec::is_empty) {
            return out;
        }
        let mut position = vec![0usize; homs.len()];
        'families: loop {
            let family: Vec<C::Morphism> = position
                .iter()
                .zip(&homs)
                .map(|(&p, h)| h[p].clone())
                .collect();
            if is_cone(&family) {
                out.push(family);
            }
            let mut i = position.len();
            while i > 0 {
                i -= 1;
                position[i] += 1;
                if position[i] < homs[i].len() {
                    continue 'families;
                }
                position[i] = 0;
            }
            return out;
        }
    }

    fn same<C: Category>(c: &C, a: &[C::Morphism], b: &[C::Morphism]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| c.is_equal_for_morphisms(x, y))
    }
    fn common_source<C: Category>(c: &C, family: &[C::Morphism]) -> bool {
        family
            .windows(2)
            .all(|w| c.source(&w[0]) == c.source(&w[1]))
    }
    fn all_equal<C: Category>(c: &C, composites: Option<Vec<C::Morphism>>) -> bool {
        composites.is_some_and(|cs| {
            cs.windows(2)
                .all(|w| c.is_equal_for_morphisms(&w[0], &w[1]))
        })
    }

    pub fn terminal<C: FiniteHomSets + FiniteObjects>(c: &C) -> Found<C> {
        limit(c, &[], &|_| true)
    }
    pub fn product<C: FiniteHomSets + FiniteObjects>(c: &C, factors: &[C::Object]) -> Found<C> {
        limit(c, factors, &|family| common_source(c, family))
    }
    pub fn equalizer<C: FiniteHomSets + FiniteObjects>(
        c: &C,
        morphisms: &[C::Morphism],
    ) -> Found<C> {
        limit(c, &[c.source(&morphisms[0])], &|family| {
            all_equal(
                c,
                morphisms
                    .iter()
                    .map(|f| c.pre_compose(&family[0], f).ok())
                    .collect(),
            )
        })
    }
    pub fn fiber_product<C: FiniteHomSets + FiniteObjects>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Found<C> {
        let ends: Vec<C::Object> = diagram.iter().map(|f| c.source(f)).collect();
        limit(c, &ends, &|family| {
            common_source(c, family)
                && all_equal(
                    c,
                    family
                        .iter()
                        .zip(diagram)
                        .map(|(t, f)| c.pre_compose(t, f).ok())
                        .collect(),
                )
        })
    }
}

type FoundCone = Option<Cone<u32, u32>>;

/// The search's answers (as `FiniteCategory` gives them, and from the
/// generic search) agree with the brute force: the same cone, or
/// `DoesNotExist` from both when it finds none.
fn agree(
    what: &str,
    brute: &FoundCone,
    found: Result<Cone<u32, u32>>,
    generic: Result<Cone<u32, u32>>,
) {
    for (name, answer) in [("specialised", found), ("generic", generic)] {
        match (brute, answer) {
            (Some(cone), Ok(answer)) => assert_eq!(&answer, cone, "{what} ({name})"),
            (None, Err(Error::DoesNotExist(_))) => {}
            (brute, answer) => panic!("{what} ({name}): brute force {brute:?}, search {answer:?}"),
        }
    }
}

fn objects_of(c: &FiniteCategory) -> Vec<u32> {
    c.objects()
}

/// Every limit and colimit of a few shapes in `c`, against the brute force
/// and the checks. At most `cap` diagrams of each kind with two morphisms.
fn compare_everything(c: &FiniteCategory, rng: &mut Rng, cap: usize) {
    let op = Opposite(c.clone());
    let objects = objects_of(c);
    let m = c.category().morphism_count() as u32;
    let bound = m as usize;

    // Terminal and initial objects.
    let brute = brute::terminal(c);
    let found = c.terminal_object().map(|vertex| Cone {
        vertex,
        legs: vec![],
    });
    let generic = search::terminal_object(c, bound).map(|vertex| Cone {
        vertex,
        legs: vec![],
    });
    agree("terminal", &brute, found, generic);
    if brute.is_some() {
        check::terminal_object(c, &objects, LIMIT).unwrap();
    }
    let brute = brute::terminal(&op);
    let found = c.initial_object().map(|vertex| Cone {
        vertex,
        legs: vec![],
    });
    let generic = search::terminal_object(&op, bound).map(|vertex| Cone {
        vertex,
        legs: vec![],
    });
    agree("initial", &brute, found, generic);
    if brute.is_some() {
        check::initial_object(c, &objects, LIMIT).unwrap();
    }

    // Products and coproducts of no, one, two and three factors.
    let mut factor_lists: Vec<Vec<u32>> = vec![vec![]];
    factor_lists.extend(objects.iter().map(|&a| vec![a]));
    for &a in &objects {
        for &b in &objects {
            factor_lists.push(vec![a, b]);
        }
    }
    for _ in 0..cap.min(8) {
        let pick = |rng: &mut Rng| objects[rng.below(objects.len()) as usize];
        factor_lists.push(vec![pick(rng), pick(rng), pick(rng)]);
    }
    for factors in &factor_lists {
        let brute = brute::product(c, factors);
        let generic = search::direct_product(c, factors, bound);
        agree("product", &brute, c.direct_product(factors), generic);
        if brute.is_some() {
            check::direct_product(c, factors, &objects, LIMIT).unwrap();
        }
        let brute = brute::product(&op, factors);
        let generic = search::direct_product(&op, factors, bound);
        agree("coproduct", &brute, c.coproduct(factors), generic);
        if brute.is_some() {
            check::coproduct(c, factors, &objects, LIMIT).unwrap();
        }
    }

    // Equalizers and coequalizers of parallel pairs; fiber products of
    // cospans and pushouts of spans.
    let mut parallel = Vec::new();
    let mut cospans = Vec::new();
    let mut spans = Vec::new();
    for f in 0..m {
        for g in 0..m {
            if c.is_parallel(&f, &g) {
                parallel.push([f, g]);
            }
            if c.range(&f) == c.range(&g) {
                cospans.push([f, g]);
            }
            if c.source(&f) == c.source(&g) {
                spans.push([f, g]);
            }
        }
    }
    let sample = |rng: &mut Rng, all: &mut Vec<[u32; 2]>| {
        while all.len() > cap {
            let i = rng.below(all.len()) as usize;
            all.swap_remove(i);
        }
    };
    sample(rng, &mut parallel);
    sample(rng, &mut cospans);
    sample(rng, &mut spans);
    for pair in &parallel {
        let brute = brute::equalizer(c, pair);
        let generic = search::equalizer(c, pair, bound);
        agree("equalizer", &brute, c.equalizer(pair), generic);
        if brute.is_some() {
            check::equalizer(c, pair, &objects, LIMIT).unwrap();
        }
        let brute = brute::equalizer(&op, pair);
        let generic = search::equalizer(&op, pair, bound);
        agree("coequalizer", &brute, c.coequalizer(pair), generic);
        if brute.is_some() {
            check::coequalizer(c, pair, &objects, LIMIT).unwrap();
        }
    }
    for pair in &cospans {
        let brute = brute::fiber_product(c, pair);
        let generic = search::fiber_product(c, pair, bound);
        agree("fiber product", &brute, c.fiber_product(pair), generic);
        if brute.is_some() {
            check::fiber_product(c, pair, &objects, LIMIT).unwrap();
        }
    }
    for pair in &spans {
        let brute = brute::fiber_product(&op, pair);
        let generic = search::fiber_product(&op, pair, bound);
        agree("pushout", &brute, c.pushout(pair), generic);
        if brute.is_some() {
            check::pushout(c, pair, &objects, LIMIT).unwrap();
        }
    }
}

fn finite(c: ValidatedFinCat) -> FiniteCategory {
    FiniteCategory::new(Arc::new(c))
}

fn random_preorder(rng: &mut Rng, n: usize, percent: u32) -> ValidatedFinCat {
    let mut leq = vec![vec![false; n]; n];
    for (a, row) in leq.iter_mut().enumerate() {
        for (b, cell) in row.iter_mut().enumerate() {
            *cell = a == b || rng.below(100) < percent;
        }
    }
    for k in 0..n {
        for a in 0..n {
            for b in 0..n {
                if leq[a][k] && leq[k][b] {
                    leq[a][b] = true;
                }
            }
        }
    }
    ValidatedFinCat::preorder(n, |a, b| leq[a as usize][b as usize]).unwrap()
}

/// A random permutation of `0..n`.
fn shuffle(rng: &mut Rng, n: usize) -> Vec<u32> {
    let mut p: Vec<u32> = (0..n as u32).collect();
    for i in (1..n).rev() {
        p.swap(i, rng.below(i + 1) as usize);
    }
    p
}

/// The monoid of a table with unit 0, its elements renamed at random, so
/// that the unit is not always the first morphism.
fn renamed_monoid(rng: &mut Rng, table: &[Vec<u32>]) -> ValidatedFinCat {
    let p = shuffle(rng, table.len());
    let mut renamed = vec![vec![0; table.len()]; table.len()];
    for (a, row) in table.iter().enumerate() {
        for (b, &ab) in row.iter().enumerate() {
            renamed[p[a] as usize][p[b] as usize] = p[ab as usize];
        }
    }
    ValidatedFinCat::monoid(&renamed, p[0]).unwrap()
}

/// A random table with unit 0 that passes validation (rejection sampling),
/// renamed at random.
fn random_monoid_table(rng: &mut Rng, order: usize) -> Option<ValidatedFinCat> {
    for _ in 0..5000 {
        let table: Vec<Vec<u32>> = (0..order)
            .map(|a| {
                (0..order)
                    .map(|b| match (a, b) {
                        (0, b) => b as u32,
                        (a, 0) => a as u32,
                        _ => rng.below(order),
                    })
                    .collect()
            })
            .collect();
        if ValidatedFinCat::monoid(&table, 0).is_ok() {
            return Some(renamed_monoid(rng, &table));
        }
    }
    None
}

/// The monoid of maps of `points` points generated by random maps (`f ; g`
/// is `f` then `g`), renamed at random.
fn transformation_monoid(rng: &mut Rng, points: usize, generators: usize) -> ValidatedFinCat {
    let mut elements: Vec<Vec<u32>> = vec![(0..points as u32).collect()];
    for _ in 0..generators {
        elements.push((0..points).map(|_| rng.below(points)).collect());
    }
    elements.dedup();
    let mut index: HashMap<Vec<u32>, u32> = HashMap::new();
    elements.retain(|e| {
        let fresh = !index.contains_key(e);
        if fresh {
            index.insert(e.clone(), index.len() as u32);
        }
        fresh
    });
    let mut i = 0;
    while i < elements.len() {
        for j in 0..elements.len() {
            for (a, b) in [(i, j), (j, i)] {
                let product: Vec<u32> = elements[a]
                    .iter()
                    .map(|&x| elements[b][x as usize])
                    .collect();
                if !index.contains_key(&product) {
                    index.insert(product.clone(), elements.len() as u32);
                    elements.push(product);
                }
            }
        }
        i += 1;
    }
    let table: Vec<Vec<u32>> = elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index[&a.iter().map(|&x| b[x as usize]).collect::<Vec<u32>>()])
                .collect()
        })
        .collect();
    renamed_monoid(rng, &table)
}

/// A random category of finite sets (of 0 to 3 points) and maps: the
/// identities and random maps, closed under composition, numbered at
/// random; `None` if the closure has more than `cap` morphisms.
fn random_concrete(
    rng: &mut Rng,
    objects: usize,
    maps: usize,
    cap: usize,
) -> Option<ValidatedFinCat> {
    let sizes: Vec<usize> = (0..objects).map(|_| rng.below(4) as usize).collect();
    let mut arrows: Vec<(u32, u32, Vec<u32>)> = (0..objects)
        .map(|a| (a as u32, a as u32, (0..sizes[a] as u32).collect()))
        .collect();
    let mut index: HashMap<(u32, u32, Vec<u32>), u32> = arrows
        .iter()
        .enumerate()
        .map(|(i, a)| (a.clone(), i as u32))
        .collect();
    let mut add = |arrows: &mut Vec<(u32, u32, Vec<u32>)>, arrow: (u32, u32, Vec<u32>)| {
        if !index.contains_key(&arrow) {
            index.insert(arrow.clone(), arrows.len() as u32);
            arrows.push(arrow);
        }
    };
    for _ in 0..maps {
        let (a, b) = (rng.below(objects), rng.below(objects));
        if sizes[a as usize] > 0 && sizes[b as usize] == 0 {
            continue;
        }
        let images = (0..sizes[a as usize])
            .map(|_| rng.below(sizes[b as usize]))
            .collect();
        add(&mut arrows, (a, b, images));
    }
    let mut i = 0;
    while i < arrows.len() {
        for j in 0..arrows.len() {
            for (f, g) in [(i, j), (j, i)] {
                if arrows[f].1 == arrows[g].0 {
                    let images = arrows[f]
                        .2
                        .iter()
                        .map(|&x| arrows[g].2[x as usize])
                        .collect();
                    let arrow = (arrows[f].0, arrows[g].1, images);
                    add(&mut arrows, arrow);
                }
            }
        }
        if arrows.len() > cap {
            return None;
        }
        i += 1;
    }
    let p = shuffle(rng, arrows.len());
    let mut numbered = arrows.clone();
    for (i, arrow) in arrows.into_iter().enumerate() {
        numbered[p[i] as usize] = arrow;
    }
    let arrows = numbered;
    let index: HashMap<(u32, u32, Vec<u32>), u32> = arrows
        .iter()
        .enumerate()
        .map(|(i, a)| (a.clone(), i as u32))
        .collect();
    let dom = arrows.iter().map(|a| a.0).collect();
    let cod = arrows.iter().map(|a| a.1).collect();
    let identity = (0..objects).map(|a| p[a]).collect();
    Some(
        ValidatedFinCat::from_fn(objects, dom, cod, identity, |f, g| {
            let (f, g) = (&arrows[f as usize], &arrows[g as usize]);
            let images = f.2.iter().map(|&x| g.2[x as usize]).collect();
            index.get(&(f.0, g.1, images)).copied()
        })
        .unwrap(),
    )
}

/// The product category `C × D` (componentwise composition), with
/// `ValidatedFinCat::from_fn`.
fn product_category(c: &ValidatedFinCat, d: &ValidatedFinCat) -> ValidatedFinCat {
    let (oc, od) = (c.object_count() as u32, d.object_count() as u32);
    let (mc, md) = (c.morphism_count() as u32, d.morphism_count() as u32);
    let pair = |f: u32| (f / md, f % md);
    let dom = (0..mc * md)
        .map(|f| {
            let (x, y) = pair(f);
            c.dom(x) * od + d.dom(y)
        })
        .collect();
    let cod = (0..mc * md)
        .map(|f| {
            let (x, y) = pair(f);
            c.cod(x) * od + d.cod(y)
        })
        .collect();
    let identity = (0..oc * od)
        .map(|a| c.identity(a / od) * md + d.identity(a % od))
        .collect();
    ValidatedFinCat::from_fn((oc * od) as usize, dom, cod, identity, |f, g| {
        let ((f1, f2), (g1, g2)) = (pair(f), pair(g));
        Some(c.then(f1, g1)? * md + d.then(f2, g2)?)
    })
    .unwrap()
}

fn cyclic(n: u32) -> ValidatedFinCat {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    ValidatedFinCat::monoid(&table, 0).unwrap()
}

/// The opposite category, built as a category of its own (same morphism
/// numbers).
fn opposite_category(c: &ValidatedFinCat) -> ValidatedFinCat {
    let m = c.morphism_count() as u32;
    let dom = (0..m).map(|f| c.cod(f)).collect();
    let cod = (0..m).map(|f| c.dom(f)).collect();
    let identity = (0..c.object_count() as u32)
        .map(|a| c.identity(a))
        .collect();
    ValidatedFinCat::from_fn(c.object_count(), dom, cod, identity, |f, g| c.then(g, f)).unwrap()
}

/// Objects `a = 0`, `b = 1`, `P = 2`, `T = 3`, and besides identities
/// `λ_1: P → a`, `λ_2: P → b`, `x_1, x_2: T → a`, `y: T → b`, `u, v: T → P`
/// with `u ; λ_1 = v ; λ_1 = x_1` and `u ; λ_2 = v ; λ_2 = y`. Every object
/// has as many morphisms into `P` as cones over `(a, b)`, and `(λ_1, λ_2)`
/// is the only cone from `P` (injective on `End(P) = {id}`), but `u` and
/// `v` give the same cone: there is no product of `a` and `b`.
fn counts_without_product() -> ValidatedFinCat {
    // Morphisms: 0..4 identities, 4 λ_1, 5 λ_2, 6 x_1, 7 x_2, 8 y, 9 u, 10 v.
    let dom = vec![0, 1, 2, 3, 2, 2, 3, 3, 3, 3, 3];
    let cod = vec![0, 1, 2, 3, 0, 1, 0, 0, 1, 2, 2];
    let (d, c) = (dom.clone(), cod.clone());
    ValidatedFinCat::from_fn(4, dom, cod, vec![0, 1, 2, 3], move |f, g| match (f, g) {
        (f, g) if f < 4 && d[g as usize] == f => Some(g),
        (f, g) if g < 4 && c[f as usize] == g => Some(f),
        (9 | 10, 4) => Some(6),
        (9 | 10, 5) => Some(8),
        _ => None,
    })
    .unwrap()
}

#[test]
fn right_counts_are_not_enough() {
    let c = finite(counts_without_product());
    let objects = objects_of(&c);
    assert_eq!(brute::product(&c, &[0, 1]), None);
    assert!(matches!(
        c.direct_product(&[0, 1]),
        Err(Error::DoesNotExist(_))
    ));
    assert!(matches!(
        search::direct_product(&c, &[0, 1], LIMIT),
        Err(Error::DoesNotExist(_))
    ));
    // The cone from P passes the counts, fails uniqueness at T.
    let cone = Cone {
        vertex: 2,
        legs: vec![4, 5],
    };
    let universal = |t: &u32, tau: &[u32]| search::universal_morphism(&c, &cone, t, tau, LIMIT);
    let condition = ConeCondition::product(&[0, 1]);
    fails_with(
        check::universal_cone(
            &c,
            &cone,
            condition.ends(),
            &|family| condition.is_cone(&c, family),
            &universal,
            &objects,
            LIMIT,
        ),
        "uniqueness",
    );
    // Dually, no coproduct in the opposite category.
    let op = finite(opposite_category(c.category()));
    assert!(matches!(op.coproduct(&[0, 1]), Err(Error::DoesNotExist(_))));
    compare_everything(&c, &mut Rng(17), 100);
    compare_everything(&op, &mut Rng(18), 100);
}

/// Limits in `C` are colimits in `C^op` built as a category of its own, so
/// the search in the opposite (`FiniteCategory`'s colimits) agrees with
/// the search in the category.
#[test]
fn colimits_are_limits_in_the_opposite() {
    let mut rng = Rng(19);
    let mut built = 0;
    while built < 30 {
        let objects = 1 + rng.below(5) as usize;
        let maps = rng.below(9) as usize;
        let Some(c) = random_concrete(&mut rng, objects, maps, 40) else {
            continue;
        };
        built += 1;
        let op = finite(opposite_category(&c));
        let c = finite(c);
        let m = c.category().morphism_count() as u32;
        assert_eq!(c.terminal_object().ok(), op.initial_object().ok());
        assert_eq!(c.initial_object().ok(), op.terminal_object().ok());
        for a in c.objects() {
            for b in c.objects() {
                assert_eq!(c.direct_product(&[a, b]).ok(), op.coproduct(&[a, b]).ok());
                assert_eq!(c.coproduct(&[a, b]).ok(), op.direct_product(&[a, b]).ok());
            }
        }
        for f in 0..m {
            for g in 0..m {
                if c.is_parallel(&f, &g) {
                    assert_eq!(c.equalizer(&[f, g]).ok(), op.coequalizer(&[f, g]).ok());
                    assert_eq!(c.coequalizer(&[f, g]).ok(), op.equalizer(&[f, g]).ok());
                }
                if c.range(&f) == c.range(&g) {
                    assert_eq!(c.fiber_product(&[f, g]).ok(), op.pushout(&[f, g]).ok());
                }
                if c.source(&f) == c.source(&g) {
                    assert_eq!(c.pushout(&[f, g]).ok(), op.fiber_product(&[f, g]).ok());
                }
            }
        }
    }
}

/// All maps of `n` points, numbered in lexicographic order of their images
/// (so the unit is not the first morphism), `f ; g` being `f` then `g`.
fn full_transformation_monoid(n: u32) -> ValidatedFinCat {
    let elements: Vec<Vec<u32>> = (0..n.pow(n))
        .map(|code| (0..n).rev().map(|x| code / n.pow(x) % n).collect())
        .collect();
    let index: HashMap<&Vec<u32>, u32> = elements.iter().zip(0..).collect();
    let table: Vec<Vec<u32>> = elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index[&a.iter().map(|&x| b[x as usize]).collect::<Vec<u32>>()])
                .collect()
        })
        .collect();
    let unit = index[&(0..n).collect::<Vec<u32>>()];
    ValidatedFinCat::monoid(&table, unit).unwrap()
}

/// One-object categories with hundreds of morphisms, where cones from the
/// object are many and the duplicate families are found by hashing.
#[test]
fn larger_monoids_agree_with_brute_force() {
    let mut rng = Rng(20);
    for (c, pairs) in [(full_transformation_monoid(4), 6), (cyclic(150), 3)] {
        let c = finite(c);
        let op = Opposite(c.clone());
        let m = c.category().morphism_count();
        for _ in 0..pairs {
            let pair = [rng.below(m), rng.below(m)];
            let brute = brute::fiber_product(&c, &pair);
            agree(
                "fiber product",
                &brute,
                c.fiber_product(&pair),
                search::fiber_product(&c, &pair, m),
            );
            let brute = brute::fiber_product(&op, &pair);
            agree(
                "pushout",
                &brute,
                c.pushout(&pair),
                search::fiber_product(&op, &pair, m),
            );
            let brute = brute::equalizer(&c, &pair);
            agree(
                "equalizer",
                &brute,
                c.equalizer(&pair),
                search::equalizer(&c, &pair, m),
            );
        }
        // The pullback of a constant map along a permutation: the legs from
        // the object are (τ, the constant), and the first limit cone has τ
        // the unit, after every non-invertible τ before it.
        let n = (m as f64).powf(0.25).round() as u32;
        if n.pow(4) as usize == m {
            let swap = (0..n).fold(0, |code, x| code * n + [1, 0, 2, 3][x as usize]);
            let pair = [0, swap];
            let brute = brute::fiber_product(&c, &pair);
            assert!(brute.is_some());
            agree(
                "fiber product",
                &brute,
                c.fiber_product(&pair),
                search::fiber_product(&c, &pair, m),
            );
            check::fiber_product(&c, &pair, &[0], LIMIT).unwrap();
        }
    }
}

#[test]
fn random_preorders_agree_with_brute_force() {
    let mut rng = Rng(11);
    for round in 0..60 {
        let n = 1 + rng.below(9) as usize;
        let percent = [10, 25, 45][round % 3];
        let c = finite(random_preorder(&mut rng, n, percent));
        compare_everything(&c, &mut rng, 40);
    }
}

#[test]
fn random_monoids_agree_with_brute_force() {
    let mut rng = Rng(12);
    let mut tables = 0;
    for _ in 0..40 {
        let order = 2 + rng.below(4) as usize;
        if let Some(m) = random_monoid_table(&mut rng, order) {
            tables += 1;
            compare_everything(&finite(m), &mut rng, 40);
        }
    }
    assert!(
        tables >= 20,
        "only {tables} random tables passed validation"
    );
    for _ in 0..16 {
        let points = 2 + rng.below(2) as usize;
        let generators = 1 + rng.below(3) as usize;
        let m = transformation_monoid(&mut rng, points, generators);
        compare_everything(&finite(m), &mut rng, 30);
    }
    for n in 1..=6 {
        compare_everything(&finite(cyclic(n)), &mut rng, 40);
    }
}

#[test]
fn random_categories_of_maps_agree_with_brute_force() {
    let mut rng = Rng(13);
    let mut built = 0;
    while built < 60 {
        let objects = 1 + rng.below(5) as usize;
        let maps = rng.below(9) as usize;
        if let Some(c) = random_concrete(&mut rng, objects, maps, 40) {
            built += 1;
            compare_everything(&finite(c), &mut rng, 30);
        }
    }
}

#[test]
fn product_categories_agree_with_brute_force() {
    let mut rng = Rng(14);
    for _ in 0..8 {
        let (n, k) = (1 + rng.below(3) as usize, 1 + rng.below(3) as usize);
        let p = random_preorder(&mut rng, n, 30);
        let q = random_preorder(&mut rng, k, 30);
        compare_everything(&finite(product_category(&p, &q)), &mut rng, 30);
    }
    // A preorder times a group: hom-sets of two elements.
    let p = random_preorder(&mut rng, 3, 40);
    compare_everything(&finite(product_category(&p, &cyclic(2))), &mut rng, 30);
}

/// Known answers in larger categories: meets and joins in a subset lattice
/// and in a grid, and limits in groups.
#[test]
fn known_limits_in_larger_categories() {
    let subsets = finite(ValidatedFinCat::preorder(32, |a, b| a & b == a).unwrap());
    let objects = objects_of(&subsets);
    for a in 0..32u32 {
        for b in 0..32u32 {
            assert_eq!(subsets.direct_product(&[a, b]).unwrap().vertex, a & b);
            assert_eq!(subsets.coproduct(&[a, b]).unwrap().vertex, a | b);
        }
    }
    let into = |a: u32, b: u32| subsets.morphisms(&a, &b, LIMIT).unwrap()[0];
    let cospan = [into(0b00111, 0b11111), into(0b01110, 0b11111)];
    assert_eq!(subsets.fiber_product(&cospan).unwrap().vertex, 0b00110);
    check::fiber_product(&subsets, &cospan, &objects, LIMIT).unwrap();
    let span = [into(0b00001, 0b00011), into(0b00001, 0b10001)];
    assert_eq!(subsets.pushout(&span).unwrap().vertex, 0b10011);
    check::pushout(&subsets, &span, &objects, LIMIT).unwrap();
    check::direct_product(&subsets, &[0b10101, 0b01111, 0b11100], &objects, LIMIT).unwrap();
    check::terminal_object(&subsets, &objects, LIMIT).unwrap();
    check::initial_object(&subsets, &objects, LIMIT).unwrap();

    // The grid 6 × 6: products are componentwise minima.
    let chain = ValidatedFinCat::preorder(6, |a, b| a <= b).unwrap();
    let grid = finite(product_category(&chain, &chain));
    for a in 0..36u32 {
        for b in 0..36u32 {
            let meet = (a / 6).min(b / 6) * 6 + (a % 6).min(b % 6);
            let join = (a / 6).max(b / 6) * 6 + (a % 6).max(b % 6);
            assert_eq!(grid.direct_product(&[a, b]).unwrap().vertex, meet);
            assert_eq!(grid.coproduct(&[a, b]).unwrap().vertex, join);
        }
    }

    // In a group: no product of the object with itself (unless trivial),
    // equalizers only of equal pairs, and every fiber product (a groupoid).
    let mut rng = Rng(15);
    for n in [1u32, 2, 5, 12] {
        let g = finite(cyclic(n));
        assert_eq!(g.direct_product(&[0, 0]).is_ok(), n == 1);
        assert_eq!(g.terminal_object().is_ok(), n == 1);
        for _ in 0..10 {
            let (f, h) = (rng.below(n as usize), rng.below(n as usize));
            assert_eq!(g.equalizer(&[f, h]).is_ok(), f == h);
            assert_eq!(g.coequalizer(&[f, h]).is_ok(), f == h);
            check::fiber_product(&g, &[f, h], &[0], LIMIT).unwrap();
            check::pushout(&g, &[f, h], &[0], LIMIT).unwrap();
        }
    }
}

/// The generic search with a condition that has a leg without an
/// equation: the product of an equalizer with an object.
#[test]
fn conditions_with_free_legs() {
    let mut rng = Rng(16);
    let mut built = 0;
    while built < 20 {
        let Some(c) = random_concrete(&mut rng, 3, 5, 30) else {
            continue;
        };
        built += 1;
        let c = finite(c);
        let m = c.category().morphism_count() as u32;
        for f in 0..m {
            for g in 0..m {
                if !c.is_parallel(&f, &g) {
                    continue;
                }
                for x in c.objects() {
                    let condition =
                        ConeCondition::new(&c, vec![c.source(&f), x], vec![(0, f), (0, g)])
                            .unwrap();
                    let found = search::limit(&c, &condition, LIMIT).unwrap();
                    let brute = brute::limit(&c, &[c.source(&f), x], &|family| {
                        c.source(&family[0]) == c.source(&family[1])
                            && c.pre_compose(&family[0], &f).unwrap()
                                == c.pre_compose(&family[0], &g).unwrap()
                    });
                    assert_eq!(found, brute);
                    if let Some(cone) = found {
                        let universal = |t: &u32, tau: &[u32]| {
                            search::universal_morphism(&c, &cone, t, tau, LIMIT)
                        };
                        check::universal_cone(
                            &c,
                            &cone,
                            condition.ends(),
                            &|family| condition.is_cone(&c, family),
                            &universal,
                            &c.objects(),
                            LIMIT,
                        )
                        .unwrap();
                    }
                }
            }
        }
    }
}

#[test]
fn search_rejects_bad_input() {
    let c = finite(ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap());
    let m = c.category().morphism_count() as u32;
    assert!(matches!(
        c.direct_product(&[0, 3]),
        Err(Error::NotWellDefined(_))
    ));
    assert!(matches!(c.equalizer(&[m]), Err(Error::NotWellDefined(_))));
    assert!(matches!(c.equalizer(&[]), Err(Error::NotParallel)));
    assert!(matches!(c.fiber_product(&[]), Err(Error::NotADiagram)));
    let (id0, id1) = (c.identity_morphism(&0), c.identity_morphism(&1));
    assert!(matches!(c.equalizer(&[id0, id1]), Err(Error::NotParallel)));
    assert!(matches!(
        c.fiber_product(&[id0, id1]),
        Err(Error::NotADiagram)
    ));
    assert!(matches!(
        c.morphisms(&0, &7, LIMIT),
        Err(Error::NotWellDefined(_))
    ));
    // Universal morphisms of families that are not cones.
    let product = c.direct_product(&[1, 2]).unwrap();
    assert_eq!(product.vertex, 1);
    let to = |a: u32, b: u32| c.morphisms(&a, &b, LIMIT).unwrap()[0];
    assert!(matches!(
        c.universal_morphism_into_direct_product(&product, &0, &[to(0, 1)]),
        Err(Error::NotACone)
    ));
    assert!(matches!(
        c.universal_morphism_into_direct_product(&product, &0, &[to(0, 1), to(0, 1)]),
        Err(Error::NotACone)
    ));
    assert_eq!(
        c.universal_morphism_into_direct_product(&product, &0, &[to(0, 1), to(0, 2)])
            .unwrap(),
        to(0, 1)
    );
    // A cone has its legs into the ends, out of one object.
    let condition = ConeCondition::product(&[1, 2]);
    assert!(condition.is_cone(&c, &[to(0, 1), to(0, 2)]));
    assert!(!condition.is_cone(&c, &[to(0, 1), to(0, 1)]));
    assert!(!condition.is_cone(&c, &[to(0, 1), to(1, 2)]));
    assert!(!condition.is_cone(&c, &[to(0, 1)]));
    // In BC3, 1 ; f = 1 ; g fails for f ≠ g.
    let bc3 = finite(cyclic(3));
    let e = bc3.equalizer(&[1, 1]).unwrap();
    assert!(matches!(
        bc3.universal_morphism_into_equalizer(&[1, 2], &e, &0),
        Err(Error::NotACone)
    ));
    assert!(matches!(
        bc3.universal_morphism_into_fiber_product(&[1, 2], &e, &[0, 0]),
        Err(Error::NotACone)
    ));
    assert!(matches!(
        ConeCondition::new(&bc3, vec![0], vec![(1, 0)]),
        Err(Error::OutOfRange { .. })
    ));
}

fn fails_with(result: Result<()>, expected: &str) {
    match result {
        Err(Error::UniversalPropertyFails(what)) => {
            assert!(
                what.contains(expected),
                "expected {expected:?}, got {what:?}"
            )
        }
        other => panic!("expected a failure with {expected:?}, got {other:?}"),
    }
}

fn map(source: usize, range: usize, images: &[u32]) -> FinMap {
    FinMap::new(source, range, images.to_vec()).unwrap()
}

/// The checks reject each way a limit or its universal morphism can be
/// wrong, with the failure named.
#[test]
fn checks_reject_wrong_limits() {
    let any = |_: &[FinMap]| true;
    let product = FinSets.direct_product(&[2, 2]).unwrap();
    let real = |test: &usize, tau: &[FinMap]| {
        FinSets.universal_morphism_into_direct_product(&product, test, tau)
    };
    let check_product =
        |cone: &Cone<usize, FinMap>, universal: &check::Universal<'_, FinSets>, tests: &[usize]| {
            check::universal_cone(&FinSets, cone, &[2, 2], &any, universal, tests, LIMIT)
        };
    check_product(&product, &real, &[0, 1, 2, 3]).unwrap();

    // Not injective, found by hashing positions (125 maps 3 → 5, 8 + 8
    // listed maps into the factors) and pairwise (5 maps 1 → 5).
    let five = Cone {
        vertex: 5usize,
        legs: vec![map(5, 2, &[0, 0, 1, 1, 0]), map(5, 2, &[0, 1, 0, 1, 0])],
    };
    fails_with(check_product(&five, &real, &[3]), "uniqueness");
    fails_with(check_product(&five, &real, &[1]), "uniqueness");
    // Too few morphisms: three points with jointly injective legs.
    let three = Cone {
        vertex: 3usize,
        legs: vec![map(3, 2, &[0, 1, 1]), map(3, 2, &[0, 0, 1])],
    };
    fails_with(check_product(&three, &real, &[1]), "existence");
    // The legs to the wrong objects, or not out of the vertex.
    fails_with(
        check::universal_cone(&FinSets, &product, &[2, 3], &any, &real, &[1], LIMIT),
        "the legs do not go",
    );
    let wrong_source = Cone {
        vertex: 3usize,
        legs: product.legs.clone(),
    };
    fails_with(
        check_product(&wrong_source, &real, &[1]),
        "the legs do not go",
    );
    // A universal morphism that is not the preimage, one with the wrong
    // ends, one that fails, one that accepts a non-cone.
    let constant = |test: &usize, _: &[FinMap]| Ok(FinMap::new(*test, 4, vec![0; *test]).unwrap());
    fails_with(check_product(&product, &constant, &[1]), "u ; legs ≠ τ");
    let wrong_ends =
        |test: &usize, _: &[FinMap]| Ok(FinMap::new(*test, 5, vec![0; *test]).unwrap());
    fails_with(
        check_product(&product, &wrong_ends, &[1]),
        "does not go from the test object",
    );
    let failing = |_: &usize, _: &[FinMap]| Err(Error::NotACone);
    fails_with(check_product(&product, &failing, &[1]), "is an error");
    let f = map(2, 2, &[0, 1]);
    let g = map(2, 2, &[1, 0]);
    let equalizer = FinSets.equalizer(&[f.clone(), g.clone()]).unwrap();
    let condition = ConeCondition::equalizer(&FinSets, &[f.clone(), g.clone()]).unwrap();
    let is_cone = |family: &[FinMap]| condition.is_cone(&FinSets, family);
    let lenient = |test: &usize, _: &[FinMap]| Ok(FinSets.identity_morphism(test));
    fails_with(
        check::universal_cone(
            &FinSets,
            &equalizer,
            &[2],
            &is_cone,
            &lenient,
            &[0, 1],
            LIMIT,
        ),
        "not a cone has a universal morphism",
    );
    // Legs that are not a cone: the identity does not equalize f and g.
    let identity = Cone {
        vertex: 2usize,
        legs: vec![FinSets.identity_morphism(&2)],
    };
    let real_eq = |_: &usize, tau: &[FinMap]| {
        FinSets.universal_morphism_into_equalizer(&[f.clone(), g.clone()], &equalizer, &tau[0])
    };
    fails_with(
        check::universal_cone(&FinSets, &identity, &[2], &is_cone, &real_eq, &[1], LIMIT),
        "do not form a cone",
    );
    // Not injective, found pairwise (one leg: 3 maps 1 → 3, 3 listed
    // maps into the end): an equalizer of f = f "embedded" by a
    // non-injective map.
    let h = map(3, 2, &[0, 1, 1]);
    let collapse = Cone {
        vertex: 3usize,
        legs: vec![map(3, 3, &[0, 0, 1])],
    };
    let trivial = ConeCondition::equalizer(&FinSets, &[h.clone(), h.clone()]).unwrap();
    let is_trivial_cone = |family: &[FinMap]| trivial.is_cone(&FinSets, family);
    let into_collapse =
        |test: &usize, _: &[FinMap]| Ok(FinMap::new(*test, 3, vec![0; *test]).unwrap());
    fails_with(
        check::universal_cone(
            &FinSets,
            &collapse,
            &[3],
            &is_trivial_cone,
            &into_collapse,
            &[1],
            LIMIT,
        ),
        "uniqueness",
    );
    // A cone condition that is not stable under precomposition (a
    // bijection 2 → 2), so u ; legs leaves the cones.
    let bijective =
        |family: &[FinMap]| family[0].source() == 2 && FinSets.is_isomorphism(&family[0]).unwrap();
    fails_with(
        check::universal_cone(&FinSets, &identity, &[2], &bijective, &real_eq, &[1], LIMIT),
        "is not a cone",
    );
    // A vertex that is not terminal in a finite category, and a lower bound
    // that is not the meet.
    let subsets = finite(ValidatedFinCat::preorder(8, |a, b| a & b == a).unwrap());
    let objects = objects_of(&subsets);
    let to = |a: u32, b: u32| subsets.morphisms(&a, &b, LIMIT).unwrap()[0];
    let not_terminal = Cone {
        vertex: 3u32,
        legs: vec![],
    };
    let into_three = |t: &u32, _: &[u32]| {
        subsets
            .morphisms(t, &3, LIMIT)?
            .first()
            .copied()
            .ok_or(Error::NotACone)
    };
    fails_with(
        check::universal_cone(
            &subsets,
            &not_terminal,
            &[],
            &|_| true,
            &into_three,
            &objects,
            LIMIT,
        ),
        "existence",
    );
    let lower = Cone {
        vertex: 0b001u32,
        legs: vec![to(0b001, 0b011), to(0b001, 0b111)],
    };
    let product_condition = ConeCondition::product(&[0b011, 0b111]);
    let universal =
        |t: &u32, tau: &[u32]| search::universal_morphism(&subsets, &lower, t, tau, LIMIT);
    fails_with(
        check::universal_cone(
            &subsets,
            &lower,
            product_condition.ends(),
            &|family| product_condition.is_cone(&subsets, family),
            &universal,
            &objects,
            LIMIT,
        ),
        "existence",
    );
}

/// Finite sets with one composite or one identity changed, to see the axiom
/// check fail.
#[derive(Clone, Debug)]
struct Broken {
    swap_twice: bool,
    identity_of_two: bool,
    listing: bool,
}

impl Category for Broken {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source()
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range()
    }
    fn identity_morphism(&self, a: &usize) -> FinMap {
        if self.identity_of_two && *a == 2 {
            map(2, 2, &[1, 0])
        } else {
            FinSets.identity_morphism(a)
        }
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        let swap = map(2, 2, &[1, 0]);
        if self.swap_twice && *f == swap && *g == swap {
            return Ok(swap);
        }
        FinSets.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &FinMap, g: &FinMap) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        FinSets.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        FinSets.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for Broken {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        let mut out = FinSets.morphisms(a, b, limit)?;
        if self.listing && (*a, *b) == (1, 2) {
            out.push(map(1, 3, &[2]));
        }
        Ok(out)
    }
}

#[test]
fn axiom_check_rejects_broken_categories() {
    let fine = Broken {
        swap_twice: false,
        identity_of_two: false,
        listing: false,
    };
    check::category_axioms(&fine, &[0, 1, 2, 3], LIMIT).unwrap();
    let expect = |c: Broken, what: &str| match check::category_axioms(&c, &[0, 1, 2], LIMIT) {
        Err(Error::AxiomFails(message)) => {
            assert!(message.contains(what), "expected {what:?}, got {message:?}")
        }
        other => panic!("expected {what:?}, got {other:?}"),
    };
    // swap ; swap = swap breaks associativity: (c ; swap) ; swap = c but
    // c ; (swap ; swap) = c ; swap for a constant c.
    expect(
        Broken {
            swap_twice: true,
            ..fine.clone()
        },
        "associativity",
    );
    expect(
        Broken {
            identity_of_two: true,
            ..fine.clone()
        },
        "identity law",
    );
    expect(
        Broken {
            listing: true,
            ..fine
        },
        "a listed morphism",
    );
}
