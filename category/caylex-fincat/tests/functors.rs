//! Functors, natural transformations and copresheaves on finite categories:
//! the laws by definition, full/faithful/essentially surjective against
//! known cases, and the constructions against their universal properties
//! (Yoneda, `Σ_F ⊣ Δ_F ⊣ Π_F` by counting natural transformations, limits
//! and colimits as Kan extensions to the terminal category) and against
//! group theory (induction and coinduction along `H ≤ G`).
use caylex_fincat::{Copresheaf, Error, FinFunctor, FinTransformation, ValidatedFinCat};
use std::sync::Arc;

/// `BG` for permutations `elements` (the identity first), with `a ; b` =
/// `a` then `b`.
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
fn s3() -> Vec<Vec<u32>> {
    vec![
        vec![0, 1, 2],
        vec![1, 0, 2],
        vec![0, 2, 1],
        vec![2, 1, 0],
        vec![1, 2, 0],
        vec![2, 0, 1],
    ]
}
fn terminal() -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(1, |_, _| true).unwrap())
}
fn to_terminal(c: &Arc<ValidatedFinCat>) -> FinFunctor {
    FinFunctor::new(
        Arc::clone(c),
        terminal(),
        vec![0; c.object_count()],
        vec![0; c.morphism_count()],
    )
    .unwrap()
}
/// The free category on two parallel arrows `0 ⇉ 1` (copresheaves are
/// graphs): morphisms `id0, id1, s, t`.
fn parallel_pair() -> Arc<ValidatedFinCat> {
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
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn map(&mut self, from: usize, to: usize) -> Vec<u32> {
        (0..from).map(|_| self.below(to)).collect()
    }
}
/// A random graph (copresheaf on the parallel pair).
fn graph(c: &Arc<ValidatedFinCat>, rng: &mut Rng, v: usize, e: usize) -> Copresheaf {
    let (s, t) = (rng.map(e, v), rng.map(e, v));
    Copresheaf::extend(Arc::clone(c), vec![e, v], &[2, 3], vec![s, t]).unwrap()
}
/// The `G`-set of `G = S3` on `k` copies of a transitive action given by
/// generator images (generators are elements 1 and 4 of `s3()`).
fn s3_set(c: &Arc<ValidatedFinCat>, actions: &[(usize, Vec<u32>, Vec<u32>)]) -> Copresheaf {
    let mut size = 0;
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for (n, x, y) in actions {
        a.extend(x.iter().map(|&p| p + size as u32));
        b.extend(y.iter().map(|&p| p + size as u32));
        size += n;
    }
    Copresheaf::extend(Arc::clone(c), vec![size], &[1, 4], vec![a, b]).unwrap()
}
fn count(x: &Copresheaf, y: &Copresheaf) -> usize {
    x.homomorphisms(y, 1 << 20).unwrap().len()
}

#[test]
fn functor_laws_and_rejections() {
    let g = group(&s3());
    let id = FinFunctor::identity(Arc::clone(&g));
    // Conjugation by the transposition (element 1): an automorphism of BS3.
    let generators = g.generating_set();
    let conj = |x: u32| {
        let t = 1;
        g.then(g.then(t, x).unwrap(), t).unwrap()
    };
    let images: Vec<u32> = generators.iter().map(|&s| conj(s)).collect();
    let f =
        FinFunctor::extend(Arc::clone(&g), Arc::clone(&g), vec![0], generators, &images).unwrap();
    assert!(f.is_isomorphism() && f.is_equivalence().unwrap());
    assert_eq!(
        f.then(&f).unwrap(),
        id,
        "conjugation by an involution is an involution"
    );
    assert_eq!(id.then(&f).unwrap(), f);
    // A map that is not a homomorphism.
    let mut bad: Vec<u32> = (0..6).collect();
    bad.swap(1, 2);
    bad.swap(4, 5);
    let swapped_once = {
        let mut m: Vec<u32> = (0..6).collect();
        m.swap(1, 4);
        m
    };
    assert!(matches!(
        FinFunctor::new(Arc::clone(&g), Arc::clone(&g), vec![0], swapped_once),
        Err(Error::FunctorComposite { .. }) | Err(Error::FunctorIdentity { .. })
    ));
    // The trivial functor BS3 → 1 is full, not faithful; 1 → BS3 is
    // faithful, not full.
    let to_one = to_terminal(&g);
    assert!(
        to_one.is_full() && !to_one.is_faithful() && to_one.is_essentially_surjective().unwrap()
    );
    let from_one = FinFunctor::new(terminal(), Arc::clone(&g), vec![0], vec![0]).unwrap();
    assert!(from_one.is_faithful() && !from_one.is_full());
    let _ = bad;
}

/// The inclusion of a skeleton is an equivalence, and so is the collapse
/// of a connected groupoid onto its vertex group; neither is an
/// isomorphism unless the categories are.
#[test]
fn equivalences() {
    // The connected groupoid on 3 objects with vertex group C2.
    let k = 3usize;
    let id = |a: usize, x: usize, b: usize| ((a * k + b) * 2 + x) as u32;
    let (mut dom, mut cod) = (vec![], vec![]);
    for a in 0..k {
        for b in 0..k {
            for _ in 0..2 {
                dom.push(a as u32);
                cod.push(b as u32);
            }
        }
    }
    let groupoid = Arc::new(
        ValidatedFinCat::from_fn(
            k,
            dom,
            cod,
            (0..k).map(|a| id(a, 0, a)).collect(),
            |f, g| {
                let (f, g) = (f as usize, g as usize);
                let ((a, b), x) = ((f / 2 / k, f / 2 % k), f % 2);
                let ((b2, c), y) = ((g / 2 / k, g / 2 % k), g % 2);
                (b == b2).then(|| id(a, (x + y) % 2, c))
            },
        )
        .unwrap(),
    );
    let c2 = Arc::new(ValidatedFinCat::monoid(&[vec![0, 1], vec![1, 0]], 0).unwrap());
    let collapse = FinFunctor::new(
        Arc::clone(&groupoid),
        Arc::clone(&c2),
        vec![0; k],
        (0..groupoid.morphism_count() as u32)
            .map(|f| f % 2)
            .collect(),
    )
    .unwrap();
    assert!(collapse.is_equivalence().unwrap() && !collapse.is_isomorphism());
    let skeleton = groupoid.skeleton().unwrap();
    let inclusion = FinFunctor::new(
        Arc::new(skeleton.category),
        Arc::clone(&groupoid),
        skeleton.representatives.clone(),
        skeleton.morphisms.clone(),
    )
    .unwrap();
    assert!(inclusion.is_equivalence().unwrap());
    // Including only one object of a two-object discrete category is not
    // essentially surjective.
    let discrete = Arc::new(ValidatedFinCat::preorder(2, |a, b| a == b).unwrap());
    let point = FinFunctor::new(terminal(), Arc::clone(&discrete), vec![0], vec![0]).unwrap();
    assert!(point.is_full() && point.is_faithful() && !point.is_essentially_surjective().unwrap());
}

/// Natural transformations between functors `1 → BS3` are elements, between
/// endofunctors of `BS3` they are intertwiners; the laws hold.
#[test]
fn transformations() {
    let g = group(&s3());
    let id = FinFunctor::identity(Arc::clone(&g));
    // α: 1 ⇒ 1 with component z is natural iff z is central: only e in S3.
    let central: Vec<u32> = (0..6)
        .filter(|&z| FinTransformation::new(id.clone(), id.clone(), vec![z]).is_ok())
        .collect();
    assert_eq!(central, vec![0]);
    assert!(matches!(
        FinTransformation::new(id.clone(), id.clone(), vec![1]),
        Err(Error::NaturalityFails { .. })
    ));
    // Conjugation c_t: 1 ⇒ c (c(x) = t x t) has component t.
    let generators = g.generating_set();
    let conj = |x: u32| g.then(g.then(1, x).unwrap(), 1).unwrap();
    let c = FinFunctor::extend(
        Arc::clone(&g),
        Arc::clone(&g),
        vec![0],
        generators,
        &generators.iter().map(|&s| conj(s)).collect::<Vec<_>>(),
    )
    .unwrap();
    let alpha = FinTransformation::new(id.clone(), c.clone(), vec![1]).unwrap();
    assert!(alpha.is_isomorphism());
    let beta = FinTransformation::new(c.clone(), id.clone(), vec![1]).unwrap();
    assert_eq!(
        alpha.then(&beta).unwrap(),
        FinTransformation::identity(id.clone())
    );
    // Interchange: (α * β) computed both ways agrees.
    let one = FinTransformation::identity(c.clone());
    let h1 = alpha.horizontal(&one).unwrap();
    let h2 = alpha
        .whisker_after(&c)
        .unwrap()
        .then(&FinTransformation::identity(c.then(&c).unwrap()))
        .unwrap();
    assert_eq!(h1.components(), h2.components());
    let via_other = FinTransformation::new(
        id.then(&c).unwrap(),
        c.then(&c).unwrap(),
        alpha
            .whisker_before(&id)
            .unwrap()
            .whisker_after(&c)
            .unwrap()
            .components()
            .to_vec(),
    )
    .unwrap();
    assert_eq!(via_other.components(), h1.components());
}

/// Yoneda: natural transformations `C(a, -) ⇒ X` are the elements of
/// `X(a)`; the category of elements of the terminal copresheaf is `C`.
#[test]
fn yoneda_and_elements() {
    let mut rng = Rng(5);
    let pp = parallel_pair();
    let chain = Arc::new(ValidatedFinCat::preorder(4, |a, b| a <= b).unwrap());
    let g = group(&s3());
    for c in [&pp, &chain, &g] {
        for _ in 0..4 {
            let x = match c.object_count() {
                2 => graph(c, &mut rng, 3, 4),
                4 => {
                    // The chain is free on the arrows a → a + 1.
                    let sizes = vec![2, 3, 1, 2];
                    let gens: Vec<u32> = (0..c.morphism_count() as u32)
                        .filter(|&f| c.cod(f) == c.dom(f) + 1)
                        .collect();
                    let maps = gens
                        .iter()
                        .map(|&s| rng.map(sizes[c.dom(s) as usize], sizes[c.cod(s) as usize]))
                        .collect();
                    Copresheaf::extend(Arc::clone(c), sizes, &gens, maps).unwrap()
                }
                _ => s3_set(
                    c,
                    &[(3, vec![1, 0, 2], vec![1, 2, 0]), (1, vec![0], vec![0])],
                ),
            };
            for a in 0..c.object_count() as u32 {
                let rep = Copresheaf::representable(Arc::clone(c), a);
                assert_eq!(count(&rep, &x), x.size(a), "Yoneda at {a}");
            }
            let elements = x.elements().unwrap();
            assert_eq!(
                elements.category.object_count(),
                x.sizes().iter().sum::<usize>()
            );
        }
        let elements = Copresheaf::terminal(Arc::clone(c)).elements().unwrap();
        assert!(elements.projection.is_isomorphism());
    }
}

/// `Σ_F ⊣ Δ_F ⊣ Π_F` by counting natural transformations, units and
/// counits natural, and `colim = Σ_!`, `lim = Π_!` along `C → 1`.
#[test]
fn kan_extensions_are_adjoint() {
    let mut rng = Rng(9);
    let pp = parallel_pair();
    let discrete = Arc::new(ValidatedFinCat::preorder(2, |a, b| a == b).unwrap());
    // The inclusion of the two objects of the parallel pair.
    let objects = FinFunctor::new(
        Arc::clone(&discrete),
        Arc::clone(&pp),
        vec![0, 1],
        vec![0, 1],
    )
    .unwrap();
    // The parallel pair onto the walking arrow 0 → 1 (s, t ↦ the arrow).
    let arrow = Arc::new(ValidatedFinCat::preorder(2, |a, b| a <= b).unwrap());
    let merge = FinFunctor::new(
        Arc::clone(&pp),
        Arc::clone(&arrow),
        vec![0, 1],
        vec![0, 2, 1, 1],
    )
    .unwrap();
    let functors = [objects, merge, to_terminal(&pp)];
    for f in &functors {
        for _ in 0..3 {
            let x = match f.source().object_count() {
                2 if f.source().morphism_count() == 2 => Copresheaf::new(
                    Arc::clone(f.source()),
                    vec![2, 1],
                    vec![vec![0, 1], vec![0]],
                )
                .unwrap(),
                _ => graph(f.source(), &mut rng, 2, 2),
            };
            let y = random_on(f.target(), &mut rng);
            let (sigma, unit) = x.left_kan(f).unwrap();
            let (pi, counit) = x.right_kan(f, 1 << 20).unwrap();
            let delta_y = y.pullback(f).unwrap();
            assert_eq!(count(&sigma, &y), count(&x, &delta_y), "Σ ⊣ Δ");
            assert_eq!(count(&delta_y, &x), count(&y, &pi), "Δ ⊣ Π");
            assert!(
                x.is_natural(&sigma.pullback(f).unwrap(), &unit),
                "unit natural"
            );
            assert!(
                pi.pullback(f).unwrap().is_natural(&x, &counit),
                "counit natural"
            );
        }
    }
    // Colimits and limits are Kan extensions to the terminal category.
    for _ in 0..5 {
        let x = graph(&pp, &mut rng, 4, 5);
        let to_one = to_terminal(&pp);
        assert_eq!(x.colimit().size, x.left_kan(&to_one).unwrap().0.size(0));
        assert_eq!(
            x.limit(1 << 20).unwrap().len(),
            x.right_kan(&to_one, 1 << 20).unwrap().0.size(0)
        );
        // For graphs: the colimit is the set of connected components; the
        // limit is the set of loops.
        let loops = (0..x.size(0))
            .filter(|&e| x.map(2)[e] == x.map(3)[e])
            .count();
        assert_eq!(x.limit(1 << 20).unwrap().len(), loops);
    }
}

fn random_on(c: &Arc<ValidatedFinCat>, rng: &mut Rng) -> Copresheaf {
    let gens = c.generating_set();
    let sizes: Vec<usize> = (0..c.object_count())
        .map(|_| 1 + rng.below(2) as usize)
        .collect();
    // Maps from an object to a later one; on the walking arrow and the
    // parallel pair every generator goes from 0 to 1.
    let maps = gens
        .iter()
        .map(|&s| rng.map(sizes[c.dom(s) as usize], sizes[c.cod(s) as usize]))
        .collect();
    Copresheaf::extend(Arc::clone(c), sizes, gens, maps).unwrap()
}

/// Along the inclusion `B C2 → B S3`, `Σ` is induction (`|Σ X| = 3 |X|`) and
/// `Π` coinduction (`|Π X| = |X|^3`); along `1 → B S3`, `Σ` of a point is
/// the regular representation.
#[test]
fn induction_and_coinduction() {
    let g = group(&s3());
    let h = group(&[vec![0, 1, 2], vec![1, 0, 2]]);
    let inclusion = FinFunctor::new(Arc::clone(&h), Arc::clone(&g), vec![0], vec![0, 1]).unwrap();
    for (size, flip) in [(1usize, vec![0u32]), (2, vec![1, 0]), (3, vec![1, 0, 2])] {
        let x = Copresheaf::new(
            Arc::clone(&h),
            vec![size],
            vec![(0..size as u32).collect(), flip],
        )
        .unwrap();
        assert_eq!(x.left_kan(&inclusion).unwrap().0.size(0), 3 * size);
        assert_eq!(
            x.right_kan(&inclusion, 1 << 20).unwrap().0.size(0),
            size.pow(3)
        );
    }
    let point = FinFunctor::new(terminal(), Arc::clone(&g), vec![0], vec![0]).unwrap();
    let one = Copresheaf::terminal(terminal());
    let regular = one.left_kan(&point).unwrap().0;
    assert_eq!(regular.size(0), 6);
    // The regular representation is free: no non-identity element fixes a
    // point.
    assert!((1..6).all(|z| (0..6).all(|x| regular.map(z)[x] != x as u32)));
}
