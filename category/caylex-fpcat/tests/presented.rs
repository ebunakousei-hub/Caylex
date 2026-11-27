//! Finitely presented categories against known values and against
//! independent algorithms: Knuth–Bendix normal forms against Todd–Coxeter
//! enumeration, both against the finite category a presentation was made
//! from, hom-set cardinalities of infinite categories against counting, and
//! `Σ_F` by Todd–Coxeter against `Σ_F` by the colimit formula of
//! `caylex-fincat`, with `Σ_F ⊣ Δ_F` by counting natural transformations.
use caylex_core::GroupOrder;
use caylex_cset::{Budget, CSetData, Path, Schema, ValidatedCSet};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use caylex_fpcat::{
    Error, HomSize, Limits, Presentation, PresentedFunctor, Rewriting, enumerate_category,
    representable,
};
use std::sync::Arc;

/// A presentation with `objects` objects, generators `(dom, cod)` and
/// equations `(start, lhs, rhs)` as generator indices.
fn present(
    objects: usize,
    generators: &[(usize, usize)],
    equations: &[(usize, &[usize], &[usize])],
) -> Arc<Presentation> {
    let mut b = Schema::builder();
    let obs: Vec<_> = (0..objects).map(|a| b.object(format!("o{a}"))).collect();
    let gens: Vec<_> = generators
        .iter()
        .enumerate()
        .map(|(i, &(a, c))| b.morphism(format!("g{i}"), obs[a], obs[c]))
        .collect();
    for &(start, l, r) in equations {
        let path = |w: &[usize]| Path::new(obs[start], w.iter().map(|&i| gens[i]));
        b.equation(path(l), path(r));
    }
    Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap())
}
fn complete(p: &Arc<Presentation>) -> Rewriting {
    Rewriting::complete(Arc::clone(p), &Limits::default()).unwrap()
}
fn finite(n: u128) -> HomSize {
    HomSize::Finite(GroupOrder::from_u128(n))
}
fn path(p: &Presentation, start: u32, word: &[u32]) -> Path {
    p.path(start, word).unwrap()
}
/// Knuth–Bendix and Todd–Coxeter give isomorphic finite categories.
fn both_ways(p: &Arc<Presentation>) -> ValidatedFinCat {
    let (by_rewriting, _) = complete(p).to_fincat(1 << 16).unwrap();
    let (by_enumeration, _) = enumerate_category(p, &Limits::default()).unwrap();
    assert!(
        by_rewriting
            .isomorphism_to(&by_enumeration, &Budget::default())
            .unwrap()
            .is_some(),
        "Knuth-Bendix and Todd-Coxeter disagree"
    );
    by_rewriting
}

#[test]
fn monoid_presentations() {
    // ⟨a | a^n = 1⟩ is the cyclic group: |Aut| = φ(n).
    for (n, phi) in [(1usize, 1u32), (5, 4), (12, 4)] {
        let p = present(1, &[(0, 0)], &[(0, &vec![0; n], &[])]);
        let r = complete(&p);
        assert_eq!(r.hom_size(0, 0).unwrap(), finite(n as u128));
        let c = both_ways(&p);
        assert_eq!(
            c.analyze(&Budget::default())
                .unwrap()
                .automorphisms
                .order()
                .to_string(),
            phi.to_string()
        );
    }
    // S3 = ⟨s, t | s² = t² = 1, sts = tst⟩ has 6 elements and Aut(S3) = S3.
    let s3 = present(
        1,
        &[(0, 0), (0, 0)],
        &[
            (0, &[0, 0], &[]),
            (0, &[1, 1], &[]),
            (0, &[0, 1, 0], &[1, 0, 1]),
        ],
    );
    assert_eq!(complete(&s3).hom_size(0, 0).unwrap(), finite(6));
    assert_eq!(
        both_ways(&s3)
            .analyze(&Budget::default())
            .unwrap()
            .automorphisms
            .order()
            .to_string(),
        "6"
    );
    // The idempotent ⟨e | ee = e⟩: two morphisms.
    let idem = present(1, &[(0, 0)], &[(0, &[0, 0], &[0])]);
    assert_eq!(complete(&idem).hom_size(0, 0).unwrap(), finite(2));
    // The free monoid on two letters: 2^(L+1) − 1 words of length ≤ L.
    let free = present(1, &[(0, 0), (0, 0)], &[]);
    let r = complete(&free);
    assert_eq!(r.hom_size(0, 0).unwrap(), HomSize::Infinite);
    assert_eq!(r.morphisms(0, 0, 4, 1000).unwrap().len(), 31);
    // ⟨a, b | ab = ba⟩: normal forms a^i b^j, (L+1)(L+2)/2 of length ≤ L.
    let commutative = present(1, &[(0, 0), (0, 0)], &[(0, &[0, 1], &[1, 0])]);
    let r = complete(&commutative);
    assert_eq!(r.hom_size(0, 0).unwrap(), HomSize::Infinite);
    for l in 0..6 {
        assert_eq!(
            r.morphisms(0, 0, l, 1000).unwrap().len(),
            (l + 1) * (l + 2) / 2
        );
    }
    assert!(
        r.equal(
            &path(&commutative, 0, &[1, 0, 1, 0]),
            &path(&commutative, 0, &[0, 0, 1, 1])
        )
        .unwrap()
    );
    assert!(
        !r.equal(
            &path(&commutative, 0, &[0, 1]),
            &path(&commutative, 0, &[1, 1])
        )
        .unwrap()
    );
    assert!(matches!(r.to_fincat(1000), Err(Error::Infinite)));
    // Completion that runs out of room is an error, not an answer.
    assert!(matches!(
        Rewriting::complete(Arc::clone(&s3), &Limits::default().with_max_rules(1)),
        Err(Error::CompletionLimit { .. })
    ));
    // Every completed system passes its certificate.
    for p in [&s3, &idem, &commutative] {
        complete(p).verify().unwrap();
    }
}

#[test]
fn multi_object_presentations() {
    // The reflexive graph schema: src, tgt: E → V, refl: V → E with
    // refl;src = refl;tgt = id_V. Homs: V→V {id}, V→E {refl}, E→V {src,
    // tgt}, E→E {id, src;refl, tgt;refl}.
    let (v, e) = (0, 1);
    let reflexive = present(
        2,
        &[(e, v), (e, v), (v, e)],
        &[(v, &[2, 0], &[]), (v, &[2, 1], &[])],
    );
    let r = complete(&reflexive);
    let expected = [[1u128, 1], [2, 3]];
    for (a, row) in expected.iter().enumerate() {
        for (b, &n) in row.iter().enumerate() {
            assert_eq!(
                r.hom_size(a as u32, b as u32).unwrap(),
                finite(n),
                "hom({a}, {b})"
            );
        }
    }
    assert_eq!(both_ways(&reflexive).morphism_count(), 7);
    // Injective monotone maps [0], [1], [2] (cofaces): hom([m], [n]) has
    // C(n+1, m+1) elements; 3 + 2 + 3 + 3 = 11 morphisms in all.
    let cofaces = present(
        3,
        &[(0, 1), (0, 1), (1, 2), (1, 2), (1, 2)],
        &[
            (0, &[0, 3], &[0, 2]),
            (0, &[0, 4], &[1, 2]),
            (0, &[1, 4], &[1, 3]),
        ],
    );
    let r = complete(&cofaces);
    assert_eq!(r.hom_size(0, 2).unwrap(), finite(3));
    assert_eq!(r.hom_size(0, 1).unwrap(), finite(2));
    assert_eq!(r.hom_size(2, 0).unwrap(), finite(0));
    assert_eq!(both_ways(&cofaces).morphism_count(), 11);
    // A loop at x and an arrow x → y: x → x and x → y are infinite.
    let looped = present(2, &[(0, 0), (0, 1)], &[]);
    let r = complete(&looped);
    assert_eq!(r.hom_size(0, 0).unwrap(), HomSize::Infinite);
    assert_eq!(r.hom_size(0, 1).unwrap(), HomSize::Infinite);
    assert_eq!(r.hom_size(1, 0).unwrap(), finite(0));
    assert_eq!(r.hom_size(1, 1).unwrap(), finite(1));
    // Todd–Coxeter on an infinite representable runs into its limit.
    let x = looped.schema().object(0).unwrap();
    assert!(matches!(
        representable(&looped, x, &Limits::default().with_max_elements(500)),
        Err(Error::EnumerationLimit { .. })
    ));
    // Finite representables agree with the hom-set sizes.
    let (rep, _) = representable(
        &reflexive,
        reflexive.schema().object(1).unwrap(),
        &Limits::default(),
    )
    .unwrap();
    assert_eq!(rep.data().sizes, vec![2, 3]);
}

/// Presenting a finite category and completing or enumerating the
/// presentation gives the category back.
#[test]
fn finite_categories_round_trip() {
    let table = |elements: &[Vec<u32>]| -> Vec<Vec<u32>> {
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
    };
    let s3 = vec![
        vec![0, 1, 2],
        vec![1, 0, 2],
        vec![0, 2, 1],
        vec![2, 1, 0],
        vec![1, 2, 0],
        vec![2, 0, 1],
    ];
    let categories = [
        ValidatedFinCat::monoid(&table(&s3), 0).unwrap(),
        ValidatedFinCat::preorder(4, |a, b| a <= b).unwrap(),
        ValidatedFinCat::preorder(5, |a, b| a & b == a).unwrap(),
        ValidatedFinCat::preorder(3, |_, _| true).unwrap(),
    ];
    for c in categories {
        let (p, _) = Presentation::of_fincat(&c).unwrap();
        let p = Arc::new(p);
        let back = both_ways(&p);
        let budget = Budget::default();
        assert_eq!(
            c.analyze(&budget).unwrap().canonical_form,
            back.analyze(&budget).unwrap().canonical_form
        );
    }
}

/// The finite category of a complete presentation, the morphism of each
/// generator, and the copresheaf of a C-set over it.
struct Finite {
    category: Arc<ValidatedFinCat>,
    paths: Vec<Path>,
    rewriting: Rewriting,
}
impl Finite {
    fn new(p: &Arc<Presentation>) -> Self {
        let rewriting = complete(p);
        let (category, paths) = rewriting.to_fincat(1 << 16).unwrap();
        Self {
            category: Arc::new(category),
            paths,
            rewriting,
        }
    }
    fn index(&self, path: &Path) -> u32 {
        let nf = self.rewriting.normal_form(path).unwrap();
        self.paths.iter().position(|q| *q == nf).unwrap() as u32
    }
    fn copresheaf(&self, x: &ValidatedCSet) -> Copresheaf {
        let schema = self.rewriting.presentation().schema();
        let maps = self
            .paths
            .iter()
            .map(|path| {
                let size = x.size(path.start);
                (0..size as u32).map(|e| x.follow(path, e)).collect()
            })
            .collect();
        let sizes = schema.objects().map(|a| x.size(a)).collect();
        Copresheaf::new(Arc::clone(&self.category), sizes, maps).unwrap()
    }
    fn cset(&self, y: &Copresheaf) -> ValidatedCSet {
        let p = self.rewriting.presentation();
        let maps = (0..p.generator_count() as u32)
            .map(|g| {
                y.map(self.index(&p.path(p.dom(g).unwrap(), &[g]).unwrap()))
                    .to_vec()
            })
            .collect();
        ValidatedCSet::new(
            Arc::clone(p.schema()),
            CSetData {
                sizes: y.sizes().to_vec(),
                maps,
                attributes: vec![],
            },
        )
        .unwrap()
    }
    /// The functor between finite categories induced by a presented one.
    fn functor(&self, f: &PresentedFunctor, target: &Finite) -> FinFunctor {
        let schema = self.rewriting.presentation().schema();
        let objects = schema
            .objects()
            .map(|a| f.object(a).unwrap().index() as u32)
            .collect();
        let morphisms = self
            .paths
            .iter()
            .map(|path| target.index(&f.apply(path).unwrap()))
            .collect();
        FinFunctor::new(
            Arc::clone(&self.category),
            Arc::clone(&target.category),
            objects,
            morphisms,
        )
        .unwrap()
    }
}

/// Whether `(sigma, unit)` is `Σ_F X` with its unit, given that `sigma` has
/// the cardinalities of `Σ_F X`: the unit is a map of `C`-sets `X → Δ_F Σ`
/// whose image generates `Σ`. Such a `D`-set is a quotient of `Σ_F X` (by
/// the universal property, through the map induced by the unit), and a
/// surjection between finite sets of equal size is a bijection.
fn is_universal(
    f: &PresentedFunctor,
    x: &ValidatedCSet,
    sigma: &ValidatedCSet,
    unit: &[Vec<u32>],
) -> bool {
    let (c, d) = (f.source(), f.target());
    let natural = (0..c.generator_count() as u32).all(|g| {
        let image = f.apply(&c.path(c.dom(g).unwrap(), &[g]).unwrap()).unwrap();
        let map = x.map(c.schema().morphism_id(g as usize).unwrap());
        map.iter().enumerate().all(|(e, &y)| {
            sigma.follow(&image, unit[c.dom(g).unwrap() as usize][e])
                == unit[c.cod(g).unwrap() as usize][y as usize]
        })
    });
    let mut reached: Vec<Vec<bool>> = (0..d.object_count())
        .map(|b| vec![false; sigma.data().sizes[b]])
        .collect();
    let mut stack = Vec::new();
    for (a, elements) in unit.iter().enumerate() {
        let b = f.object(c.schema().object(a).unwrap()).unwrap().index();
        for &e in elements {
            stack.push((b, e));
        }
    }
    while let Some((b, e)) = stack.pop() {
        if std::mem::replace(&mut reached[b][e as usize], true) {
            continue;
        }
        for &g in d.leaving(b as u32).unwrap() {
            let next = sigma.map(d.schema().morphism_id(g as usize).unwrap())[e as usize];
            stack.push((d.cod(g).unwrap() as usize, next));
        }
    }
    natural && reached.iter().flatten().all(|&r| r)
}

/// `Σ_F` by Todd–Coxeter equals `Σ_F` by the colimit formula of
/// `caylex-fincat` (with its unit), both are left adjoint to `Δ_F` (counted
/// against every representable and the terminal copresheaf), and `Δ_F` of
/// the presented functor equals precomposition with the finite one.
#[test]
fn migration_agrees_with_the_finite_formulas() {
    // F: C2 = ⟨a | a² = 1⟩ → C4 = ⟨b | b⁴ = 1⟩, a ↦ b² (Σ is induction).
    let c2 = present(1, &[(0, 0)], &[(0, &[0, 0], &[])]);
    let c4 = present(1, &[(0, 0)], &[(0, &[0, 0, 0, 0], &[])]);
    // G: the walking arrow 0 → 1 into the reflexive graph schema, 0 ↦ E,
    // 1 ↦ V, the arrow ↦ src.
    let arrow = present(2, &[(0, 1)], &[]);
    let (v, e) = (0, 1);
    let reflexive = present(
        2,
        &[(e, v), (e, v), (v, e)],
        &[(v, &[2, 0], &[]), (v, &[2, 1], &[])],
    );
    // H: the idempotent ⟨e | ee = e⟩ into the reflexive graph schema at E,
    // e ↦ src;refl.
    let idem = present(1, &[(0, 0)], &[(0, &[0, 0], &[0])]);
    let cases = [
        (
            c2.clone(),
            c4.clone(),
            vec![0u32],
            vec![path(&c4, 0, &[0, 0])],
        ),
        (
            arrow.clone(),
            reflexive.clone(),
            vec![1, 0],
            vec![path(&reflexive, 1, &[0])],
        ),
        (
            idem.clone(),
            reflexive.clone(),
            vec![1],
            vec![path(&reflexive, 1, &[0, 2])],
        ),
    ];
    let mut state = 3u64;
    let mut below = |n: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % n as u64) as u32
    };
    for (source, target, objects, images) in cases {
        let (fs, ft) = (Finite::new(&source), Finite::new(&target));
        let schema_t = target.schema();
        let f = PresentedFunctor::new(
            Arc::clone(&source),
            &ft.rewriting,
            objects
                .iter()
                .map(|&b| schema_t.object(b as usize).unwrap())
                .collect(),
            images,
        )
        .unwrap();
        let finite_f = fs.functor(&f, &ft);
        let targets: Vec<Copresheaf> = (0..ft.category.object_count() as u32)
            .map(|b| Copresheaf::representable(Arc::clone(&ft.category), b))
            .chain([Copresheaf::terminal(Arc::clone(&ft.category))])
            .collect();
        for _ in 0..6 {
            // A random copresheaf over the finite source, extended from
            // random generator images that satisfy the equations (retried).
            let x = loop {
                let sizes: Vec<usize> = (0..source.object_count())
                    .map(|_| 1 + below(4) as usize)
                    .collect();
                let maps: Vec<Vec<u32>> = (0..source.generator_count() as u32)
                    .map(|g| {
                        let (a, b) = (
                            source.dom(g).unwrap() as usize,
                            source.cod(g).unwrap() as usize,
                        );
                        (0..sizes[a]).map(|_| below(sizes[b])).collect()
                    })
                    .collect();
                let data = CSetData {
                    sizes,
                    maps,
                    attributes: vec![],
                };
                if let Ok(x) = ValidatedCSet::new(Arc::clone(source.schema()), data) {
                    break x;
                }
            };
            let (sigma, unit) = f.pushforward(&x, &Limits::default()).unwrap();
            let xc = fs.copresheaf(&x);
            let (expected, _) = xc.left_kan(&finite_f).unwrap();
            assert_eq!(sigma.data().sizes, expected.sizes(), "|Σ X| differs");
            assert!(
                sigma
                    .isomorphism_to(&ft.cset(&expected), &Budget::default())
                    .unwrap()
                    .is_some(),
                "Σ by Todd-Coxeter and by the colimit formula differ"
            );
            assert!(
                is_universal(&f, &x, &sigma, &unit),
                "the unit is not universal"
            );
            let sigma_c = ft.copresheaf(&sigma);
            for y in &targets {
                let delta = y.pullback(&finite_f).unwrap();
                let homs =
                    |a: &Copresheaf, b: &Copresheaf| a.homomorphisms(b, 1 << 20).unwrap().len();
                assert_eq!(homs(&sigma_c, y), homs(&xc, &delta), "Σ ⊣ Δ fails");
                assert_eq!(
                    fs.copresheaf(&f.pullback(&ft.cset(y)).unwrap()),
                    delta,
                    "Δ differs"
                );
            }
        }
    }
    // Induction C2 → C4 along a ↦ b²: |Σ X| = 2 |X|.
    let fs = Finite::new(&c4);
    let object = vec![c4.schema().object(0).unwrap()];
    let f = PresentedFunctor::new(
        Arc::clone(&c2),
        &fs.rewriting,
        object.clone(),
        vec![path(&c4, 0, &[0, 0])],
    )
    .unwrap();
    let x = ValidatedCSet::new(
        Arc::clone(c2.schema()),
        CSetData {
            sizes: vec![3],
            maps: vec![vec![1, 0, 2]],
            attributes: vec![],
        },
    )
    .unwrap();
    assert_eq!(
        f.pushforward(&x, &Limits::default())
            .unwrap()
            .0
            .data()
            .sizes,
        vec![6]
    );
    // a ↦ b is not a functor C2 → C4 (b² ≠ 1), and endpoints are checked.
    assert!(matches!(
        PresentedFunctor::new(
            Arc::clone(&c2),
            &fs.rewriting,
            object,
            vec![path(&c4, 0, &[0])]
        ),
        Err(Error::FunctorEquation { equation: 0 })
    ));
    let ft = Finite::new(&reflexive);
    assert!(matches!(
        PresentedFunctor::new(
            Arc::clone(&arrow),
            &ft.rewriting,
            vec![
                reflexive.schema().object(1).unwrap(),
                reflexive.schema().object(0).unwrap()
            ],
            vec![path(&reflexive, 0, &[2])],
        ),
        Err(Error::FunctorEndpoints { generator: 0 })
    ));
    // The identity functor and composites.
    let id = PresentedFunctor::identity(Arc::clone(&reflexive));
    let g = PresentedFunctor::new(
        Arc::clone(&arrow),
        &ft.rewriting,
        vec![
            reflexive.schema().object(1).unwrap(),
            reflexive.schema().object(0).unwrap(),
        ],
        vec![path(&reflexive, 1, &[1])],
    )
    .unwrap();
    assert_eq!(g.then(&id).unwrap(), g);
    assert!(matches!(id.then(&g), Err(Error::SchemaMismatch)));
}

/// Into an infinite category, `Σ` along the inclusion of the free monoid on
/// one letter into ⟨a, b | ab = ba⟩ is infinite (the enumeration limit says
/// so); through the collapse to ⟨c | c³ = 1⟩ it is finite.
#[test]
fn migration_with_infinite_categories() {
    let one = present(1, &[(0, 0)], &[]);
    let commutative = present(1, &[(0, 0), (0, 0)], &[(0, &[0, 1], &[1, 0])]);
    let cubic = present(1, &[(0, 0)], &[(0, &[0, 0, 0], &[])]);
    let rc = complete(&commutative);
    let inclusion = PresentedFunctor::new(
        Arc::clone(&one),
        &rc,
        vec![commutative.schema().object(0).unwrap()],
        vec![path(&commutative, 0, &[0])],
    )
    .unwrap();
    let x = ValidatedCSet::new(
        Arc::clone(one.schema()),
        CSetData {
            sizes: vec![2],
            maps: vec![vec![1, 0]],
            attributes: vec![],
        },
    )
    .unwrap();
    assert!(matches!(
        inclusion.pushforward(&x, &Limits::default().with_max_elements(1000)),
        Err(Error::EnumerationLimit { .. })
    ));
    let collapse = PresentedFunctor::new(
        Arc::clone(&commutative),
        &complete(&cubic),
        vec![cubic.schema().object(0).unwrap()],
        vec![path(&cubic, 0, &[0]), path(&cubic, 0, &[0])],
    )
    .unwrap();
    // The composite one → commutative → cubic sends the letter to c.
    let composite = inclusion.then(&collapse).unwrap();
    assert_eq!(
        composite.apply(&path(&one, 0, &[0, 0])).unwrap(),
        path(&cubic, 0, &[0, 0])
    );
    // Along the composite, Σ X is generated by x0, x1 with x0·c = x1 and
    // x1·c = x0. Then x0·c² = x0, so x0·c = x0·c³ = x0 and x1 = x0: one
    // fixed point, although X has two elements.
    let (sigma, unit) = composite.pushforward(&x, &Limits::default()).unwrap();
    assert_eq!(sigma.data().sizes, vec![1]);
    assert!(is_universal(&composite, &x, &sigma, &unit));
}

/// Random presentations: whenever Knuth–Bendix completes, its certificate
/// passes, and when the category is finite, Knuth–Bendix normal forms and
/// Todd–Coxeter enumeration of the representables induce the same
/// partition of random words, and the two finite categories are isomorphic.
/// When it is infinite, the normal forms of length ≤ L listed by
/// `morphisms` are the classes of the words of length ≤ L (a shortlex
/// normal form is a shortest word of its class).
#[test]
fn random_presentations_two_ways() {
    let mut state = 11u64;
    let mut below = move |n: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % n as u64) as usize
    };
    let (mut finite_seen, mut infinite_seen, mut failed) = (0, 0, 0);
    for _ in 0..300 {
        let objects = 1 + below(2);
        let generators: Vec<(usize, usize)> = (0..2 + below(2))
            .map(|_| (below(objects), below(objects)))
            .collect();
        // Words from `start`, following the generators.
        let word = |below: &mut dyn FnMut(usize) -> usize, start: usize, max: usize| {
            let (mut at, mut w) = (start, Vec::new());
            for _ in 0..below(max + 1) {
                let out: Vec<usize> = (0..generators.len())
                    .filter(|&g| generators[g].0 == at)
                    .collect();
                if out.is_empty() {
                    break;
                }
                let g = out[below(out.len())];
                w.push(g);
                at = generators[g].1;
            }
            (w, at)
        };
        let mut equations = Vec::new();
        for _ in 0..1 + below(3) {
            let start = below(objects);
            let (l, end) = word(&mut below, start, 4);
            // A second word with the same endpoints (a few tries).
            if let Some((r, _)) = (0..20)
                .map(|_| word(&mut below, start, 4))
                .find(|(r, e)| *e == end && *r != l)
            {
                equations.push((start, l, r));
            }
        }
        let borrowed: Vec<(usize, &[usize], &[usize])> = equations
            .iter()
            .map(|(s, l, r)| (*s, l.as_slice(), r.as_slice()))
            .collect();
        let p = present(objects, &generators, &borrowed);
        let limits = Limits::default()
            .with_max_rules(200)
            .with_max_elements(20_000);
        let Ok(r) = Rewriting::complete(Arc::clone(&p), &limits) else {
            failed += 1;
            continue;
        };
        r.verify().unwrap();
        if r.is_finite() {
            finite_seen += 1;
            for a in 0..objects {
                let (rep, _) = representable(&p, p.schema().object(a).unwrap(), &limits).unwrap();
                let mut by_element = std::collections::HashMap::new();
                let mut by_normal_form = std::collections::HashMap::new();
                for _ in 0..200 {
                    // An element is identified by its object and its number.
                    let (w, end) = word(&mut below, a, 8);
                    let path = p
                        .path(a as u32, &w.iter().map(|&g| g as u32).collect::<Vec<_>>())
                        .unwrap();
                    let element = (end, rep.follow(&path, 0));
                    let nf = r.normal_form(&path).unwrap();
                    assert_eq!(*by_element.entry(element).or_insert_with(|| nf.clone()), nf);
                    assert_eq!(*by_normal_form.entry(nf).or_insert(element), element);
                }
                let total: usize = rep.data().sizes.iter().sum();
                let counted: u128 = (0..objects as u32)
                    .map(|b| match r.hom_size(a as u32, b).unwrap() {
                        HomSize::Finite(n) => n.to_string().parse::<u128>().unwrap(),
                        HomSize::Infinite => unreachable!(),
                    })
                    .sum();
                assert_eq!(total as u128, counted);
            }
            both_ways(&p);
        } else {
            infinite_seen += 1;
            for a in 0..objects {
                for b in 0..objects {
                    let listed = r.morphisms(a as u32, b as u32, 3, 1 << 16).unwrap();
                    let mut classes = std::collections::HashSet::new();
                    // Every word of length ≤ 3 from a to b, by brute force.
                    let mut frontier = vec![(Vec::<u32>::new(), a)];
                    for _ in 0..=3 {
                        let mut next = Vec::new();
                        for (w, at) in frontier {
                            if at == b {
                                classes
                                    .insert(r.normal_form(&p.path(a as u32, &w).unwrap()).unwrap());
                            }
                            for (g, &(from, to)) in generators.iter().enumerate() {
                                if from == at {
                                    let mut v = w.clone();
                                    v.push(g as u32);
                                    next.push((v, to));
                                }
                            }
                        }
                        frontier = next;
                    }
                    assert_eq!(listed.len(), classes.len(), "hom({a}, {b})");
                    assert!(listed.iter().all(|q| classes.contains(q)));
                }
            }
        }
    }
    assert!(
        finite_seen >= 20 && infinite_seen >= 20,
        "{finite_seen} finite, {infinite_seen} infinite, {failed} not completed"
    );
}

/// The Coxeter group of a Coxeter matrix (`m[i][j]` for `i < j`), as a
/// monoid presentation: `s_i² = 1` and the braid relations
/// `s_i s_j s_i … = s_j s_i s_j …` (`m_ij` letters on each side).
fn coxeter(rank: usize, m: impl Fn(usize, usize) -> usize) -> Arc<Presentation> {
    let generators = vec![(0, 0); rank];
    let mut equations: Vec<(usize, Vec<usize>, Vec<usize>)> = Vec::new();
    for i in 0..rank {
        equations.push((0, vec![i, i], vec![]));
        for j in i + 1..rank {
            let braid = |x, y| {
                (0..m(i, j))
                    .map(|k| if k % 2 == 0 { x } else { y })
                    .collect()
            };
            equations.push((0, braid(i, j), braid(j, i)));
        }
    }
    let borrowed: Vec<(usize, &[usize], &[usize])> = equations
        .iter()
        .map(|(s, l, r)| (*s, l.as_slice(), r.as_slice()))
        .collect();
    present(1, &generators, &borrowed)
}

/// Orders of the finite Coxeter groups, by Knuth–Bendix counting and by
/// Todd–Coxeter enumeration of the representable, independently.
#[test]
fn coxeter_group_orders() {
    // A path diagram with labels `last` on the final edge and 3 elsewhere
    // (2 between non-adjacent nodes): A_n (last = 3), B_n (last = 4).
    let path = |rank: usize, last: usize| {
        coxeter(rank, move |i, j| match j - i {
            1 if j == rank - 1 => last,
            1 => 3,
            _ => 2,
        })
    };
    let factorial = |n: u128| (1..=n).product::<u128>();
    let mut cases: Vec<(String, Arc<Presentation>, u128)> = Vec::new();
    for n in 1..=5usize {
        cases.push((format!("A{n}"), path(n, 3), factorial(n as u128 + 1)));
    }
    for n in 2..=4usize {
        cases.push((
            format!("B{n}"),
            path(n, 4),
            (1u128 << n) * factorial(n as u128),
        ));
    }
    for m in [2usize, 5, 7, 12] {
        cases.push((format!("I2({m})"), coxeter(2, move |_, _| m), 2 * m as u128));
    }
    cases.push(("H3".into(), path(3, 5), 120));
    // D4: a centre joined to three leaves.
    cases.push((
        "D4".into(),
        coxeter(4, |i, _| if i == 0 { 3 } else { 2 }),
        192,
    ));
    // F4: 3, 4, 3 along a path.
    cases.push((
        "F4".into(),
        coxeter(4, |i, j| match (i, j) {
            (1, 2) => 4,
            (i, j) if j == i + 1 => 3,
            _ => 2,
        }),
        1152,
    ));
    for (name, p, order) in cases {
        let r = complete(&p);
        assert_eq!(
            r.hom_size(0, 0).unwrap(),
            finite(order),
            "{name} by Knuth-Bendix"
        );
        let (rep, _) =
            representable(&p, p.schema().object(0).unwrap(), &Limits::default()).unwrap();
        assert_eq!(
            rep.data().sizes,
            vec![order as usize],
            "{name} by Todd-Coxeter"
        );
    }
}

/// Indices from outside a presentation are errors, not panics; limits
/// count what they say.
#[test]
fn invalid_input_and_limits() {
    // a → c by f (generator 0), a free loop g at c (generator 1).
    let p = present(2, &[(0, 1), (1, 1)], &[]);
    let r = complete(&p);
    assert!(matches!(r.hom_size(0, 2), Err(Error::InvalidPath)));
    assert!(matches!(r.hom_size(2, 0), Err(Error::InvalidPath)));
    assert!(matches!(r.hom_sizes(7), Err(Error::InvalidPath)));
    assert!(matches!(r.morphisms(7, 0, 2, 10), Err(Error::InvalidPath)));
    assert!(matches!(r.morphisms(0, 7, 2, 10), Err(Error::InvalidPath)));
    assert!(matches!(p.path(9, &[]), Err(Error::InvalidPath)));
    assert!(matches!(p.path(0, &[5]), Err(Error::InvalidPath)));
    // g does not leave a.
    assert!(matches!(p.path(0, &[1]), Err(Error::InvalidPath)));
    assert_eq!(p.path(0, &[0, 1]).unwrap().morphisms.len(), 2);
    let bigger = present(3, &[], &[]);
    let id = PresentedFunctor::identity(Arc::clone(&p));
    assert!(matches!(
        id.object(bigger.schema().object(2).unwrap()),
        Err(Error::InvalidPath)
    ));
    // `limit` bounds the morphisms a → b, not the words to other objects:
    // C(a, a) = {id} although C(a, c) is infinite.
    assert_eq!(r.morphisms(0, 0, 1000, 1).unwrap().len(), 1);
    assert_eq!(r.morphisms(0, 1, 3, 3).unwrap().len(), 3);
    assert!(matches!(r.morphisms(0, 1, 3, 2), Err(Error::TooLarge(2))));
    // f g^i for i < 3, in shortlex order.
    let listed = r.morphisms(0, 1, 3, 10).unwrap();
    assert_eq!(
        listed,
        [&[0][..], &[0, 1], &[0, 1, 1]].map(|w| path(&p, 0, w))
    );
    // With no bound on the length, the search still ends at the limit.
    assert!(matches!(
        r.morphisms(0, 1, usize::MAX, 50),
        Err(Error::TooLarge(50))
    ));
    // The identity counts towards the limit of `to_fincat` and `morphisms`.
    let discrete = present(3, &[], &[]);
    let r = complete(&discrete);
    for limit in [0, 1, 2] {
        assert!(matches!(r.to_fincat(limit), Err(Error::TooLarge(l)) if l == limit));
    }
    assert_eq!(r.to_fincat(3).unwrap().0.morphism_count(), 3);
    assert!(matches!(r.morphisms(0, 0, 5, 0), Err(Error::TooLarge(0))));
    assert_eq!(r.morphisms(0, 0, 5, 1).unwrap().len(), 1);
    // `max_length` bounds the left sides of a completion (S3 needs sts → tst).
    let s3 = present(
        1,
        &[(0, 0), (0, 0)],
        &[
            (0, &[0, 0], &[]),
            (0, &[1, 1], &[]),
            (0, &[0, 1, 0], &[1, 0, 1]),
        ],
    );
    assert!(matches!(
        Rewriting::complete(Arc::clone(&s3), &Limits::default().with_max_length(2)),
        Err(Error::CompletionLimit { .. })
    ));
}

/// Todd–Coxeter compacts its table: `max_elements` bounds the live
/// elements, and the words recorded for the elements stay correct.
#[test]
fn enumeration_compacts() {
    let a5 = coxeter(5, |i, j| if j == i + 1 { 3 } else { 2 });
    let x = a5.schema().object(0).unwrap();
    // S6 has 720 elements; HLT defines several thousand on the way.
    let (rep, words) = representable(&a5, x, &Limits::default().with_max_elements(1500)).unwrap();
    assert_eq!(rep.data().sizes, vec![720]);
    for (element, word) in words[0].iter().enumerate() {
        assert_eq!(rep.follow(&path(&a5, 0, word), 0), element as u32);
    }
    assert!(matches!(
        representable(&a5, x, &Limits::default().with_max_elements(700)),
        Err(Error::EnumerationLimit { .. })
    ));
    // Σ along C2 → S4 by s_1, with many relations: compaction between them.
    let s4 = coxeter(3, |i, j| if j == i + 1 { 3 } else { 2 });
    let c2 = present(1, &[(0, 0)], &[(0, &[0, 0], &[])]);
    let r = complete(&s4);
    let f = PresentedFunctor::new(
        Arc::clone(&c2),
        &r,
        vec![s4.schema().object(0).unwrap()],
        vec![path(&s4, 0, &[0])],
    )
    .unwrap();
    let points = 40;
    let set = ValidatedCSet::new(
        Arc::clone(c2.schema()),
        CSetData {
            sizes: vec![points],
            maps: vec![(0..points as u32).map(|i| i ^ 1).collect()],
            attributes: vec![],
        },
    )
    .unwrap();
    let (sigma, unit) = f
        .pushforward(&set, &Limits::default().with_max_elements(1000))
        .unwrap();
    assert_eq!(sigma.data().sizes, vec![12 * points]);
    assert!(is_universal(&f, &set, &sigma, &unit));
}

/// Deadlines reach the composites of `enumerate_category` and `to_fincat`:
/// failing their last checkpoint (taken while the composition table is
/// filled) is reported as the time limit, not as a broken category.
#[test]
fn deadlines_reach_the_composites() {
    use caylex_core::resources::FaultInjection;
    let s4 = coxeter(3, |i, j| if j == i + 1 { 3 } else { 2 });
    let r = complete(&s4);
    let runs: [&dyn Fn() -> Result<usize, Error>; 2] = [
        &|| enumerate_category(&s4, &Limits::default()).map(|(c, _)| c.morphism_count()),
        &|| r.to_fincat(1 << 10).map(|(c, _)| c.morphism_count()),
    ];
    for run in runs {
        let checkpoints = {
            let fault = FaultInjection::counting();
            assert_eq!(run().unwrap(), 24);
            fault.checkpoints()
        };
        let _fault = FaultInjection::fail_at(checkpoints);
        assert!(matches!(
            run(),
            Err(Error::Engine(caylex_core::Error::TimeLimit { .. }))
        ));
    }
    // A time limit is one deadline for all the enumerations.
    assert!(matches!(
        enumerate_category(&s4, &Limits::default().with_time_limit_ms(0)),
        Err(Error::Engine(caylex_core::Error::TimeLimit { .. }))
    ));
}

#[test]
fn presentation_indices_are_checked() {
    let p = present(2, &[(0, 1)], &[]);
    assert_eq!(p.dom(0).unwrap(), 0);
    assert_eq!(p.cod(0).unwrap(), 1);
    assert_eq!(p.leaving(0).unwrap(), &[0]);
    assert!(matches!(p.dom(1), Err(Error::InvalidPath)));
    assert!(matches!(p.cod(7), Err(Error::InvalidPath)));
    assert!(matches!(p.leaving(2), Err(Error::InvalidPath)));
}
