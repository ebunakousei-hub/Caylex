//! The functors and natural transformations of `functor::instances`
//! against reference copies of the algorithms of round 2 (commit
//! `e852848`, reimplemented here on the public API), on many
//! pseudo-random inputs: the values must be equal and the errors the same.
//! The functors whose algorithms changed are also checked against the
//! functor axioms and naturality, and the additions to `functor` (accessors,
//! `Clone` and `Debug` of the whiskerings, transformations by reference)
//! are exercised.
//!
//! The categories: finite sets and their opposite, matrices over `F_2`,
//! `F_3` and `F_5`, finite categories (a chain, cyclic groups, the full
//! transformation monoid `T_3`, the parallel pair), and graphs (`C`-sets
//! over the parallel pair `E ⇉ V`: objects `E = 0`, `V = 1`; morphisms
//! `id_E = 0`, `id_V = 1`, `s = 2`, `t = 3`).
use caylex_cap::functor::instances::{
    Evaluation, EvaluationAlong, ExponentialWith, Linearization, LinearizationCounit,
    LinearizationUnit, ProductWith, Representable, RepresentableTransformation, Restriction,
    UnderlyingSet,
};
use caylex_cap::structure::product_of_morphisms;
use caylex_cap::{
    CSet, CartesianClosed, Category, Composite, Copresheaves, Error, FinMap, FinSets,
    FiniteCategory, FiniteHomSets, Functor, HasDirectProducts, IdentityFunctor,
    IdentityTransformation, Matrix, MatrixCategory, NaturalMap, NaturalTransformation, Opposite,
    OppositeFunctor, PostWhiskering, PreAdditive, PreWhiskering, Result, VerticalComposite, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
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
        let images = (0..source).map(|_| self.below(range)).collect();
        FinMap::new(source, range, images).unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic() as usize;
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
}

/// The algorithms of `functor::instances` at `e852848`.
mod reference {
    use super::*;

    /// `p^n`, if it is the size of a finite set.
    pub fn power(p: u32, n: usize) -> Result<usize> {
        u32::try_from(n)
            .ok()
            .and_then(|n| (p as usize).checked_pow(n))
            .filter(|&size| size <= u32::MAX as usize)
            .ok_or(Error::TooLarge)
    }

    /// The odometer over all of `x`, keeping `y = x · A`, and the code of
    /// each `y`.
    pub fn underlying_set(c: &MatrixCategory, a: &Matrix) -> Result<FinMap> {
        let p = c.field().characteristic();
        let add = |x: u32, y: u32| ((u64::from(x) + u64::from(y)) % u64::from(p)) as u32;
        let code = |x: &[u32]| x.iter().fold(0u32, |code, &d| code * p + d);
        let (n, m) = (a.rows(), a.cols());
        let (from, to) = (power(p, n)?, power(p, m)?);
        let mut images = Vec::with_capacity(from);
        let mut x = vec![0u32; n];
        let mut y = vec![0u32; m];
        loop {
            images.push(code(&y));
            let mut i = n;
            loop {
                if i == 0 {
                    return FinMap::new(from, to, images);
                }
                i -= 1;
                for (s, &r) in y.iter_mut().zip(a.row(i)) {
                    *s = add(*s, r);
                }
                x[i] += 1;
                if x[i] < p {
                    break;
                }
                x[i] = 0;
            }
        }
    }

    /// The position of `h` in `listed`, from the start.
    fn position<C: Category>(c: &C, listed: &[C::Morphism], h: &C::Morphism) -> Result<u32> {
        listed
            .iter()
            .position(|x| c.is_equal_for_morphisms(x, h))
            .map(|i| i as u32)
            .ok_or(Error::NotWellDefined(
                "hom-set listing (a composite is missing)",
            ))
    }

    /// `Hom(a, g)`: `h ↦ h ; g` from `Hom(a, b)` to `Hom(a, c)`.
    pub fn representable<C: FiniteHomSets>(
        c: &C,
        a: &C::Object,
        g: &C::Morphism,
        limit: usize,
    ) -> Result<FinMap> {
        let from = c.morphisms(a, &c.source(g), limit)?;
        let to = c.morphisms(a, &c.range(g), limit)?;
        let images = from
            .iter()
            .map(|h| position(c, &to, &c.pre_compose(h, g)?))
            .collect::<Result<_>>()?;
        FinMap::new(from.len(), to.len(), images)
    }

    /// `Hom(h, b)`: `g ↦ h ; g` from `Hom(a, b)` to `Hom(a', b)` for `h: a'
    /// → a`.
    pub fn representable_transformation<C: FiniteHomSets>(
        c: &C,
        h: &C::Morphism,
        b: &C::Object,
        limit: usize,
    ) -> Result<FinMap> {
        let from = c.morphisms(&c.range(h), b, limit)?;
        let to = c.morphisms(&c.source(h), b, limit)?;
        let images = from
            .iter()
            .map(|g| position(c, &to, &c.pre_compose(h, g)?))
            .collect::<Result<_>>()?;
        FinMap::new(from.len(), to.len(), images)
    }

    pub fn restriction_object(d_sets: &Copresheaves, along: &FinFunctor, x: &CSet) -> Result<CSet> {
        if !d_sets.is_well_defined_object(x) {
            return Err(Error::CategoryMismatch);
        }
        Ok(Arc::new(x.pullback(along)?))
    }

    pub fn restriction(
        d_sets: &Copresheaves,
        along: &FinFunctor,
        alpha: &NaturalMap,
    ) -> Result<NaturalMap> {
        let source = restriction_object(d_sets, along, &d_sets.source(alpha))?;
        let range = restriction_object(d_sets, along, &d_sets.range(alpha))?;
        let components = along
            .object_map()
            .iter()
            .map(|&d| alpha.components()[d as usize].clone())
            .collect();
        NaturalMap::new(source, range, components)
    }

    pub fn linearization(m: &MatrixCategory, f: &FinMap) -> Result<Matrix> {
        let (n, k) = (f.source(), f.range());
        let mut entries = vec![0u32; n.checked_mul(k).ok_or(Error::TooLarge)?];
        for (x, &y) in f.images().iter().enumerate() {
            entries[x * k + y as usize] = 1;
        }
        m.matrix(n, k, entries)
    }

    pub fn unit(m: &MatrixCategory, n: usize) -> Result<FinMap> {
        let p = m.field().characteristic();
        let size = power(p, n)?;
        let mut images = vec![0u32; n];
        let mut weight = 1u32;
        for image in images.iter_mut().rev() {
            *image = weight;
            weight = weight.wrapping_mul(p);
        }
        FinMap::new(n, size, images)
    }

    pub fn counit(m: &MatrixCategory, n: usize) -> Result<Matrix> {
        let p = m.field().characteristic();
        let size = power(p, n)?;
        let mut entries = Vec::with_capacity(size.checked_mul(n).ok_or(Error::TooLarge)?);
        let mut v = vec![0u32; n];
        for _ in 0..size {
            entries.extend_from_slice(&v);
            for d in v.iter_mut().rev() {
                *d += 1;
                if *d < p {
                    break;
                }
                *d = 0;
            }
        }
        m.matrix(size, n, entries)
    }

    pub fn product_object<C: HasDirectProducts>(
        c: &C,
        factor: &C::Object,
        x: &C::Object,
    ) -> Result<C::Object> {
        Ok(c.direct_product(&[x.clone(), factor.clone()])?.vertex)
    }

    pub fn product_with<C: HasDirectProducts>(
        c: &C,
        factor: &C::Object,
        f: &C::Morphism,
    ) -> Result<C::Morphism> {
        let sources = c.direct_product(&[c.source(f), factor.clone()])?;
        let ranges = c.direct_product(&[c.range(f), factor.clone()])?;
        product_of_morphisms(
            c,
            &sources,
            &ranges,
            &[f.clone(), c.identity_morphism(factor)],
        )
    }

    pub fn exponential_with<C: CartesianClosed>(
        c: &C,
        a: &C::Object,
        g: &C::Morphism,
    ) -> Result<C::Morphism> {
        let b = c.source(g);
        let product = c.direct_product(&[c.exponential(a, &b)?, a.clone()])?;
        let f = c.pre_compose(&c.evaluation(a, &b)?, g)?;
        c.cartesian_lambda(&product, &c.range(g), &f)
    }
}

// Categories and inputs.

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

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

/// The cyclic group of order `n` as a one-object category.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// The monoid of all maps `3 → 3` (map `φ` numbered `9 φ(0) + 3 φ(1) +
/// φ(2)`), `φ ; ψ = ψ ∘ φ`.
fn full_transformations() -> Arc<ValidatedFinCat> {
    let decode = |c: u32| [c / 9, c / 3 % 3, c % 3];
    let table: Vec<Vec<u32>> = (0..27)
        .map(|a| {
            (0..27)
                .map(|b| {
                    let (phi, psi) = (decode(a), decode(b));
                    let image = phi.map(|x| psi[x as usize]);
                    9 * image[0] + 3 * image[1] + image[2]
                })
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 5).unwrap())
}

/// The graph with `v` vertices and edges `s[i] → t[i]`.
fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

fn random_graph(category: &Arc<ValidatedFinCat>, rng: &mut Rng, v: usize, e: usize) -> CSet {
    let s = (0..e).map(|_| rng.below(v)).collect();
    let t = (0..e).map(|_| rng.below(v)).collect();
    graph(category, v, s, t)
}

/// Small graphs: a loop, an edge, two parallel edges, a path of length 2,
/// two vertices, the empty graph, and a few random ones.
fn some_graphs(category: &Arc<ValidatedFinCat>, rng: &mut Rng) -> Vec<CSet> {
    let mut graphs = vec![
        graph(category, 1, vec![0], vec![0]),
        graph(category, 2, vec![0], vec![1]),
        graph(category, 2, vec![0, 0], vec![1, 1]),
        graph(category, 3, vec![0, 1], vec![1, 2]),
        graph(category, 2, vec![], vec![]),
        graph(category, 0, vec![], vec![]),
    ];
    for (v, e) in [(2, 3), (3, 2), (1, 2)] {
        graphs.push(random_graph(category, rng, v, e));
    }
    graphs
}

/// The functor from the arrow `0 → 1` to graphs picking `s` (or `t`).
fn picking(arrow: &Arc<ValidatedFinCat>, graphs: &Arc<ValidatedFinCat>, edge: u32) -> FinFunctor {
    let morphisms = (0..arrow.morphism_count() as u32)
        .map(|f| {
            if arrow.is_identity(f) {
                arrow.dom(f)
            } else {
                edge
            }
        })
        .collect();
    FinFunctor::new(Arc::clone(arrow), Arc::clone(graphs), vec![0, 1], morphisms).unwrap()
}

/// The functor from the discrete category on two objects picking `E` and
/// `V`.
fn discrete_into_graphs(graphs: &Arc<ValidatedFinCat>) -> FinFunctor {
    let discrete = Arc::new(ValidatedFinCat::preorder(2, |a, b| a == b).unwrap());
    let morphisms = (0..discrete.morphism_count() as u32)
        .map(|f| graphs.identity(discrete.dom(f)))
        .collect();
    FinFunctor::new(
        Arc::clone(&discrete),
        Arc::clone(graphs),
        vec![0, 1],
        morphisms,
    )
    .unwrap()
}

/// Every morphism of a finite category, as `u32`s.
fn all_morphisms(k: &FiniteCategory) -> Vec<u32> {
    (0..k.category().morphism_count() as u32).collect()
}

fn finite_categories() -> Vec<FiniteCategory> {
    vec![
        FiniteCategory::new(chain(4)),
        FiniteCategory::new(cyclic(6)),
        FiniteCategory::new(cyclic(1)),
        FiniteCategory::new(full_transformations()),
        FiniteCategory::new(graphs()),
    ]
}

/// The objects of a finite category.
fn objects(k: &FiniteCategory) -> Vec<u32> {
    (0..k.category().object_count() as u32).collect()
}

/// All morphisms among the given objects of a category with finite
/// hom-sets.
fn morphisms_among<C: FiniteHomSets>(c: &C, objects: &[C::Object]) -> Vec<C::Morphism> {
    let mut out = Vec::new();
    for a in objects {
        for b in objects {
            out.extend(c.morphisms(a, b, LIMIT).unwrap());
        }
    }
    out
}

/// `Hom(a, g)` and `Hom(h, b)` against the reference, for every listed `a`,
/// `b`, `g` and `h`, with the given limits (small ones make errors).
fn representables_agree<C: FiniteHomSets + Clone>(
    c: &C,
    objects: &[C::Object],
    morphisms: &[C::Morphism],
    limits: &[usize],
) {
    for &limit in limits {
        for a in objects {
            let hom = Representable::new(c.clone(), a.clone(), limit);
            for b in objects {
                let count = c.morphisms(a, b, limit).map(|hom| hom.len());
                assert_eq!(hom.apply_object(b), count);
            }
            for g in morphisms {
                assert_eq!(
                    hom.apply_morphism(g),
                    reference::representable(c, a, g, limit),
                    "Hom({a:?}, {g:?}), limit {limit}"
                );
            }
        }
        for h in morphisms {
            let eta = RepresentableTransformation::new(c.clone(), h.clone(), limit);
            for b in objects {
                assert_eq!(
                    eta.component(b),
                    reference::representable_transformation(c, h, b, limit),
                    "Hom({h:?}, {b:?}), limit {limit}"
                );
            }
        }
    }
}

#[test]
fn underlying_set_matches_reference() {
    let mut rng = Rng(1);
    // The dimensions `n` of the sources (`p^n` vectors are listed) and `m`
    // of the ranges, including ranges too large for a finite set, around
    // the blocks (of 2048 vectors at most: `k = 11` digits for `p = 2`, 6
    // for `p = 3`, 4 for `p = 5`, 1 for `p > 2048`).
    let cases: &[(u32, &[usize], &[usize])] = &[
        (
            2,
            &[0, 1, 2, 5, 10, 11, 12, 13, 15],
            &[0, 1, 2, 7, 13, 31, 32],
        ),
        (3, &[0, 1, 2, 5, 6, 7, 8, 9], &[0, 1, 2, 6, 7, 9, 20, 21]),
        (5, &[0, 1, 3, 4, 5, 6], &[0, 1, 4, 5, 6, 13, 14]),
        (7, &[0, 1, 2, 3, 4, 5], &[0, 1, 3, 4, 11, 12]),
        (11, &[0, 1, 2, 3, 4], &[0, 1, 3, 9, 10]),
        (1021, &[0, 1, 2], &[0, 1, 2, 3, 4]),
        (65_521, &[0, 1], &[0, 1, 2, 3]),
        (2_147_483_647, &[0], &[0, 1, 2]),
    ];
    for &(p, ns, ms) in cases {
        let c = MatrixCategory::new(p).unwrap();
        let u = UnderlyingSet::new(c);
        for &n in ns {
            assert_eq!(u.apply_object(&n), reference::power(p, n));
            for &m in ms {
                let reps = if n * m == 0 { 1 } else { 3 };
                for _ in 0..reps {
                    let a = rng.matrix(&c, n, m);
                    assert_eq!(
                        u.apply_morphism(&a),
                        reference::underlying_set(&c, &a),
                        "p = {p}, {n} × {m}"
                    );
                }
            }
        }
        // Sources too large (`p^33 ≥ 2^33`) are refused before anything is
        // listed.
        let a = c.zero_morphism(&33, &1).unwrap();
        assert_eq!(u.apply_morphism(&a), Err(Error::TooLarge));
        assert_eq!(u.apply_morphism(&a), reference::underlying_set(&c, &a));
    }
    // Matrices of a special shape: zero, identity, a single non-zero row
    // or column, all entries `p − 1`.
    for p in [2, 3, 5] {
        let c = MatrixCategory::new(p).unwrap();
        let u = UnderlyingSet::new(c);
        for n in [3, 7, 12] {
            let full = c.matrix(n, n, vec![p - 1; n * n]).unwrap();
            let mut row = vec![0; n * n];
            row[..n].fill(1);
            let mut column = vec![0; n * n];
            for i in 0..n {
                column[i * n + n - 1] = p - 1;
            }
            let special = [
                c.zero_morphism(&n, &n).unwrap(),
                c.identity_morphism(&n),
                c.matrix(n, n, row).unwrap(),
                c.matrix(n, n, column).unwrap(),
                full,
            ];
            for a in &special {
                if reference::power(p, n).is_ok_and(|s| s <= 1 << 16) {
                    assert_eq!(u.apply_morphism(a), reference::underlying_set(&c, a));
                }
            }
        }
    }
}

/// The underlying-set functor and the adjunction around it, by definition.
#[test]
fn underlying_set_axioms() {
    for (p, dims) in [(2, &[0, 1, 2][..]), (3, &[0, 1, 2]), (5, &[0, 1])] {
        let m = MatrixCategory::new(p).unwrap();
        let u = UnderlyingSet::new(m);
        check::functor_axioms(&u, dims, LIMIT).unwrap();
        check::naturality(&LinearizationCounit::new(m), dims, LIMIT).unwrap();
        check::naturality(&LinearizationUnit::new(m), &[0, 1, 2, 3], LIMIT).unwrap();
        let back = Composite::new(UnderlyingSet::new(m), Linearization::new(m)).unwrap();
        check::functor_axioms(&back, dims, LIMIT).unwrap();
        // Hom-sets of matrices with several blocks of vectors are too large
        // to list: functoriality on random pairs instead.
        let mut rng = Rng(u64::from(p));
        // `p^large` vectors fill 4, 9 and 25 blocks.
        let large = match p {
            2 => 13,
            3 => 8,
            _ => 6,
        };
        for (n, k, l) in [(large, large, 2), (large, 3, large), (2, large, large)] {
            let (a, b) = (rng.matrix(&m, n, k), rng.matrix(&m, k, l));
            let composite = m.pre_compose(&a, &b).unwrap();
            let (ua, ub) = (u.apply_morphism(&a).unwrap(), u.apply_morphism(&b).unwrap());
            assert_eq!(
                u.apply_morphism(&composite).unwrap(),
                FinSets.pre_compose(&ua, &ub).unwrap()
            );
            let id = m.identity_morphism(&n);
            assert_eq!(
                u.apply_morphism(&id).unwrap(),
                FinSets.identity_morphism(&u.apply_object(&n).unwrap())
            );
        }
    }
}

#[test]
fn representables_of_finite_sets_match_reference() {
    let mut rng = Rng(2);
    let sets: Vec<usize> = (0..=4).collect();
    let mut maps = morphisms_among(&FinSets, &[0, 1, 2, 3]);
    for _ in 0..20 {
        let r = rng.below(5) as usize;
        let s = if r == 0 { 0 } else { rng.below(5) as usize };
        maps.push(rng.map(s, r));
    }
    representables_agree(&FinSets, &sets, &maps, &[LIMIT, 10, 0]);
    representables_agree(&Opposite(FinSets), &sets[..4], &maps[..60], &[LIMIT, 10]);
    // Larger hom-sets, where the search near the previous position matters:
    // `Hom(a, g)` for random `g: b → c` with up to 4096 maps `a → b`.
    for (a, b) in [(2, 9), (3, 7), (2, 16), (4, 5), (3, 16), (1, 40)] {
        let hom = Representable::new(FinSets, a, LIMIT);
        for c in [1, b - 1, b, b + 3] {
            let g = rng.map(b, c);
            assert_eq!(
                hom.apply_morphism(&g),
                reference::representable(&FinSets, &a, &g, LIMIT)
            );
        }
        for a_prime in [0, 1, 2, 3] {
            let h = rng.map(a_prime, a);
            let eta = RepresentableTransformation::new(FinSets, h.clone(), LIMIT);
            assert_eq!(
                eta.component(&b),
                reference::representable_transformation(&FinSets, &h, &b, LIMIT)
            );
        }
    }
}

#[test]
fn representables_of_matrices_match_reference() {
    let mut rng = Rng(3);
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        let dims: Vec<usize> = if p == 2 { vec![0, 1, 2] } else { vec![0, 1] };
        let mut matrices = morphisms_among(&m, &dims);
        for _ in 0..10 {
            let (r, c) = (rng.below(3) as usize, rng.below(3) as usize);
            matrices.push(rng.matrix(&m, r, c));
        }
        representables_agree(&m, &[0, 1, 2], &matrices, &[LIMIT, 30]);
        let hom = Representable::new(m, 2, LIMIT);
        for _ in 0..3 {
            // `Hom(2, n)` has 1024, 729 and 625 matrices.
            let n = match p {
                2 => 5,
                3 => 3,
                _ => 2,
            };
            let g = rng.matrix(&m, n, n);
            assert_eq!(
                hom.apply_morphism(&g),
                reference::representable(&m, &2, &g, LIMIT)
            );
        }
    }
}

#[test]
fn representables_of_finite_categories_match_reference() {
    for k in finite_categories() {
        let morphisms = all_morphisms(&k);
        representables_agree(&k, &objects(&k), &morphisms, &[LIMIT, 3, 0]);
        for a in objects(&k) {
            check::functor_axioms(
                &Representable::new(k.clone(), a, LIMIT),
                &objects(&k),
                LIMIT,
            )
            .unwrap();
        }
        for &h in &morphisms {
            let eta = RepresentableTransformation::new(k.clone(), h, LIMIT);
            check::naturality(&eta, &objects(&k), LIMIT).unwrap();
            assert_eq!(*eta.morphism(), h);
        }
    }
}

#[test]
fn representables_of_graphs_match_reference() {
    let mut rng = Rng(4);
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g, &mut rng);
    let maps = morphisms_among(&csets, &x[..6]);
    representables_agree(&csets, &x, &maps, &[LIMIT, 2]);
    for a in &x[..4] {
        let hom = Representable::new(csets.clone(), a.clone(), LIMIT);
        check::functor_axioms(&hom, &x[..5], LIMIT).unwrap();
    }
}

/// A listing that misses morphisms: `Hom(a, b)` without its last map (when
/// it has two or more). The error for the first missing composite is
/// reported, as before.
#[derive(Clone, Debug, PartialEq)]
struct Lossy;
impl Category for Lossy {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        FinSets.source(f)
    }
    fn range(&self, f: &FinMap) -> usize {
        FinSets.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> FinMap {
        FinSets.identity_morphism(a)
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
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
impl FiniteHomSets for Lossy {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        let mut all = FinSets.morphisms(a, b, limit)?;
        if all.len() >= 2 {
            all.pop();
        }
        Ok(all)
    }
}

#[test]
fn incomplete_listings_are_reported_alike() {
    let mut rng = Rng(5);
    let mut maps = morphisms_among(&FinSets, &[0, 1, 2, 3]);
    for _ in 0..10 {
        maps.push(rng.map(3, 3));
    }
    representables_agree(&Lossy, &[0, 1, 2, 3], &maps, &[LIMIT]);
    // `Hom(1, 2)` is listed as `[0 ↦ 0]`, and `(0 ↦ 0) ; swap` is missing.
    let hom = Representable::new(Lossy, 1, LIMIT);
    let swap = FinMap::new(2, 2, vec![1, 0]).unwrap();
    assert_eq!(
        hom.apply_morphism(&swap),
        Err(Error::NotWellDefined(
            "hom-set listing (a composite is missing)"
        ))
    );
}

#[test]
fn restriction_matches_reference() {
    let mut rng = Rng(6);
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let arrow = chain(2);
    let alongs = [
        picking(&arrow, &g, 2),
        picking(&arrow, &g, 3),
        discrete_into_graphs(&g),
        FinFunctor::new(Arc::clone(&g), Arc::clone(&g), vec![0, 1], vec![0, 1, 2, 3]).unwrap(),
        FinFunctor::new(Arc::clone(&g), Arc::clone(&g), vec![0, 1], vec![0, 1, 3, 2]).unwrap(),
    ];
    let mut x = some_graphs(&g, &mut rng);
    for (v, e) in [(5, 9), (8, 3)] {
        x.push(random_graph(&g, &mut rng, v, e));
    }
    let mut alphas = morphisms_among(&csets, &x[..6]);
    alphas.extend(x.iter().map(|y| csets.identity_morphism(y)));
    // An identity whose source and range are equal but distinct `Arc`s.
    let copy = Arc::new((*x[3]).clone());
    alphas.push(
        NaturalMap::new(
            Arc::clone(&x[3]),
            copy,
            csets.identity_morphism(&x[3]).components().to_vec(),
        )
        .unwrap(),
    );
    for along in &alongs {
        let restriction = Restriction::new(along.clone());
        let d_sets = restriction.source_category().clone();
        for y in &x {
            assert_eq!(
                restriction.apply_object(y),
                reference::restriction_object(&d_sets, along, y)
            );
        }
        for alpha in &alphas {
            assert_eq!(
                restriction.apply_morphism(alpha),
                reference::restriction(&d_sets, along, alpha)
            );
        }
        check::functor_axioms(&restriction, &x[..6], LIMIT).unwrap();
    }
    // `C`-sets of another category are refused alike.
    let other = Copresheaves::new(chain(2));
    let foreign = Arc::new(Copresheaf::terminal(chain(2)));
    let foreign_map = other.identity_morphism(&foreign);
    let restriction = Restriction::new(alongs[0].clone());
    let d_sets = restriction.source_category().clone();
    assert_eq!(
        restriction.apply_morphism(&foreign_map),
        reference::restriction(&d_sets, &alongs[0], &foreign_map)
    );
    assert_eq!(
        restriction.apply_morphism(&foreign_map),
        Err(Error::CategoryMismatch)
    );
}

#[test]
fn linearization_matches_reference() {
    let mut rng = Rng(7);
    for p in [2, 3, 5, 65_521] {
        let m = MatrixCategory::new(p).unwrap();
        let l = Linearization::new(m);
        for (s, r) in [(0, 0), (0, 3), (1, 1), (5, 7), (40, 30)] {
            let f = rng.map(s, r);
            assert_eq!(l.apply_morphism(&f), reference::linearization(&m, &f));
        }
        let (unit, counit) = (LinearizationUnit::new(m), LinearizationCounit::new(m));
        for n in [0, 1, 2, 3, 5] {
            assert_eq!(unit.component(&n), reference::unit(&m, n));
            if reference::power(p, n).is_ok_and(|s| s <= 1 << 12) {
                assert_eq!(counit.component(&n), reference::counit(&m, n));
            }
        }
        assert_eq!(unit.component(&40), Err(Error::TooLarge));
        assert_eq!(counit.component(&40), Err(Error::TooLarge));
    }
}

#[test]
fn products_and_exponentials_match_reference() {
    let mut rng = Rng(8);
    // Finite sets and their opposite (where `− × A` is `− + A`).
    for factor in [0, 1, 2, 5] {
        let product = ProductWith::new(FinSets, factor);
        let op = ProductWith::new(Opposite(FinSets), factor);
        for x in [0, 1, 4] {
            assert_eq!(
                product.apply_object(&x),
                reference::product_object(&FinSets, &factor, &x)
            );
        }
        for (s, r) in [
            (0, 0),
            (0, 4),
            (3, 3),
            (6, 6),
            (6, 2),
            (1, 9),
            (50, 70),
            (70, 70),
        ] {
            let f = rng.map(s, r);
            assert_eq!(
                product.apply_morphism(&f),
                reference::product_with(&FinSets, &factor, &f)
            );
            assert_eq!(
                op.apply_morphism(&f),
                reference::product_with(&Opposite(FinSets), &factor, &f)
            );
        }
        check::functor_axioms(&product, &[0, 1, 2, 3], LIMIT).unwrap();
        check::functor_axioms(&op, &[0, 1, 2, 3], LIMIT).unwrap();
    }
    // Too large a product is refused alike.
    let big = ProductWith::new(FinSets, 1 << 20);
    let f = rng.map(1 << 13, 1 << 13);
    assert_eq!(
        big.apply_morphism(&f),
        reference::product_with(&FinSets, &(1 << 20), &f)
    );
    assert_eq!(big.apply_morphism(&f), Err(Error::TooLarge));
    // Matrices (direct sums).
    for p in [2, 3] {
        let m = MatrixCategory::new(p).unwrap();
        for factor in [0, 1, 2] {
            let product = ProductWith::new(m, factor);
            for (r, c) in [(0, 0), (1, 2), (2, 2), (3, 1)] {
                let f = rng.matrix(&m, r, c);
                assert_eq!(
                    product.apply_morphism(&f),
                    reference::product_with(&m, &factor, &f)
                );
            }
            check::functor_axioms(&product, &[0, 1], LIMIT).unwrap();
        }
    }
    // Finite categories, where products may not exist.
    for k in finite_categories() {
        for factor in objects(&k) {
            let product = ProductWith::new(k.clone(), factor);
            for x in objects(&k) {
                assert_eq!(
                    product.apply_object(&x),
                    reference::product_object(&k, &factor, &x)
                );
            }
            for f in all_morphisms(&k) {
                assert_eq!(
                    product.apply_morphism(&f),
                    reference::product_with(&k, &factor, &f)
                );
            }
        }
    }
    // Graphs.
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g, &mut rng);
    let maps = morphisms_among(&csets, &x[..6]);
    for factor in &x[..3] {
        let product = ProductWith::new(csets.clone(), factor.clone());
        for f in &maps {
            assert_eq!(
                product.apply_morphism(f),
                reference::product_with(&csets, factor, f)
            );
        }
        check::functor_axioms(&product, &x[..4], LIMIT).unwrap();
    }
    // Exponentials of finite sets.
    for a in [0, 1, 2, 3] {
        let exponential = ExponentialWith::new(FinSets, a);
        for (s, r) in [(0, 0), (0, 2), (1, 1), (3, 3), (4, 2), (2, 5), (7, 7)] {
            let g = rng.map(s, r);
            assert_eq!(
                exponential.apply_morphism(&g),
                reference::exponential_with(&FinSets, &a, &g)
            );
        }
    }
    let exponential = ExponentialWith::new(FinSets, 40);
    let g = rng.map(3, 3);
    assert_eq!(
        exponential.apply_morphism(&g),
        reference::exponential_with(&FinSets, &40, &g)
    );
}

#[test]
fn evaluations_match_reference() {
    let mut rng = Rng(9);
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g, &mut rng);
    let maps = morphisms_among(&csets, &x[..6]);
    for at in [0, 1] {
        let ev = Evaluation::new(csets.clone(), at).unwrap();
        for y in &x {
            assert_eq!(ev.apply_object(y), Ok(y.size(at)));
        }
        for alpha in &maps {
            assert_eq!(ev.apply_morphism(alpha), Ok(alpha.component(at)));
        }
    }
    for f in 0..4 {
        let along = EvaluationAlong::new(csets.clone(), f).unwrap();
        for y in &x {
            let expected = FinMap::new(y.size(g.dom(f)), y.size(g.cod(f)), y.map(f).to_vec());
            assert_eq!(along.component(y), expected);
        }
    }
    assert!(matches!(
        EvaluationAlong::new(csets, 4),
        Err(Error::OutOfRange { .. })
    ));
}

/// The additions to `functor`: accessors, `Clone` and `Debug` of the
/// opposite functor and the whiskerings, and transformations borrowed by
/// reference (vertically composed and whiskered).
#[test]
fn functor_combinators() {
    let m = MatrixCategory::new(2).unwrap();
    let l = Linearization::new(m);
    let op = OppositeFunctor::new(&l);
    assert_eq!(*op.functor(), &l);
    assert!(format!("{:?}", OppositeFunctor::new(l.clone())).starts_with("OppositeFunctor"));
    let op2 = OppositeFunctor::new(l.clone()).clone();
    check::functor_axioms(&op2, &[0, 1, 2], LIMIT).unwrap();

    let h = FinMap::new(1, 2, vec![1]).unwrap();
    let k = FinMap::new(1, 1, vec![0]).unwrap();
    let first = RepresentableTransformation::new(FinSets, h.clone(), LIMIT);
    let second = RepresentableTransformation::new(FinSets, k.clone(), LIMIT);
    // By reference: `&N` is the same transformation.
    let composite = VerticalComposite::new(&first, &second);
    check::naturality(&composite, &[0, 1, 2, 3], LIMIT).unwrap();
    assert_eq!(composite.first().morphism(), &h);
    assert_eq!(composite.second().morphism(), &k);
    let owned = VerticalComposite::new(first.clone(), second.clone());
    for b in 0..4 {
        assert_eq!(composite.component(&b), owned.component(&b));
    }

    // `α ; L` for `α = Hom(h, −)` (here into finite sets, then linearized).
    let post = PostWhiskering::new(&first, &l).unwrap();
    check::naturality(&post, &[0, 1, 2], LIMIT).unwrap();
    assert_eq!(post.transformation().morphism(), &h);
    assert_eq!(*post.functor(), &l);
    let post2 = post.clone();
    for b in 0..3 {
        assert_eq!(post.component(&b), post2.component(&b));
    }
    assert!(format!("{post:?}").starts_with("PostWhiskering"));

    // `K ; α` for `K = − × 2` on finite sets.
    let times_two = ProductWith::new(FinSets, 2);
    let pre =
        PreWhiskering::new(&times_two, IdentityTransformation(IdentityFunctor(FinSets))).unwrap();
    check::naturality(&pre, &[0, 1, 2], LIMIT).unwrap();
    assert_eq!(pre.functor().apply_object(&3), Ok(6));
    let pre2 = pre.clone();
    for b in 0..3 {
        assert_eq!(pre.component(&b), pre2.component(&b));
        assert_eq!(pre.component(&b), Ok(FinSets.identity_morphism(&(2 * b))));
    }
    assert!(format!("{pre:?}").starts_with("PreWhiskering"));
    let _ = pre.transformation();
}
