//! Functors and natural transformations: the functor axioms and naturality
//! of every instance, the adjunction `Linearization ⊣ UnderlyingSet` by its
//! triangle identities, composites and whiskerings, and which limits and
//! colimits each functor preserves, positive cases and negative ones
//! (where the adjunctions say that preservation must fail, or a count
//! shows it).
//!
//! `C`-sets are over graphs `E ⇉ V` (objects `E = 0`, `V = 1`; morphisms
//! `id_E = 0`, `id_V = 1`, `s = 2`, `t = 3`); restriction is along the
//! functor from the arrow `0 → 1` picking `s: E → V`.
use caylex_cap::functor::ObjectOf;
use caylex_cap::functor::instances::{
    Evaluation, EvaluationAlong, ExponentialWith, Linearization, LinearizationCounit,
    LinearizationUnit, ProductWith, Representable, RepresentableTransformation, Restriction,
    UnderlyingSet,
};
use caylex_cap::search::ConeCondition;
use caylex_cap::{
    CSet, Category, Composite, Cone, Copresheaves, Error, FinMap, FinSets, FiniteCategory,
    FiniteHomSets, Functor, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IdentityFunctor,
    IdentityTransformation, MatrixCategory, NaturalTransformation, Opposite, OppositeFunctor,
    PostWhiskering, PreWhiskering, Result, VerticalComposite, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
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

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

/// The graph with `v` vertices and edges `s[i] → t[i]`.
fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

/// Some graphs: a loop (the terminal graph), an edge, two parallel edges, a
/// path of length 2, and two vertices.
fn some_graphs(category: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    vec![
        graph(category, 1, vec![0], vec![0]),
        graph(category, 2, vec![0], vec![1]),
        graph(category, 2, vec![0, 0], vec![1, 1]),
        graph(category, 3, vec![0, 1], vec![1, 2]),
        graph(category, 2, vec![], vec![]),
    ]
}

/// The functor from the arrow `0 → 1` to graphs picking `s: E → V`.
fn source_map(arrow: &Arc<ValidatedFinCat>, graphs: &Arc<ValidatedFinCat>) -> FinFunctor {
    let morphisms = (0..arrow.morphism_count() as u32)
        .map(|f| {
            if arrow.is_identity(f) {
                arrow.dom(f)
            } else {
                2
            }
        })
        .collect();
    FinFunctor::new(Arc::clone(arrow), Arc::clone(graphs), vec![0, 1], morphisms).unwrap()
}

fn mat(p: u32) -> MatrixCategory {
    MatrixCategory::new(p).unwrap()
}

fn map(source: usize, range: usize, images: Vec<u32>) -> FinMap {
    FinMap::new(source, range, images).unwrap()
}

/// Diagrams of graphs: the edge and the two parallel edges; the two maps
/// from the edge into the two parallel edges (one per edge), as the
/// parallel pair and as the cospan; and two maps out of the two vertices
/// into the edge, as the span.
fn graph_shapes(csets: &Copresheaves, x: &[CSet]) -> Shapes<Copresheaves> {
    let parallel = csets.morphisms(&x[1], &x[2], LIMIT).unwrap();
    assert_eq!(parallel.len(), 2);
    let span = csets.morphisms(&x[4], &x[1], LIMIT).unwrap();
    assert_eq!(span.len(), 4);
    Shapes {
        objects: vec![x[1].clone(), x[2].clone()],
        cospan: parallel.clone(),
        parallel,
        span: vec![span[1].clone(), span[2].clone()],
    }
}

/// The diagrams of a preservation test: objects (for products and
/// coproducts), a parallel pair (for equalizers and coequalizers), a
/// cospan and a span.
struct Shapes<C: Category> {
    objects: Vec<C::Object>,
    parallel: Vec<C::Morphism>,
    cospan: Vec<C::Morphism>,
    span: Vec<C::Morphism>,
}

/// In finite sets: `[2, 2]`, `id, swap: 2 → 2`, the two maps `2 → 1`, and
/// `0 ↦ 0: 1 → 2` with `0 ↦ 2: 1 → 3`.
fn set_shapes() -> Shapes<FinSets> {
    Shapes {
        objects: vec![2, 2],
        parallel: vec![map(2, 2, vec![0, 1]), map(2, 2, vec![1, 0])],
        cospan: vec![map(2, 1, vec![0, 0]), map(2, 1, vec![0, 0])],
        span: vec![map(1, 2, vec![0]), map(1, 3, vec![2])],
    }
}

/// In matrices: `[1, 1]`; `x ↦ (x, 0)` and `x ↦ (0, x)`; `(x, y) ↦ x`
/// and `(x, y) ↦ y`; `x ↦ (x, 0)` and `x ↦ 0`. The colimits are tested
/// in finite sets against `2` (`Hom(X, 2)`, the subsets, detects
/// isomorphisms of `FinSets^op`; `Hom(X, 1)` does not), which lists the
/// `2^{|U P|}` maps `U P → 2`: so `U P` stays below 16 elements.
fn matrix_shapes(m: &MatrixCategory) -> Shapes<MatrixCategory> {
    Shapes {
        objects: vec![1, 1],
        parallel: vec![
            m.matrix(1, 2, vec![1, 0]).unwrap(),
            m.matrix(1, 2, vec![0, 1]).unwrap(),
        ],
        cospan: vec![
            m.matrix(2, 1, vec![1, 0]).unwrap(),
            m.matrix(2, 1, vec![0, 1]).unwrap(),
        ],
        span: vec![
            m.matrix(1, 2, vec![1, 0]).unwrap(),
            m.matrix(1, 1, vec![0]).unwrap(),
        ],
    }
}

/// Every limit and colimit of the shapes this crate has, preserved or not
/// as `expected` says, in this order: terminal, product, equalizer, fiber
/// product, initial, coproduct, coequalizer, pushout.
fn preservation<F: Functor>(
    functor: &F,
    shapes: &Shapes<F::Source>,
    tests: &[ObjectOf<F::Range>],
    expected: [bool; 8],
) where
    F::Source: HasTerminalObject
        + HasDirectProducts
        + HasEqualizers
        + HasFiberProducts
        + HasInitialObject
        + HasCoproducts
        + HasCoequalizers
        + HasPushouts
        + Clone,
    F::Range: FiniteHomSets + Clone,
{
    let found = [
        check::preserves_terminal_object(functor, tests, LIMIT),
        check::preserves_direct_product(functor, &shapes.objects, tests, LIMIT),
        check::preserves_equalizer(functor, &shapes.parallel, tests, LIMIT),
        check::preserves_fiber_product(functor, &shapes.cospan, tests, LIMIT),
        check::preserves_initial_object(functor, tests, LIMIT),
        check::preserves_coproduct(functor, &shapes.objects, tests, LIMIT),
        check::preserves_coequalizer(functor, &shapes.parallel, tests, LIMIT),
        check::preserves_pushout(functor, &shapes.span, tests, LIMIT),
    ]
    .map(Result::unwrap);
    assert_eq!(found, expected);
}

#[test]
fn functor_axioms() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g);
    for at in [0, 1] {
        let ev = Evaluation::new(csets.clone(), at).unwrap();
        check::functor_axioms(&ev, &x, LIMIT).unwrap();
    }
    assert!(matches!(
        Evaluation::new(csets.clone(), 2),
        Err(Error::OutOfRange { .. })
    ));
    let restriction = Restriction::new(source_map(&chain(2), &g));
    check::functor_axioms(&restriction, &x, LIMIT).unwrap();

    let sets = [0, 1, 2, 3];
    check::functor_axioms(&IdentityFunctor(FinSets), &sets, LIMIT).unwrap();
    for a in [0, 1, 2] {
        check::functor_axioms(&Representable::new(FinSets, a, LIMIT), &sets, LIMIT).unwrap();
    }
    check::functor_axioms(&ProductWith::new(FinSets, 2), &sets, LIMIT).unwrap();
    check::functor_axioms(&ExponentialWith::new(FinSets, 2), &[0, 1, 2], LIMIT).unwrap();
    for p in [2, 3] {
        let m = mat(p);
        check::functor_axioms(&Linearization::new(m), &sets, LIMIT).unwrap();
        check::functor_axioms(&UnderlyingSet::new(m), &[0, 1, 2], LIMIT).unwrap();
        check::functor_axioms(&Representable::new(m, 1, LIMIT), &[0, 1, 2], LIMIT).unwrap();
        let free_set = Composite::new(Linearization::new(m), UnderlyingSet::new(m)).unwrap();
        check::functor_axioms(&free_set, &[0, 1, 2], LIMIT).unwrap();
        let op = OppositeFunctor::new(Linearization::new(m));
        check::functor_axioms(&op, &sets, LIMIT).unwrap();
    }
    let finite = FiniteCategory::new(chain(3));
    let objects: Vec<u32> = (0..3).collect();
    for a in 0..3 {
        let hom = Representable::new(finite.clone(), a, LIMIT);
        check::functor_axioms(&hom, &objects, LIMIT).unwrap();
    }
    // Composites of functors between different categories are refused.
    let other = Copresheaves::new(chain(2));
    assert!(matches!(
        Composite::new(IdentityFunctor(other), Evaluation::new(csets, 0).unwrap()),
        Err(Error::CategoryMismatch)
    ));
}

/// Bijections act as themselves and every other map as the constant `0`:
/// identities are kept, composites are not.
struct Broken;
impl Functor for Broken {
    type Source = FinSets;
    type Range = FinSets;
    fn source_category(&self) -> &FinSets {
        &FinSets
    }
    fn range_category(&self) -> &FinSets {
        &FinSets
    }
    fn apply_object(&self, &n: &usize) -> Result<usize> {
        Ok(n)
    }
    fn apply_morphism(&self, f: &FinMap) -> Result<FinMap> {
        let mut seen = vec![false; f.range()];
        let bijective = f.source() == f.range()
            && f.images()
                .iter()
                .all(|&y| !std::mem::replace(&mut seen[y as usize], true));
        Ok(if bijective {
            f.clone()
        } else {
            map(f.source(), f.range(), vec![0; f.source()])
        })
    }
}

/// `n ↦ (x ↦ 0)`: not natural.
struct ToZero(IdentityFunctor<FinSets>);
impl NaturalTransformation for ToZero {
    type SourceFunctor = IdentityFunctor<FinSets>;
    type RangeFunctor = IdentityFunctor<FinSets>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.0
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.0
    }
    fn component(&self, &n: &usize) -> Result<FinMap> {
        Ok(map(n, n, vec![0; n]))
    }
}

#[test]
fn violations_are_reported() {
    assert_eq!(
        check::functor_axioms(&Broken, &[0, 1, 2], LIMIT),
        Err(Error::AxiomFails("F(f ; g) ≠ F f ; F g"))
    );
    assert_eq!(
        check::naturality(&ToZero(IdentityFunctor(FinSets)), &[0, 1, 2], LIMIT),
        Err(Error::AxiomFails("naturality: F f ; η_b ≠ η_a ; G f"))
    );
}

#[test]
fn natural_transformations() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g);
    for f in 0..4 {
        let along = EvaluationAlong::new(csets.clone(), f).unwrap();
        check::naturality(&along, &x, LIMIT).unwrap();
    }
    let sets = [0, 1, 2, 3];
    let h = map(1, 2, vec![1]);
    check::naturality(
        &RepresentableTransformation::new(FinSets, h.clone(), LIMIT),
        &sets,
        LIMIT,
    )
    .unwrap();
    check::naturality(
        &IdentityTransformation(Representable::new(FinSets, 2, LIMIT)),
        &sets,
        LIMIT,
    )
    .unwrap();

    // Vertical composition: `Hom(2, −) ⇒ Hom(1, −) ⇒ Hom(1, −)` by `h: 1 →
    // 2` and `k: 1 → 1` is the transformation given by `k ; h`.
    let k = map(1, 1, vec![0]);
    let first = RepresentableTransformation::new(FinSets, h.clone(), LIMIT);
    let second = RepresentableTransformation::new(FinSets, k.clone(), LIMIT);
    let composite = VerticalComposite::new(first, second);
    check::naturality(&composite, &sets, LIMIT).unwrap();
    let direct =
        RepresentableTransformation::new(FinSets, FinSets.pre_compose(&k, &h).unwrap(), LIMIT);
    for b in sets {
        assert_eq!(
            composite.component(&b).unwrap(),
            direct.component(&b).unwrap()
        );
    }

    // Whiskering: `X(s)` linearized, and `X(arrow)` restricted along the
    // functor picking `s`, which is `X(s)`.
    for p in [2, 3] {
        let along = EvaluationAlong::new(csets.clone(), 2).unwrap();
        let linear = PostWhiskering::new(along, Linearization::new(mat(p))).unwrap();
        check::naturality(&linear, &x, LIMIT).unwrap();
    }
    let arrow = chain(2);
    let arrow_sets = Copresheaves::new(Arc::clone(&arrow));
    let edge = (0..arrow.morphism_count() as u32)
        .find(|&f| !arrow.is_identity(f))
        .unwrap();
    let restriction = Restriction::new(source_map(&arrow, &g));
    let restricted =
        PreWhiskering::new(restriction, EvaluationAlong::new(arrow_sets, edge).unwrap()).unwrap();
    check::naturality(&restricted, &x, LIMIT).unwrap();
    let s = EvaluationAlong::new(csets, 2).unwrap();
    for y in &x {
        assert_eq!(restricted.component(y).unwrap(), s.component(y).unwrap());
    }
}

/// `Linearization ⊣ UnderlyingSet`: the unit and the counit are natural,
/// and the triangle identities `L η ; ε L = id_L` and `η U ; U ε = id_U`
/// hold.
#[test]
fn free_vector_spaces_are_left_adjoint() {
    for p in [2, 3] {
        let m = mat(p);
        let unit = LinearizationUnit::new(m);
        let counit = LinearizationCounit::new(m);
        check::naturality(&unit, &[0, 1, 2, 3], LIMIT).unwrap();
        check::naturality(&counit, &[0, 1, 2], LIMIT).unwrap();
        let (l, u) = (Linearization::new(m), UnderlyingSet::new(m));
        for n in 0..4 {
            let left = m
                .pre_compose(
                    &l.apply_morphism(&unit.component(&n).unwrap()).unwrap(),
                    &counit.component(&n).unwrap(),
                )
                .unwrap();
            assert_eq!(left, m.identity_morphism(&n));
        }
        for n in 0..3 {
            let un = u.apply_object(&n).unwrap();
            let right = FinSets
                .pre_compose(
                    &unit.component(&un).unwrap(),
                    &u.apply_morphism(&counit.component(&n).unwrap()).unwrap(),
                )
                .unwrap();
            assert_eq!(right, FinSets.identity_morphism(&un));
        }
    }
}

/// Evaluation and restriction preserve everything (limits and colimits of
/// `C`-sets are pointwise). The tests `0..3` in finite sets detect
/// isomorphisms on both sides (`1` for limits, `2` for colimits), and the
/// representables of `0 → 1` detect them for the limits of restriction
/// (Yoneda); its colimits are checked pointwise, through the evaluations,
/// as a cocone of `C`-sets is a colimit iff every evaluation of it is one.
#[test]
fn evaluation_and_restriction_preserve_everything() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g);
    let shapes = graph_shapes(&csets, &x);
    for at in [0, 1] {
        let ev = Evaluation::new(csets.clone(), at).unwrap();
        preservation(&ev, &shapes, &[0, 1, 2], [true; 8]);
    }
    let arrow = chain(2);
    let arrow_sets = Copresheaves::new(Arc::clone(&arrow));
    let representables: Vec<CSet> = (0..2)
        .map(|a| Arc::new(Copresheaf::representable(Arc::clone(&arrow), a)))
        .collect();
    let restriction = Restriction::new(source_map(&arrow, &g));
    let t = &representables;
    assert!(check::preserves_terminal_object(&restriction, t, LIMIT).unwrap());
    assert!(check::preserves_direct_product(&restriction, &shapes.objects, t, LIMIT).unwrap());
    assert!(check::preserves_equalizer(&restriction, &shapes.parallel, t, LIMIT).unwrap());
    assert!(check::preserves_fiber_product(&restriction, &shapes.cospan, t, LIMIT).unwrap());
    for at in [0, 1] {
        let pointwise = Composite::new(
            Restriction::new(source_map(&arrow, &g)),
            Evaluation::new(arrow_sets.clone(), at).unwrap(),
        )
        .unwrap();
        preservation(&pointwise, &shapes, &[0, 1, 2], [true; 8]);
    }
}

/// `Hom(a, −)` preserves limits, and not these colimits but the initial
/// object: `Hom(2, 0) = 0`, while `Hom(2, 1 + 1)` has 4 elements, `id` and
/// the swap of `2` identify 2 of the 4 maps `2 → 2` in pairs (2 classes,
/// not 1), and the pushout of `2 ← 1 → 3` has 16 maps from `2`, not 12.
#[test]
fn representables_preserve_limits() {
    let sets = set_shapes();
    let hom2 = Representable::new(FinSets, 2, LIMIT);
    let limits_only = [true, true, true, true, true, false, false, false];
    preservation(&hom2, &sets, &[0, 1, 2], limits_only);
    // `Hom(0, −)` is constant `1`: it keeps the limits, not the initial
    // object.
    let hom0 = Representable::new(FinSets, 0, LIMIT);
    assert!(!check::preserves_initial_object(&hom0, &[0, 1], LIMIT).unwrap());
    assert!(check::preserves_direct_product(&hom0, &[2, 3], &[0, 1], LIMIT).unwrap());

    // In matrices, `Hom(1, −)` is the underlying set (see below).
    let m = mat(2);
    let hom1 = Representable::new(m, 1, LIMIT);
    let expected = [true, true, true, true, false, false, false, false];
    preservation(&hom1, &matrix_shapes(&m), &[0, 1, 2], expected);

    // In the chain `0 ≤ 1 ≤ 2`, products are minima and coproducts maxima.
    let finite = FiniteCategory::new(chain(3));
    let hom = Representable::new(finite, 0, LIMIT);
    assert!(check::preserves_direct_product(&hom, &[1, 2], &[0, 1, 2], LIMIT).unwrap());
    assert!(!check::preserves_coproduct(&hom, &[1, 2], &[0, 1, 2], LIMIT).unwrap());
}

/// The left adjoint `Linearization` preserves colimits, the right adjoint
/// `UnderlyingSet` limits, and neither these of the other side. `L 1 =
/// F_p` is not terminal; `L(2 × 2) → L 2 ⊕ L 2` has rank 3, as has the
/// comparison for the fiber product over `1`; `e_0 + e_1` is equalized by
/// `L id` and `L swap`, which equalize no element. `U 0 = 1` is not
/// initial; the images of the injections of `F_p ⊕ F_p` meet at `0`; the
/// set quotient by `(x, 0) ~ (0, x)` has `p² − p + 1` classes, not `p`;
/// and the comparison from the set pushout of `x ↦ (x, 0)` and `x ↦ 0`
/// (with `p²` elements, as `U P`) to `U P` identifies `(x, y)` with `(x',
/// y)`.
#[test]
fn free_and_forgetful_preservation() {
    let sets = set_shapes();
    for p in [2, 3] {
        let m = mat(p);
        let l = Linearization::new(m);
        let colimits_only = [false, false, false, false, true, true, true, true];
        preservation(&l, &sets, &[0, 1], colimits_only);
        let u = UnderlyingSet::new(m);
        let limits_only = [true, true, true, true, false, false, false, false];
        preservation(&u, &matrix_shapes(&m), &[0, 1, 2], limits_only);
    }
}

/// `− × A ⊣ (−)^A` in finite sets: `− × 2` preserves colimits, and also
/// the connected limits (equalizers, fiber products), but not `1 × 2 = 2`
/// or `(2 × 2) × 2 = 8 ≠ (2 × 2) × (2 × 2)`; `(−)^2 = Hom(2, −)` preserves
/// limits.
#[test]
fn product_and_exponential_preservation() {
    let sets = set_shapes();
    let product = ProductWith::new(FinSets, 2);
    let expected = [false, false, true, true, true, true, true, true];
    preservation(&product, &sets, &[0, 1, 2], expected);
    let exponential = ExponentialWith::new(FinSets, 2);
    let limits_only = [true, true, true, true, true, false, false, false];
    preservation(&exponential, &sets, &[0, 1, 2], limits_only);
}

/// A cone that is not a cone is refused; the colimit check of a functor
/// is the limit check of its opposite.
#[test]
fn preservation_inputs() {
    let hom = Representable::new(FinSets, 1, LIMIT);
    let product = FinSets.direct_product(&[2, 2]).unwrap();
    let condition = ConeCondition::product(&[2, 2]);
    let wrong = Cone {
        vertex: 4,
        legs: vec![product.legs[0].clone()],
    };
    assert_eq!(
        check::preserves_limit(&hom, &wrong, &condition, &[0, 1], LIMIT),
        Err(Error::NotACone)
    );
    assert!(check::preserves_limit(&hom, &product, &condition, &[0, 1], LIMIT).unwrap());
    let coproduct = Opposite(FinSets).direct_product(&[2, 2]).unwrap();
    let op = OppositeFunctor::new(&hom);
    assert_eq!(
        check::preserves_limit(&op, &coproduct, &condition, &[0, 1], LIMIT).unwrap(),
        check::preserves_colimit(&hom, &coproduct, &condition, &[0, 1], LIMIT).unwrap()
    );
}
