//! Monoidal structures by definition: the monoidal, braided, symmetric and
//! closed axioms for the cartesian and cocartesian structures of finite
//! sets, matrices and graphs, and for the Kronecker product of matrices;
//! the comonoid laws of the diagonals; and a broken structure rejected.
use caylex_cap::{
    BraidedMonoidalCategory, CSet, CartesianMonoidal, Category, CocartesianMonoidal, Copresheaves,
    Error, FinSets, FiniteHomSets, Matrix, MatrixCategory, MonoidalCategory, Result, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

#[test]
fn finite_sets() {
    let objects = [0, 1, 2];
    let cartesian = CartesianMonoidal(FinSets);
    check::monoidal_axioms(&cartesian, &objects, LIMIT).unwrap();
    check::braided_axioms(&cartesian, &objects, true, LIMIT).unwrap();
    check::closed_monoidal_axioms(&cartesian, &objects, LIMIT).unwrap();
    let cocartesian = CocartesianMonoidal(FinSets);
    check::monoidal_axioms(&cocartesian, &objects, LIMIT).unwrap();
    check::braided_axioms(&cocartesian, &objects, true, LIMIT).unwrap();
}

/// The Kronecker product (strict, symmetric, closed with the matrix units)
/// and the biproduct, as products and as coproducts.
#[test]
fn matrices() {
    // The bifunctor law is checked over the pairs of composable pairs of
    // listed morphisms, about 250 000 Kronecker products among `0..=2` over
    // `F_2`; so the monoidal axioms are checked there once, and otherwise on
    // `0..=1`, while the braiding and the closed structure (whose checks
    // are over pairs of morphisms at most) are checked on `0..=2`.
    let m = MatrixCategory::new(2).unwrap();
    check::monoidal_axioms(&m, &[0, 1, 2], LIMIT).unwrap();
    for (p, objects) in [(2, vec![0, 1]), (3, vec![0, 1])] {
        let m = MatrixCategory::new(p).unwrap();
        check::monoidal_axioms(&m, &objects, LIMIT).unwrap();
        check::monoidal_axioms(&CartesianMonoidal(m), &objects, LIMIT).unwrap();
        check::braided_axioms(&CartesianMonoidal(m), &objects, true, LIMIT).unwrap();
        check::monoidal_axioms(&CocartesianMonoidal(m), &objects, LIMIT).unwrap();
    }
    for p in [2, 3] {
        let m = MatrixCategory::new(p).unwrap();
        check::braided_axioms(&m, &[0, 1, 2], true, LIMIT).unwrap();
        check::closed_monoidal_axioms(&m, &[0, 1, 2], LIMIT).unwrap();
    }
    // `(x ⊗ y) · (A ⊗ B) = (x · A) ⊗ (y · B)` for row vectors.
    let m = MatrixCategory::new(5).unwrap();
    let a = m.matrix(2, 3, vec![1, 2, 3, 4, 0, 1]).unwrap();
    let b = m.matrix(2, 2, vec![2, 1, 0, 3]).unwrap();
    let (x, y) = (
        m.matrix(1, 2, vec![3, 1]).unwrap(),
        m.matrix(1, 2, vec![1, 4]).unwrap(),
    );
    let left = m
        .pre_compose(&m.kronecker(&x, &y).unwrap(), &m.kronecker(&a, &b).unwrap())
        .unwrap();
    let right = m
        .kronecker(
            &m.pre_compose(&x, &a).unwrap(),
            &m.pre_compose(&y, &b).unwrap(),
        )
        .unwrap();
    assert_eq!(left, right);
}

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

#[test]
fn graphs_are_cartesian_and_cocartesian() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let objects = [
        graph(&g, 1, vec![0], vec![0]),
        graph(&g, 2, vec![0], vec![1]),
    ];
    check::monoidal_axioms(&CartesianMonoidal(csets.clone()), &objects, LIMIT).unwrap();
    check::braided_axioms(&CartesianMonoidal(csets.clone()), &objects, true, LIMIT).unwrap();
    check::monoidal_axioms(&CocartesianMonoidal(csets.clone()), &objects, LIMIT).unwrap();
    check::braided_axioms(&CocartesianMonoidal(csets), &objects, true, LIMIT).unwrap();
}

/// The diagonal and the deletion make every object a commutative
/// comonoid: `Δ ; (id × !) = ρ⁻¹`, `Δ ; σ = Δ`; dually for the codiagonal.
#[test]
fn diagonals() {
    let cartesian = CartesianMonoidal(FinSets);
    for a in 0..4 {
        let delta = cartesian.diagonal(&a).unwrap();
        let id = FinSets.identity_morphism(&a);
        let counit = cartesian
            .tensor_product_on_morphisms(&id, &cartesian.delete(&a).unwrap())
            .unwrap();
        assert_eq!(
            FinSets.pre_compose(&delta, &counit).unwrap(),
            cartesian.right_unitor_inverse(&a).unwrap()
        );
        assert_eq!(
            FinSets
                .pre_compose(&delta, &cartesian.braiding(&a, &a).unwrap())
                .unwrap(),
            delta
        );
        let cocartesian = CocartesianMonoidal(FinSets);
        let nabla = cocartesian.codiagonal(&a).unwrap();
        let unit = cocartesian
            .tensor_product_on_morphisms(&id, &cocartesian.create(&a).unwrap())
            .unwrap();
        assert_eq!(
            FinSets.pre_compose(&unit, &nabla).unwrap(),
            cocartesian.right_unitor(&a).unwrap()
        );
    }
}

/// The Kronecker product with the braiding as its associator: the ends are
/// right whenever two of the factors agree, but the pentagon fails.
struct Twisted(MatrixCategory);

impl Category for Twisted {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.0.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.0.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.0.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.0.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, _: &usize) -> bool {
        true
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.0.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for Twisted {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        self.0.morphisms(a, b, limit)
    }
}

impl MonoidalCategory for Twisted {
    fn tensor_unit(&self) -> Result<usize> {
        self.0.tensor_unit()
    }
    fn tensor_product_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.0.tensor_product_on_objects(a, b)
    }
    fn tensor_product_on_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.0.tensor_product_on_morphisms(f, g)
    }
    /// `σ_{a ⊗ b, c}`, read as an endomorphism of `F_p^{a b c}`.
    fn associator_left_to_right(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.0.braiding(&(a * b), c)
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.0.braiding(c, &(a * b))
    }
    fn left_unitor(&self, a: &usize) -> Result<Matrix> {
        self.0.left_unitor(a)
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.0.left_unitor_inverse(a)
    }
    fn right_unitor(&self, a: &usize) -> Result<Matrix> {
        self.0.right_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.0.right_unitor_inverse(a)
    }
}

#[test]
fn broken_structures_are_rejected() {
    let twisted = Twisted(MatrixCategory::new(2).unwrap());
    assert!(matches!(
        check::monoidal_axioms(&twisted, &[1, 2, 3], LIMIT),
        Err(Error::AxiomFails(_))
    ));
}
