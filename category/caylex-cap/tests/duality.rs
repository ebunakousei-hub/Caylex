//! Daggers and duals by definition: matrices over `F_p` (transpose, the
//! Kronecker product, self-dual objects) and finite relations (converse,
//! cartesian product of sets) are dagger compact; the derived closed
//! structure, the pivotal structure of a symmetry, products of categories;
//! traces and dimensions; and broken structures rejected.
use caylex_cap::duality::{self, is_isometry, is_self_adjoint, is_unitary};
use caylex_cap::{
    CanonicalPivotal, CartesianMonoidal, Category, DaggerCategory, Error, FinMap, FinRel, FinSets,
    FiniteHomSets, Matrix, MatrixCategory, MonoidalCategory, PivotalCategory, ProductCategory,
    Relation, Result, RigidClosed, RigidMonoidalCategory, check,
};

const LIMIT: usize = 1 << 16;

#[test]
fn matrices_are_dagger_compact() {
    for (p, objects) in [(2, vec![0, 1, 2]), (3, vec![0, 1, 2])] {
        let m = MatrixCategory::new(p).unwrap();
        check::dagger_axioms(&m, &objects, LIMIT).unwrap();
        check::rigid_axioms(&m, &objects, LIMIT).unwrap();
        check::pivotal_axioms(&m, &objects, LIMIT).unwrap();
        check::spherical_axioms(&m, &objects, LIMIT).unwrap();
        check::dagger_monoidal_coherence(&m, &objects).unwrap();
        check::dagger_braided_coherence(&m, &objects).unwrap();
        check::dagger_duality_coherence(&m, &objects).unwrap();
        check::closed_monoidal_axioms(&RigidClosed(m), &[0, 1, 2], LIMIT).unwrap();
        check::monoidal_coherence(&m, &[0, 1, 2, 3]).unwrap();
        check::braided_coherence(&m, &[0, 1, 2, 3], true).unwrap();
        check::ribbon_axioms(&m, &[0, 1, 2], LIMIT).unwrap();
    }
    let m = MatrixCategory::new(2).unwrap();
    check::dagger_monoidal_axioms(&m, &[0, 1, 2], LIMIT).unwrap();
}

#[test]
fn matrix_traces_and_dimensions() {
    let m = MatrixCategory::new(7).unwrap();
    let a = m.matrix(3, 3, vec![1, 2, 3, 4, 5, 6, 0, 1, 2]).unwrap();
    // `tr = 1 + 5 + 2 = 8 ≡ 1`.
    let tr = duality::left_trace(&m, &a).unwrap();
    assert_eq!(tr.entries(), &[1]);
    assert_eq!(duality::right_trace(&m, &a).unwrap(), tr);
    for n in 0..9 {
        let d = duality::left_dimension(&m, &n).unwrap();
        assert_eq!(d.entries(), &[(n % 7) as u32]);
    }
    // The mate is the transpose, and the derived one agrees.
    let b = m.matrix(2, 3, vec![1, 2, 3, 4, 5, 6]).unwrap();
    assert_eq!(m.dual_on_morphisms(&b).unwrap(), b.transpose());
    assert_eq!(
        duality::left_dual_on_morphisms(&m, &b).unwrap(),
        b.transpose()
    );
    assert_eq!(
        duality::right_dual_on_morphisms(&m, &b).unwrap(),
        b.transpose()
    );
    // `δ` is the identity, and the twist of a symmetric category is too.
    for n in 0..4 {
        assert_eq!(
            duality::morphism_to_bidual(&m, &n).unwrap(),
            m.identity_morphism(&n)
        );
        assert_eq!(duality::twist(&m, &n).unwrap(), m.identity_morphism(&n));
    }
    // Permutation matrices are unitary (orthogonal); a coordinate
    // embedding is an isometry and not unitary.
    let swap = m.matrix(2, 2, vec![0, 1, 1, 0]).unwrap();
    assert!(is_unitary(&m, &swap).unwrap());
    assert!(is_self_adjoint(&m, &swap).unwrap());
    let embed = m.matrix(1, 2, vec![1, 0]).unwrap();
    assert!(is_isometry(&m, &embed).unwrap());
    assert!(!is_unitary(&m, &embed).unwrap());
}

fn rel(n: usize, m: usize, pairs: &[(usize, usize)]) -> Relation {
    FinRel.relation(n, m, pairs).unwrap()
}

#[test]
fn relations_are_dagger_compact() {
    let objects = [0, 1, 2];
    check::category_axioms(&FinRel, &[0, 1, 2, 3], LIMIT).unwrap();
    check::dagger_axioms(&FinRel, &[0, 1, 2, 3], LIMIT).unwrap();
    check::monoidal_axioms(&FinRel, &objects, LIMIT).unwrap();
    check::braided_axioms(&FinRel, &objects, true, LIMIT).unwrap();
    check::rigid_axioms(&FinRel, &objects, LIMIT).unwrap();
    check::pivotal_axioms(&FinRel, &objects, LIMIT).unwrap();
    check::spherical_axioms(&FinRel, &[0, 1, 2, 3], LIMIT).unwrap();
    check::ribbon_axioms(&FinRel, &objects, LIMIT).unwrap();
    check::dagger_monoidal_axioms(&FinRel, &objects, LIMIT).unwrap();
    check::dagger_braided_coherence(&FinRel, &objects).unwrap();
    check::dagger_duality_coherence(&FinRel, &objects).unwrap();
    check::closed_monoidal_axioms(&RigidClosed(FinRel), &objects, LIMIT).unwrap();
    // The biproducts: products and coproducts are the disjoint union.
    for factors in [vec![], vec![2], vec![1, 2], vec![2, 0, 1]] {
        check::direct_product(&FinRel, &factors, &[0, 1, 2], LIMIT).unwrap();
        check::coproduct(&FinRel, &factors, &[0, 1, 2], LIMIT).unwrap();
    }
    check::terminal_object(&FinRel, &[0, 1, 2], LIMIT).unwrap();
    check::initial_object(&FinRel, &[0, 1, 2], LIMIT).unwrap();
    check::monoidal_axioms(&CartesianMonoidal(FinRel), &[0, 1], LIMIT).unwrap();
}

#[test]
fn relation_traces() {
    let r = rel(3, 3, &[(0, 1), (1, 2), (2, 0)]);
    let s = rel(3, 3, &[(0, 1), (1, 1)]);
    let empty = rel(1, 1, &[]);
    let one = FinRel.identity_morphism(&1);
    assert_eq!(duality::left_trace(&FinRel, &r).unwrap(), empty);
    assert_eq!(duality::left_trace(&FinRel, &s).unwrap(), one);
    assert_eq!(duality::left_dimension(&FinRel, &0).unwrap(), empty);
    assert_eq!(duality::left_dimension(&FinRel, &5).unwrap(), one);
    // Composition, converse and tensor on a small example.
    let f = rel(2, 3, &[(0, 0), (0, 2), (1, 1)]);
    let g = rel(3, 2, &[(0, 1), (2, 0), (2, 1)]);
    assert_eq!(
        FinRel.pre_compose(&f, &g).unwrap(),
        rel(2, 2, &[(0, 0), (0, 1)])
    );
    assert_eq!(
        FinRel.dagger(&f).unwrap(),
        rel(3, 2, &[(0, 0), (2, 0), (1, 1)])
    );
    let t = FinRel
        .tensor_product_on_morphisms(&f, &rel(1, 2, &[(0, 1)]))
        .unwrap();
    assert_eq!(t.pairs(), vec![(0, 1), (0, 5), (1, 3)]);
    // Wide relations cross word boundaries in the tensor product.
    let wide = FinRel
        .relation_from_fn(2, 70, |x, y| (x + y) % 3 == 0)
        .unwrap();
    let both = FinRel.tensor_product_on_morphisms(&wide, &wide).unwrap();
    for (x, y) in [(0, 0), (1, 69), (3, 4899), (2, 139)] {
        let ((x1, x2), (y1, y2)) = ((x / 2, x % 2), (y / 70, y % 70));
        assert_eq!(
            both.contains(x, y),
            wide.contains(x1, y1) && wide.contains(x2, y2)
        );
    }
    assert!(FinRel.is_well_defined_morphism(&both));
}

/// The graph of a map `f` is an isometry (`f ; f† = id`) exactly when `f`
/// is injective, and `f† ; f = id` exactly when it is surjective.
#[test]
fn graphs_of_maps() {
    let images = |f: &FinMap| f.images().iter().map(|&x| x as usize).collect::<Vec<_>>();
    let f = FinMap::new(3, 4, vec![0, 2, 3]).unwrap();
    let g = FinMap::new(3, 2, vec![0, 1, 1]).unwrap();
    let (gf, gg) = (
        FinRel.graph(4, &images(&f)).unwrap(),
        FinRel.graph(2, &images(&g)).unwrap(),
    );
    assert!(is_isometry(&FinRel, &gf).unwrap());
    assert!(!is_isometry(&FinRel, &gg).unwrap());
    let back = |r: &Relation| FinRel.pre_compose(&FinRel.dagger(r).unwrap(), r).unwrap();
    assert_eq!(back(&gg), FinRel.identity_morphism(&2));
    assert_ne!(back(&gf), FinRel.identity_morphism(&4));
    // The graph is a functor: the graph of a composite is the composite.
    let h = FinMap::new(4, 2, vec![1, 0, 0, 1]).unwrap();
    let fh = FinSets.pre_compose(&f, &h).unwrap();
    assert_eq!(
        FinRel.graph(2, &images(&fh)).unwrap(),
        FinRel
            .pre_compose(&gf, &FinRel.graph(2, &images(&h)).unwrap())
            .unwrap()
    );
}

#[test]
fn canonical_pivotal_and_products() {
    // The pivotal structure of the symmetry of matrices and relations is
    // the one they have.
    let m = MatrixCategory::new(3).unwrap();
    let c = CanonicalPivotal(m);
    check::pivotal_axioms(&c, &[0, 1, 2], LIMIT).unwrap();
    check::spherical_axioms(&c, &[0, 1, 2], LIMIT).unwrap();
    for n in 0..3 {
        assert_eq!(
            c.right_evaluation_for_dual(&n).unwrap(),
            m.right_evaluation_for_dual(&n).unwrap()
        );
    }
    check::pivotal_axioms(&CanonicalPivotal(FinRel), &[0, 1, 2], LIMIT).unwrap();
    let p = ProductCategory(MatrixCategory::new(2).unwrap(), FinRel);
    let objects = [(0, 1), (1, 1), (2, 1), (1, 2)];
    check::dagger_axioms(&p, &objects, LIMIT).unwrap();
    check::rigid_axioms(&p, &objects, LIMIT).unwrap();
    check::pivotal_axioms(&p, &objects, LIMIT).unwrap();
    check::spherical_axioms(&p, &objects, LIMIT).unwrap();
    check::dagger_duality_coherence(&p, &objects).unwrap();
}

/// Matrices over `F_3` with the evaluation scaled by `ev`, and the right
/// duality data of the object `at` scaled by `right` (and `right⁻¹`).
#[derive(Clone, Debug, PartialEq)]
struct Scaled {
    m: MatrixCategory,
    ev: u32,
    at: usize,
    right: u32,
}

macro_rules! delegate {
    () => {
        type Object = usize;
        type Morphism = Matrix;
        fn source(&self, f: &Matrix) -> usize {
            self.m.source(f)
        }
        fn range(&self, f: &Matrix) -> usize {
            self.m.range(f)
        }
        fn identity_morphism(&self, a: &usize) -> Matrix {
            self.m.identity_morphism(a)
        }
        fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
            self.m.pre_compose(f, g)
        }
        fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
            f == g
        }
        fn is_well_defined_object(&self, _: &usize) -> bool {
            true
        }
        fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
            self.m.is_well_defined_morphism(f)
        }
    };
}

impl Category for Scaled {
    delegate!();
}
impl FiniteHomSets for Scaled {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        self.m.morphisms(a, b, limit)
    }
}
impl MonoidalCategory for Scaled {
    fn tensor_unit(&self) -> Result<usize> {
        Ok(1)
    }
    fn tensor_product_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.m.tensor_product_on_objects(a, b)
    }
    fn tensor_product_on_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.m.tensor_product_on_morphisms(f, g)
    }
    fn associator_left_to_right(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.m.associator_left_to_right(a, b, c)
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.m.associator_right_to_left(a, b, c)
    }
    fn left_unitor(&self, a: &usize) -> Result<Matrix> {
        self.m.left_unitor(a)
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.m.left_unitor_inverse(a)
    }
    fn right_unitor(&self, a: &usize) -> Result<Matrix> {
        self.m.right_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.m.right_unitor_inverse(a)
    }
}
fn scale(m: &MatrixCategory, f: &Matrix, x: u32) -> Matrix {
    let p = m.field().characteristic();
    let entries = f
        .entries()
        .iter()
        .map(|&e| (e as u64 * x as u64 % p as u64) as u32)
        .collect();
    m.matrix(f.rows(), f.cols(), entries).unwrap()
}
impl RigidMonoidalCategory for Scaled {
    fn dual_on_objects(&self, a: &usize) -> Result<usize> {
        Ok(*a)
    }
    fn evaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        Ok(scale(&self.m, &self.m.evaluation_for_dual(a)?, self.ev))
    }
    fn coevaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        self.m.coevaluation_for_dual(a)
    }
}
impl PivotalCategory for Scaled {
    fn right_evaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        let x = if *a == self.at { self.right } else { 1 };
        Ok(scale(&self.m, &self.m.right_evaluation_for_dual(a)?, x))
    }
    fn right_coevaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        let p = self.m.field().characteristic();
        let x = if *a == self.at { self.right } else { 1 };
        // `x⁻¹` mod `p` by Fermat.
        let inv = (0..p)
            .find(|&y| (x as u64 * y as u64) % p as u64 == 1)
            .unwrap();
        Ok(scale(&self.m, &self.m.right_coevaluation_for_dual(a)?, inv))
    }
}

#[test]
fn broken_duals_are_rejected() {
    let m = MatrixCategory::new(3).unwrap();
    let bad_ev = Scaled {
        m,
        ev: 2,
        at: 0,
        right: 1,
    };
    assert_eq!(
        check::rigid_coherence(&bad_ev, &[1]),
        Err(Error::AxiomFails(
            "first snake: (coev ⊗ id) ; α ; (id ⊗ ev) ≠ id_a"
        ))
    );
    let fine = Scaled {
        m,
        ev: 1,
        at: 0,
        right: 1,
    };
    check::pivotal_axioms(&fine, &[0, 1, 2], LIMIT).unwrap();
    // `δ_1 = 2` (right data of `F_3^1` scaled by 2 and 2⁻¹ = 2): the right
    // snakes hold and `δ` is natural on `F_3^1`, but `1 ⊗ 1 = 1` keeps the
    // scaled data while the composite ones are scaled twice, `4 = 1`: not
    // monoidal.
    let at_one = Scaled {
        m,
        ev: 1,
        at: 1,
        right: 2,
    };
    assert_eq!(
        check::pivotal_coherence(&at_one, &[1]),
        Err(Error::AxiomFails(
            "the pivotal structure is not monoidal: φ^L_{a,b} ≠ φ^R_{a,b}"
        ))
    );
    // `δ_2 = 2`: monoidal on `{1, 2}` (`1 ⊗ 2 = 2` keeps one factor 2, and
    // `2 ⊗ 2 = 4` gets `2 · 2 = 1`), but not natural: a map `F_3 → F_3^2`
    // does not commute with the scalars `1` and `2`.
    let at_two = Scaled {
        m,
        ev: 1,
        at: 2,
        right: 2,
    };
    check::pivotal_coherence(&at_two, &[1, 2]).unwrap();
    assert_eq!(
        check::pivotal_axioms(&at_two, &[1, 2], LIMIT),
        Err(Error::AxiomFails(
            "the pivotal structure is not natural: left and right mates differ"
        ))
    );
    // A non-symmetric "dagger": the identity on morphisms is not even
    // well typed on non-square matrices.
    #[derive(Clone, Debug, PartialEq)]
    struct NoDagger(MatrixCategory);
    impl Category for NoDagger {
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
    impl FiniteHomSets for NoDagger {
        fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
            self.0.morphisms(a, b, limit)
        }
    }
    impl DaggerCategory for NoDagger {
        fn dagger(&self, f: &Matrix) -> Result<Matrix> {
            // The transpose followed by doubling: not involutive over F_3.
            Ok(scale(&self.0, &f.transpose(), 2))
        }
    }
    assert_eq!(
        check::dagger_axioms(&NoDagger(m), &[1, 2], LIMIT),
        Err(Error::AxiomFails("id† ≠ id"))
    );
}
