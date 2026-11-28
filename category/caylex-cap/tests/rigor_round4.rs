//! The rigor review of round 4: checks of the fusion categories, their
//! modular data and the duality checks against answers known
//! independently of the constructors' formulas.
//!
//! - **Gauge invariance.** Replacing the basis vector `v^{ab}_c` of `Hom(c, a
//!   ⊗ b)` by `u^{ab}_c v^{ab}_c` transforms the symbols of this crate's
//!   conventions (`α` takes the basis `e` to `Σ_f F_{e,f} f`, `σ` takes
//!   `v^{ab}_c` to `R^{ab}_c v^{ba}_c`) by `F^{abc}_{d;e,f} ↦ u^{ab}_e u^{ec}_d
//!   / (u^{bc}_f u^{af}_d) F`, `R^{ab}_c ↦ (u^{ab}_c / u^{ba}_c) R` and, for
//!   the same pivotal structure, `t_a ↦ t_a u^{a* a}_0 / u^{a a*}_0`. It is a
//!   braided monoidal equivalence, so the constructors must accept the
//!   transformed symbols and the dimensions, twists, `S`, `T`, Gauss sums,
//!   central charge and Frobenius–Schur indicators must not change. The
//!   pivotal coefficients themselves do change with the gauge (for simples
//!   that are not self-dual), and R-symbols transformed the other way,
//!   `(u^{ba}_c / u^{ab}_c) R` (the rule of the convention that defines
//!   `R^{ab}_c` by `σ_{b,a}` taking `v^{ba}_c` to `R^{ab}_c v^{ab}_c`), fail
//!   the hexagons.
//! - **`Rep(S_3)`**, its F- and R-symbols computed outside the crate from
//!   explicit intertwiners of the irreducible representations over `Q`
//!   (`docs/monoidal-2026-11-27.md` §11.1): dimensions `1, 1, 2`, global
//!   dimension `|S_3| = 6`, symmetric, trivial twists, `s_{ab} = d_a d_b`,
//!   a unique pivotal structure (trivial universal grading); and the
//!   canonical pivotal structure of its symmetry ([`CanonicalPivotal`]) on
//!   a category whose associator is not the identity.
//! - **Pointed categories.** `Vec_{S_3}` (non-commutative fusion rules: no
//!   braiding), `Vec_{Z/2 × Z/2}^ω` for a trilinear `ω` (a 3-cocycle), and a
//!   function that is not a 3-cocycle (rejected by the pentagon).
//! - **Cyclic anyons `Z_n^{(p)}`** against closed forms: `θ_a = e^{πi p a² /
//!   n}`, `s_{ab} = e^{2πi p a b / n}`, the central charge from the
//!   quadratic Gauss sum computed in floating point outside the crate, and
//!   modularity iff `gcd(p, n) = 1`.
//! - **Perturbed symbols** are rejected, entry by entry.
//! - **Reduction modulo primes** commutes with every computed quantity.
//! - **Right duals from a braiding** that is not symmetric: the formulas
//!   `ev' = σ ; ev`, `coev' = coev ; σ` do not give right duals (semion), and
//!   `coev' = coev ; σ⁻¹` gives right duals whose `δ` (Drinfeld's morphism)
//!   is natural and not monoidal.
//! - Boundary cases: rank 1, the zero object, objects of the wrong length,
//!   indices out of range, elements of another field, the largest
//!   cyclotomic order, overflow.
use caylex_cap::fusion::examples;
use caylex_cap::{
    BraidedMonoidalCategory, CanonicalPivotal, Category, Cyclotomic, CyclotomicNumber, DenseMatrix,
    Error, Field, FiniteField, FiniteHomSets, FusionCategory, FusionMorphism, FusionRules,
    MonoidalCategory, PivotalCategory, PrimeField, Result, RigidMonoidalCategory,
    SymmetricMonoidalCategory, check, duality,
};
use std::collections::HashMap;

const LIMIT: usize = 1 << 16;

type K = Cyclotomic;
type E = CyclotomicNumber;

/// A deterministic sequence of small integers.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self, m: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % m
    }
}

// ----- gauge transformations -----

type Gauge = HashMap<(usize, usize, usize), E>;

/// A random gauge: `u^{ab}_c = ±m ζ^j` with `1 ≤ m ≤ 3` for `a, b ≠ 0`.
fn random_gauge(c: &FusionCategory<K>, rng: &mut Lcg) -> Gauge {
    let k = c.field();
    let n = u64::from(k.order());
    let mut u = HashMap::new();
    for a in 1..c.rank() {
        for b in 1..c.rank() {
            for &x in c.rules().products(a, b) {
                let m = rng.next(3) as i64 + 1;
                let sign = if rng.next(2) == 0 { 1 } else { -1 };
                let z = k.zeta(rng.next(n) as i64).unwrap();
                u.insert((a, b, x), k.times(&k.integer(sign * m), &z).unwrap());
            }
        }
    }
    u
}

/// `u^{ab}_c`, `1` when `a` or `b` is the unit (to keep the symbols
/// normalized).
fn gauge_value(k: &K, u: &Gauge, a: usize, b: usize, x: usize) -> E {
    if a == 0 || b == 0 {
        k.one()
    } else {
        u[&(a, b, x)].clone()
    }
}

/// The category with every symbol transformed by the gauge `u`, through the
/// checked constructors (see the module documentation).
fn gauged(c: &FusionCategory<K>, u: &Gauge) -> Result<FusionCategory<K>> {
    gauged_with(c, u, false)
}

/// [`gauged`], or with the R-symbols transformed by `u^{ba}_c / u^{ab}_c`
/// (`reversed`).
fn gauged_with(c: &FusionCategory<K>, u: &Gauge, reversed: bool) -> Result<FusionCategory<K>> {
    let k = c.field().clone();
    let g = |a, b, x| gauge_value(&k, u, a, b, x);
    let mut out = FusionCategory::new(k.clone(), c.rules().clone(), |[a, b, cc, d, e, f]| {
        let num = k.times(&g(a, b, e), &g(e, cc, d))?;
        let den = k.times(&g(b, cc, f), &g(a, f, d))?;
        k.times(
            &k.divide(&num, &den)?,
            c.f_symbol([a, b, cc, d, e, f]).unwrap(),
        )
    })?;
    if c.is_braided() {
        out = out.with_braiding(|[a, b, x]| {
            let ratio = if reversed {
                k.divide(&g(b, a, x), &g(a, b, x))?
            } else {
                k.divide(&g(a, b, x), &g(b, a, x))?
            };
            k.times(&ratio, c.r_symbol([a, b, x]).unwrap())
        })?;
    }
    if c.is_pivotal() {
        out = out.with_pivotal(transported_pivotal(c, u)?)?;
    }
    Ok(out)
}

/// The pivotal coefficients of the same pivotal structure after the gauge
/// `u`: `t_a u^{a* a}_0 / u^{a a*}_0`.
fn transported_pivotal(c: &FusionCategory<K>, u: &Gauge) -> Result<Vec<E>> {
    let k = c.field();
    (0..c.rank())
        .map(|a| {
            let d = c.rules().dual(a);
            let ratio = k.divide(&gauge_value(k, u, d, a, 0), &gauge_value(k, u, a, d, 0))?;
            k.times(c.pivotal_coefficient(a).unwrap(), &ratio)
        })
        .collect()
}

/// The gauge-invariant data of a pivotal fusion category.
#[derive(Debug, PartialEq)]
struct Invariants {
    dimensions: Vec<E>,
    right_dimensions: Vec<E>,
    global_dimension: E,
    spherical: bool,
    braided: Option<BraidedInvariants>,
}

#[derive(Debug, PartialEq)]
struct BraidedInvariants {
    twists: Vec<E>,
    s: DenseMatrix<E>,
    t: DenseMatrix<E>,
    gauss_sums: (E, E),
    modular: bool,
    central_charge: Option<(u64, u64)>,
    indicators: Option<Vec<E>>,
}

fn invariants(c: &FusionCategory<K>) -> Invariants {
    let braided = c.is_braided().then(|| {
        let modular = c.is_modular().unwrap();
        BraidedInvariants {
            twists: c.twists().unwrap(),
            s: c.s_matrix().unwrap(),
            t: c.t_matrix().unwrap(),
            gauss_sums: c.gauss_sums().unwrap(),
            modular,
            central_charge: modular.then(|| c.central_charge_mod_4().unwrap()),
            indicators: modular.then(|| c.frobenius_schur_indicators().unwrap()),
        }
    });
    Invariants {
        dimensions: c.dimensions().unwrap(),
        right_dimensions: c.right_dimensions().unwrap(),
        global_dimension: c.global_dimension().unwrap(),
        spherical: c.is_spherical().unwrap(),
        braided,
    }
}

/// The examples, with `Rep(S_3)` and a Deligne product.
fn examples_to_gauge() -> Vec<(&'static str, FusionCategory<K>)> {
    vec![
        ("Fibonacci", examples::fibonacci().unwrap()),
        ("Ising", examples::ising().unwrap()),
        ("semion", examples::semion().unwrap()),
        ("toric code", examples::toric_code().unwrap()),
        ("Z_3^(2)", examples::cyclic_anyons(3, 2).unwrap()),
        ("Z_4^(1)", examples::cyclic_anyons(4, 1).unwrap()),
        ("Z_4^(2)", examples::cyclic_anyons(4, 2).unwrap()),
        ("Vec_Z5^ω2", examples::pointed(5, 2).unwrap()),
        ("Rep(S_3)", rep_s3()),
        (
            "Fib ⊠ semion",
            examples::fibonacci()
                .unwrap()
                .embed(&Cyclotomic::new(20).unwrap())
                .unwrap()
                .deligne_product(
                    &examples::semion()
                        .unwrap()
                        .embed(&Cyclotomic::new(20).unwrap())
                        .unwrap(),
                )
                .unwrap(),
        ),
    ]
}

#[test]
fn gauge_transformations_are_accepted_and_change_no_invariant() {
    let mut rng = Lcg(2026);
    for (name, c) in examples_to_gauge() {
        let before = invariants(&c);
        for round in 0..2 {
            let u = random_gauge(&c, &mut rng);
            let g = gauged(&c, &u).unwrap_or_else(|e| panic!("{name}, round {round}: {e:?}"));
            assert_eq!(invariants(&g), before, "{name}, round {round}");
            if before.braided.as_ref().is_some_and(|b| b.modular) {
                g.check_modular_relations().unwrap();
            }
            // The generic coherence checks, independently of the
            // constructors' explicit formulas.
            let simples = g.simples();
            check::monoidal_coherence(&g, &simples).unwrap();
            check::rigid_coherence(&g, &simples).unwrap();
            check::pivotal_coherence(&g, &simples).unwrap();
            if g.is_braided() {
                check::braided_coherence(&g, &simples, false).unwrap();
                check::ribbon_coherence(&g, &simples).unwrap();
            }
        }
    }
}

/// The direction of the gauge rule for R: with `u^{σψ}_σ = 2` (`u = 1`
/// elsewhere), Ising's symbols transformed by `(u^{ab} / u^{ba}) R` are
/// accepted with the same invariants, and by `(u^{ba} / u^{ab}) R` rejected
/// by a hexagon.
#[test]
fn the_direction_of_the_gauge_rule_for_r() {
    let ising = examples::ising().unwrap();
    let k = ising.field().clone();
    let mut u = Gauge::new();
    for a in 1..3 {
        for b in 1..3 {
            for &x in ising.rules().products(a, b) {
                u.insert((a, b, x), k.one());
            }
        }
    }
    u.insert((1, 2, 1), k.integer(2));
    let good = gauged(&ising, &u).unwrap();
    assert_ne!(good.r_symbol([1, 2, 1]), ising.r_symbol([1, 2, 1]));
    assert_eq!(invariants(&good), invariants(&ising));
    assert!(matches!(
        gauged_with(&ising, &u, true),
        Err(Error::AxiomFails(_))
    ));
}

/// The pivotal coefficients are not gauge invariant: for `Z_3^{(2)}` with
/// `u^{12}_0 = 2` (and `u = 1` elsewhere), the untransported coefficients
/// are not a pivotal structure of the new gauge (`u^{12}_0 / u^{21}_0 = 2`
/// would have to be a character value of `Z/3`), while the transported ones
/// are, with the same dimensions.
#[test]
fn pivotal_coefficients_depend_on_the_gauge() {
    let c = examples::cyclic_anyons(3, 2).unwrap();
    let k = c.field().clone();
    let mut u = Gauge::new();
    for a in 1..3 {
        for b in 1..3 {
            for &x in c.rules().products(a, b) {
                u.insert((a, b, x), k.one());
            }
        }
    }
    u.insert((1, 2, 0), k.integer(2));
    let g = gauged(&c, &u).unwrap();
    let t = transported_pivotal(&c, &u).unwrap();
    assert_ne!(t[1], *c.pivotal_coefficient(1).unwrap());
    assert_eq!(g.dimensions().unwrap(), c.dimensions().unwrap());
    let untransported = (0..3)
        .map(|a| c.pivotal_coefficient(a).unwrap().clone())
        .collect();
    assert_eq!(
        g.without_pivotal().with_pivotal(untransported).unwrap_err(),
        Error::AxiomFails("the pivotal structure is not monoidal: φ^L_{a,b} ≠ φ^R_{a,b}")
    );
}

// ----- Rep(S_3) -----

/// The rules of `Rep(S_3)`: `0` trivial, `1` sign, `2` the standard
/// representation; `1 ⊗ 1 = 0`, `1 ⊗ 2 = 2`, `2 ⊗ 2 = 0 + 1 + 2`.
fn rep_s3_rules() -> FusionRules {
    FusionRules::from_fn(3, |a, b| match (a, b) {
        (0, x) | (x, 0) => vec![x],
        (1, 1) => vec![0],
        (1, 2) | (2, 1) => vec![2],
        _ => vec![0, 1, 2],
    })
    .unwrap()
}

/// The F-symbols of `Rep(S_3)` that are not `1`, in the gauge of the
/// intertwiners chosen by the script of the record (the null vectors of the
/// equivariance equations for the generators `(123) ↦ [[0, −1], [1, −1]]`,
/// `(12) ↦ [[0, 1], [1, 0]]`), as `(indices, numerator, denominator)`.
const REP_S3_F: &[([usize; 6], i64, i64)] = &[
    ([1, 1, 2, 2, 0, 2], -1, 3),
    ([1, 2, 2, 0, 2, 1], -3, 2),
    ([1, 2, 2, 1, 2, 0], 2, 1),
    ([1, 2, 2, 2, 2, 2], -1, 1),
    ([2, 1, 1, 2, 2, 0], -3, 1),
    ([2, 1, 2, 0, 2, 2], -1, 1),
    ([2, 1, 2, 1, 2, 2], -1, 1),
    ([2, 2, 1, 0, 1, 2], 2, 3),
    ([2, 2, 1, 1, 0, 2], -1, 2),
    ([2, 2, 1, 2, 2, 2], -1, 1),
    ([2, 2, 2, 1, 2, 2], -1, 1),
    ([2, 2, 2, 2, 0, 0], 1, 2),
    ([2, 2, 2, 2, 0, 1], -1, 4),
    ([2, 2, 2, 2, 0, 2], 1, 6),
    ([2, 2, 2, 2, 1, 1], -1, 2),
    ([2, 2, 2, 2, 1, 2], -1, 3),
    ([2, 2, 2, 2, 2, 0], 3, 1),
    ([2, 2, 2, 2, 2, 1], 3, 2),
    ([2, 2, 2, 2, 2, 2], 0, 1),
];

fn rep_s3_unbraided() -> Result<FusionCategory<K>> {
    let k = Cyclotomic::new(1)?;
    FusionCategory::new(k.clone(), rep_s3_rules(), |index| {
        match REP_S3_F.iter().find(|(i, _, _)| *i == index) {
            Some(&(_, n, d)) => k.rational(n, d),
            None => Ok(k.one()),
        }
    })
}

/// `Rep(S_3)` with the symmetry (`R^{22}_1 = −1`: the sign representation
/// sits antisymmetrically in `V ⊗ V`) and the pivotal structure of
/// dimensions `1, 1, 2`.
fn rep_s3() -> FusionCategory<K> {
    let c = rep_s3_unbraided().unwrap();
    let k = c.field().clone();
    let c = c
        .with_braiding(|[a, b, x]| {
            Ok(if (a, b, x) == (2, 2, 1) {
                k.integer(-1)
            } else {
                k.one()
            })
        })
        .unwrap();
    let t = [1, 1, 2]
        .iter()
        .enumerate()
        .map(|(a, &d)| k.divide(&k.integer(d), c.evaluation_scalar(c.rules().dual(a))))
        .collect::<Result<Vec<_>>>()
        .unwrap();
    c.with_pivotal(t).unwrap()
}

#[test]
fn rep_s3_from_intertwiners() {
    let c = rep_s3();
    let k = c.field().clone();
    let int = |n: i64| k.integer(n);
    // `dim Rep(G) = |G|`, without the pivotal structure.
    assert_eq!(c.global_dimension().unwrap(), int(6));
    assert_eq!(c.dimensions().unwrap(), vec![int(1), int(1), int(2)]);
    assert!(c.is_spherical().unwrap());
    // Symmetric, with trivial twists; `s_{ab} = d_a d_b`, so not modular.
    let simples = c.simples();
    check::braided_coherence(&c, &simples, true).unwrap();
    check::ribbon_coherence(&c, &simples).unwrap();
    assert_eq!(c.twists().unwrap(), vec![int(1); 3]);
    let d = [1, 1, 2];
    let expected: Vec<_> = (0..9).map(|i| int(d[i / 3] * d[i % 3])).collect();
    assert_eq!(c.s_matrix().unwrap().entries(), &expected[..]);
    assert!(!c.is_modular().unwrap());
    // The universal grading of `Rep(S_3)` is trivial (the centre of `S_3`
    // is), so the pivotal structure is unique: changing a sign is rejected.
    for flip in [1, 2] {
        let mut t: Vec<_> = (0..3)
            .map(|a| c.pivotal_coefficient(a).unwrap().clone())
            .collect();
        t[flip] = k.negate(&t[flip]).unwrap();
        assert!(c.without_pivotal().with_pivotal(t).is_err(), "flip {flip}");
    }
    // The other braidings of the fusion rules are not this symmetry: with
    // `R^{22}_1 = +1` the hexagons fail.
    let all_one = c.without_braiding().with_braiding(|_| Ok(k.one()));
    assert!(matches!(all_one, Err(Error::AxiomFails(_))));
}

/// Delegates the structure of a fusion category, kept in the field `c`, to
/// a wrapper.
macro_rules! delegate_fusion {
    ($name:ident) => {
        impl<F: Field> Category for $name<F> {
            type Object = Vec<usize>;
            type Morphism = FusionMorphism<F::Element>;
            fn source(&self, f: &Self::Morphism) -> Vec<usize> {
                self.c.source(f)
            }
            fn range(&self, f: &Self::Morphism) -> Vec<usize> {
                self.c.range(f)
            }
            fn identity_morphism(&self, a: &Vec<usize>) -> Self::Morphism {
                self.c.identity_morphism(a)
            }
            fn pre_compose(
                &self,
                f: &Self::Morphism,
                g: &Self::Morphism,
            ) -> Result<Self::Morphism> {
                self.c.pre_compose(f, g)
            }
            fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
                self.c.is_equal_for_morphisms(f, g)
            }
            fn is_well_defined_object(&self, a: &Vec<usize>) -> bool {
                self.c.is_well_defined_object(a)
            }
            fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool {
                self.c.is_well_defined_morphism(f)
            }
        }
        impl<F: FiniteField> FiniteHomSets for $name<F> {
            fn morphisms(
                &self,
                a: &Vec<usize>,
                b: &Vec<usize>,
                limit: usize,
            ) -> Result<Vec<Self::Morphism>> {
                self.c.morphisms(a, b, limit)
            }
        }
        impl<F: Field> MonoidalCategory for $name<F> {
            fn tensor_unit(&self) -> Result<Vec<usize>> {
                self.c.tensor_unit()
            }
            fn tensor_product_on_objects(
                &self,
                a: &Vec<usize>,
                b: &Vec<usize>,
            ) -> Result<Vec<usize>> {
                self.c.tensor_product_on_objects(a, b)
            }
            fn tensor_product_on_morphisms(
                &self,
                f: &Self::Morphism,
                g: &Self::Morphism,
            ) -> Result<Self::Morphism> {
                self.c.tensor_product_on_morphisms(f, g)
            }
            fn associator_left_to_right(
                &self,
                a: &Vec<usize>,
                b: &Vec<usize>,
                x: &Vec<usize>,
            ) -> Result<Self::Morphism> {
                self.c.associator_left_to_right(a, b, x)
            }
            fn associator_right_to_left(
                &self,
                a: &Vec<usize>,
                b: &Vec<usize>,
                x: &Vec<usize>,
            ) -> Result<Self::Morphism> {
                self.c.associator_right_to_left(a, b, x)
            }
            fn left_unitor(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.left_unitor(a)
            }
            fn left_unitor_inverse(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.left_unitor_inverse(a)
            }
            fn right_unitor(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.right_unitor(a)
            }
            fn right_unitor_inverse(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.right_unitor_inverse(a)
            }
        }
        impl<F: Field> BraidedMonoidalCategory for $name<F> {
            fn braiding(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.braiding(a, b)
            }
            fn braiding_inverse(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.braiding_inverse(a, b)
            }
        }
        impl<F: Field> RigidMonoidalCategory for $name<F> {
            fn dual_on_objects(&self, a: &Vec<usize>) -> Result<Vec<usize>> {
                self.c.dual_on_objects(a)
            }
            fn evaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.evaluation_for_dual(a)
            }
            fn coevaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
                self.c.coevaluation_for_dual(a)
            }
        }
    };
}

/// A fusion category whose braiding is declared symmetric (for
/// [`CanonicalPivotal`]); the caller checks that it is.
#[derive(Clone, Debug, PartialEq)]
struct Symmetric<F: Field> {
    c: FusionCategory<F>,
}
delegate_fusion!(Symmetric);
impl<F: Field> SymmetricMonoidalCategory for Symmetric<F> {}

/// The pivotal structure of the symmetry of `Rep(S_3)`, `ev' = σ ; ev`,
/// `coev' = coev ; σ`, through [`CanonicalPivotal`], on a category whose
/// associator is not the identity (the earlier tests had only strict
/// ones): it is pivotal and spherical, and it is the structure of
/// dimensions `1, 1, 2` (the right duality data agree).
#[test]
fn canonical_pivotal_on_a_non_strict_category() {
    let c = rep_s3();
    let simples = c.simples();
    let canonical = CanonicalPivotal(Symmetric { c: c.clone() });
    check::pivotal_coherence(&canonical, &simples).unwrap();
    check::spherical_coherence(&canonical, &simples).unwrap();
    for a in &simples {
        assert_eq!(
            canonical.right_evaluation_for_dual(a).unwrap(),
            c.right_evaluation_for_dual(a).unwrap()
        );
        assert_eq!(
            canonical.right_coevaluation_for_dual(a).unwrap(),
            c.right_coevaluation_for_dual(a).unwrap()
        );
    }
    // Over F_5, by listing: naturality, sphericality, on non-simple objects.
    let c5 = c.reduce(5, 1).unwrap();
    let canonical = CanonicalPivotal(Symmetric { c: c5 });
    let objects = [vec![0, 0, 1], vec![1, 1, 0], vec![1, 0, 1]];
    check::pivotal_axioms(&canonical, &objects, LIMIT).unwrap();
    check::spherical_axioms(&canonical, &objects, LIMIT).unwrap();
}

/// Right duality data from a braiding: `ev'_a = σ_{a,a*} ; ev_a` and
/// `coev'_a = coev_a ; σ_{a,a*}` (`inverse: false`, the formulas of
/// `CanonicalPivotal`), or `coev'_a = coev_a ; σ⁻¹_{a*,a}` (`inverse:
/// true`).
#[derive(Clone, Debug, PartialEq)]
struct BraidingDuals<F: Field> {
    c: FusionCategory<F>,
    inverse: bool,
}
delegate_fusion!(BraidingDuals);
impl<F: Field> PivotalCategory for BraidingDuals<F> {
    fn right_evaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        let da = self.c.dual_on_objects(a)?;
        self.c
            .pre_compose(&self.c.braiding(a, &da)?, &self.c.evaluation_for_dual(a)?)
    }
    fn right_coevaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        let da = self.c.dual_on_objects(a)?;
        let swap = if self.inverse {
            self.c.braiding_inverse(&da, a)?
        } else {
            self.c.braiding(a, &da)?
        };
        self.c.pre_compose(&self.c.coevaluation_for_dual(a)?, &swap)
    }
}

/// The claim of the first version of `CanonicalPivotal`'s documentation,
/// that for a braiding that is not symmetric "the same formulas give right
/// duals", fails for the semion: the right snake is `R² = −1`. With `σ⁻¹`
/// in the coevaluation they are right duals, whose `δ` is Drinfeld's
/// morphism `u`: natural (the left and right mates agree, by listing over
/// `F_5`), and not monoidal, `u_{a⊗b} = (u_a ⊗ u_b) (σ_{b,a} σ_{a,b})⁻¹`.
#[test]
fn right_duals_from_a_braiding_that_is_not_symmetric() {
    let semion = examples::semion().unwrap().without_pivotal();
    let s = semion.simples();
    let same = BraidingDuals {
        c: semion.clone(),
        inverse: false,
    };
    assert_eq!(
        check::pivotal_coherence(&same, &s),
        Err(Error::AxiomFails(
            "first right snake: (coev' ⊗ id) ; α ; (id ⊗ ev') ≠ id_{a*}"
        ))
    );
    let drinfeld = BraidingDuals {
        c: semion.clone(),
        inverse: true,
    };
    assert_eq!(
        check::pivotal_coherence(&drinfeld, &s),
        Err(Error::AxiomFails(
            "the pivotal structure is not monoidal: φ^L_{a,b} ≠ φ^R_{a,b}"
        ))
    );
    // Right snakes alone: the coherence check on the simple `s` without
    // the pair `(s, s)` would be the snakes of `s` and of `s ⊗ s = 1`; the
    // naturality, by listing.
    let drinfeld5 = BraidingDuals {
        c: semion.reduce(5, 2).unwrap(),
        inverse: true,
    };
    let objects = [vec![1, 0], vec![0, 1], vec![1, 1]];
    for a in &objects {
        for b in &objects {
            for f in drinfeld5.morphisms(a, b, LIMIT).unwrap() {
                assert_eq!(
                    duality::left_dual_on_morphisms(&drinfeld5, &f).unwrap(),
                    duality::right_dual_on_morphisms(&drinfeld5, &f).unwrap()
                );
            }
        }
    }
    // For a symmetric braiding the two formulas agree and are pivotal.
    let rep = rep_s3().without_pivotal();
    for inverse in [false, true] {
        let c = BraidingDuals {
            c: rep.clone(),
            inverse,
        };
        check::pivotal_coherence(&c, &rep.simples()).unwrap();
    }
}

// ----- pointed categories -----

/// `S_3` as permutations of `0..3` (`0` the identity), with `(g h)(x) =
/// g(h(x))`.
fn s3_elements() -> Vec<[usize; 3]> {
    vec![
        [0, 1, 2],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
        [1, 2, 0],
        [2, 0, 1],
    ]
}

#[test]
fn pointed_categories() {
    // `Vec_{S_3}`: the trivial 3-cocycle is accepted; the fusion rules are
    // not commutative, so a braiding is refused.
    let g = s3_elements();
    let index = |p: [usize; 3]| g.iter().position(|&q| q == p).unwrap();
    let rules = FusionRules::from_fn(6, |a, b| {
        let (x, y) = (g[a], g[b]);
        vec![index([x[y[0]], x[y[1]], x[y[2]]])]
    })
    .unwrap();
    let k = Cyclotomic::new(1).unwrap();
    let vec_s3 = FusionCategory::new(k.clone(), rules, |_| Ok(k.one())).unwrap();
    assert_eq!(
        vec_s3.clone().with_braiding(|_| Ok(k.one())).unwrap_err(),
        Error::AxiomFails("the fusion rules are not commutative, so there is no braiding")
    );
    let vec_s3 = vec_s3.with_pivotal(vec![k.one(); 6]).unwrap();
    assert!(vec_s3.is_spherical().unwrap());
    assert_eq!(vec_s3.global_dimension().unwrap(), k.integer(6));
    check::monoidal_coherence(&vec_s3, &[vec![1, 1, 0, 0, 0, 0], vec![0, 0, 0, 0, 1, 1]]).unwrap();

    // `Vec_{Z/2 × Z/2}^ω` with `ω(a, b, c) = (−1)^{a_1 b_2 c_1}`, trilinear
    // hence a 3-cocycle; `a = 2 a_1 + a_2`.
    let klein = FusionRules::from_fn(4, |a, b| vec![a ^ b]).unwrap();
    let omega = FusionCategory::new(k.clone(), klein.clone(), |[a, b, c, ..]| {
        Ok(k.integer(if (a >> 1) & b & (c >> 1) & 1 == 1 {
            -1
        } else {
            1
        }))
    })
    .unwrap();
    let t = (0..4)
        .map(|a| k.invert(omega.evaluation_scalar(a)))
        .collect::<Result<Vec<_>>>()
        .unwrap();
    let omega = omega.with_pivotal(t).unwrap();
    assert_eq!(omega.dimensions().unwrap(), vec![k.one(); 4]);
    assert!(omega.is_spherical().unwrap());
    // A function that is not a 3-cocycle: `−1` at `(m, m, m)` only for `m =
    // (1, 0)` (`δω(m, m, m, (0, 1)) = −1`).
    let not_a_cocycle = FusionCategory::new(k.clone(), klein, |[a, b, c, ..]| {
        Ok(k.integer(if (a, b, c) == (2, 2, 2) { -1 } else { 1 }))
    });
    assert_eq!(
        not_a_cocycle.unwrap_err(),
        Error::AxiomFails("pentagon (on simple objects)")
    );
}

// ----- cyclic anyons against closed forms -----

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// `Z_n^{(p)}` for `p n` even: `d_a = 1`, `θ_a = ζ_{2n}^{p a²}`, `s_{ab} =
/// ζ_{2n}^{2 p a b}`, `dim = n`, modular iff `gcd(p, n) = 1`, and the
/// central charge `c ≡ 4 arg(p_+) / π (mod 4)` with `p_+ = Σ_a e^{πi p a²
/// / n}` summed in floating point here. The Frobenius–Schur indicator of
/// the self-dual `n/2` is `ω(n/2, n/2, n/2) = (−1)^{p n / 2}` (the
/// indicator of an invertible self-dual object of a pointed category with
/// dimensions `1`, from my knowledge), and `0` off the self-dual simples.
#[test]
fn cyclic_anyons_against_closed_forms() {
    for (n, p) in [
        (2, 1),
        (2, 3),
        (3, 2),
        (4, 1),
        (4, 2),
        (4, 3),
        (5, 2),
        (5, 4),
        (6, 1),
        (6, 2),
        (6, 5),
        (8, 3),
    ] {
        let c = examples::cyclic_anyons(n, p as i64).unwrap();
        let k = c.field().clone();
        let z = |j: usize| k.zeta(j as i64).unwrap();
        assert_eq!(c.dimensions().unwrap(), vec![k.one(); n]);
        let thetas: Vec<_> = (0..n).map(|a| z(p * a * a)).collect();
        assert_eq!(c.twists().unwrap(), thetas, "θ of Z_{n}^({p})");
        let s: Vec<_> = (0..n * n).map(|i| z(2 * p * (i / n) * (i % n))).collect();
        assert_eq!(c.s_matrix().unwrap().entries(), &s[..], "S of Z_{n}^({p})");
        assert_eq!(c.global_dimension().unwrap(), k.integer(n as i64));
        let modular = gcd(p, n) == 1;
        assert_eq!(c.is_modular().unwrap(), modular, "Z_{n}^({p})");
        // θ_{a*} = θ_a and d_{a*} = d_a, used by the derivation of
        // (ST)³ = p_+ E S².
        for a in 0..n {
            assert_eq!(thetas[(n - a) % n], thetas[a]);
        }
        if !modular {
            continue;
        }
        c.check_modular_relations().unwrap();
        let (re, im) = (0..n).fold((0.0f64, 0.0f64), |(re, im), a| {
            let angle = std::f64::consts::PI * (p * a * a) as f64 / n as f64;
            (re + angle.cos(), im + angle.sin())
        });
        let expected = (4.0 * im.atan2(re) / std::f64::consts::PI).rem_euclid(4.0);
        let (num, den) = c.central_charge_mod_4().unwrap();
        let got = num as f64 / den as f64;
        assert!(
            (got - expected).abs() < 1e-9 || (got - expected).abs() > 4.0 - 1e-9,
            "c of Z_{n}^({p}): {got} vs {expected}"
        );
        let nu = c.frobenius_schur_indicators().unwrap();
        for (a, x) in nu.iter().enumerate() {
            let expected = if a == 0 {
                1
            } else if 2 * a == n {
                if (p * n / 2) % 2 == 0 { 1 } else { -1 }
            } else {
                0
            };
            assert_eq!(*x, k.integer(expected), "ν_2({a}) of Z_{n}^({p})");
        }
    }
}

/// The documentation of `cyclic_anyons`: the pentagon holds iff `p n` is
/// even. For odd `n`, every odd `p` tried is rejected by the pentagon and
/// every even `p` accepted.
#[test]
fn cyclic_anyons_pentagon_iff_pn_even() {
    for n in [3usize, 5, 7] {
        for p in 1..=6i64 {
            let c = examples::cyclic_anyons(n, p);
            if p % 2 == 1 {
                assert_eq!(
                    c.unwrap_err(),
                    Error::AxiomFails("pentagon (on simple objects)"),
                    "Z_{n}^({p})"
                );
            } else {
                assert!(c.is_ok(), "Z_{n}^({p})");
            }
        }
    }
}

// ----- perturbed symbols -----

/// Every F-symbol with no unit among `a, b, c`, changed alone (doubled, or
/// `1` if it is `0`), is rejected; so is every R-symbol with `a, b ≠ 0`,
/// doubled.
#[test]
fn perturbed_symbols_are_rejected() {
    for (name, c) in [
        ("Fibonacci", examples::fibonacci().unwrap()),
        ("Ising", examples::ising().unwrap()),
        ("Z_3^(2)", examples::cyclic_anyons(3, 2).unwrap()),
        ("toric code", examples::toric_code().unwrap()),
        ("Rep(S_3)", rep_s3()),
    ] {
        let k = c.field().clone();
        let r = c.rank();
        let mut admissible = Vec::new();
        for a in 1..r {
            for b in 1..r {
                for x in 1..r {
                    for d in 0..r {
                        for e in 0..r {
                            for f in 0..r {
                                if c.f_symbol([a, b, x, d, e, f]).is_some() {
                                    admissible.push([a, b, x, d, e, f]);
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(!admissible.is_empty());
        for &at in &admissible {
            let perturbed = FusionCategory::new(k.clone(), c.rules().clone(), |index| {
                let value = c.f_symbol(index).unwrap().clone();
                if index != at {
                    Ok(value)
                } else if k.is_zero(&value) {
                    Ok(k.one())
                } else {
                    k.times(&value, &k.integer(2))
                }
            });
            assert!(
                matches!(perturbed, Err(Error::AxiomFails(_))),
                "{name}: F at {at:?} accepted"
            );
        }
        let plain = c.without_braiding();
        for a in 1..r {
            for b in 1..r {
                for &x in c.rules().products(a, b) {
                    let perturbed = plain.clone().with_braiding(|[a2, b2, x2]| {
                        let value = c.r_symbol([a2, b2, x2]).unwrap().clone();
                        if (a2, b2, x2) == (a, b, x) {
                            k.times(&value, &k.integer(2))
                        } else {
                            Ok(value)
                        }
                    });
                    assert!(
                        matches!(perturbed, Err(Error::AxiomFails(_))),
                        "{name}: R at {:?} accepted",
                        (a, b, x)
                    );
                }
            }
        }
    }
}

// ----- reduction modulo primes -----

/// Every quantity computed over `Q(ζ_n)` maps by the reduction to the
/// quantity computed over `F_p` in the reduced category.
fn assert_reduction_commutes(c: &FusionCategory<K>, p: u32, root: u32) {
    let red = c
        .field()
        .reduction(PrimeField::new(p).unwrap(), root)
        .unwrap();
    let cp = c.reduce(p, root).unwrap();
    let map = |v: Vec<E>| {
        v.iter()
            .map(|x| red.apply(x).unwrap())
            .collect::<Vec<u32>>()
    };
    let map_matrix = |m: DenseMatrix<E>| m.map(|x| red.apply(x)).unwrap();
    let r = c.rank();
    for a in 0..r {
        assert_eq!(
            *cp.evaluation_scalar(a),
            red.apply(c.evaluation_scalar(a)).unwrap()
        );
        for b in 0..r {
            for x in 0..r {
                for d in 0..r {
                    for e in 0..r {
                        for f in 0..r {
                            let index = [a, b, x, d, e, f];
                            assert_eq!(
                                cp.f_symbol(index).copied(),
                                c.f_symbol(index).map(|v| red.apply(v).unwrap())
                            );
                        }
                    }
                }
                assert_eq!(
                    cp.r_symbol([a, b, x]).copied(),
                    c.r_symbol([a, b, x]).map(|v| red.apply(v).unwrap())
                );
            }
        }
    }
    assert_eq!(cp.dimensions().unwrap(), map(c.dimensions().unwrap()));
    assert_eq!(
        cp.right_dimensions().unwrap(),
        map(c.right_dimensions().unwrap())
    );
    assert_eq!(
        cp.global_dimension().unwrap(),
        red.apply(&c.global_dimension().unwrap()).unwrap()
    );
    assert_eq!(cp.is_spherical().unwrap(), c.is_spherical().unwrap());
    if !c.is_braided() {
        return;
    }
    assert_eq!(cp.twists().unwrap(), map(c.twists().unwrap()));
    assert_eq!(cp.s_matrix().unwrap(), map_matrix(c.s_matrix().unwrap()));
    assert_eq!(cp.t_matrix().unwrap(), map_matrix(c.t_matrix().unwrap()));
    assert_eq!(
        cp.charge_conjugation().unwrap(),
        map_matrix(c.charge_conjugation().unwrap())
    );
    let (plus, minus) = c.gauss_sums().unwrap();
    assert_eq!(
        cp.gauss_sums().unwrap(),
        (red.apply(&plus).unwrap(), red.apply(&minus).unwrap())
    );
    if c.is_modular().unwrap() {
        assert!(cp.is_modular().unwrap());
        assert_eq!(
            cp.frobenius_schur_indicators().unwrap(),
            map(c.frobenius_schur_indicators().unwrap())
        );
        cp.check_modular_relations().unwrap();
    }
}

#[test]
fn reductions_commute_with_every_quantity() {
    // (category, p, a primitive n-th root of unity mod p)
    assert_reduction_commutes(&examples::fibonacci().unwrap(), 11, 3);
    assert_reduction_commutes(&examples::fibonacci().unwrap(), 31, 2);
    assert_reduction_commutes(&examples::ising().unwrap(), 17, 3);
    assert_reduction_commutes(&examples::ising().unwrap(), 97, 8);
    assert_reduction_commutes(&examples::semion().unwrap(), 13, 5);
    assert_reduction_commutes(&examples::toric_code().unwrap(), 7, 1);
    assert_reduction_commutes(&examples::cyclic_anyons(3, 2).unwrap(), 7, 3);
    assert_reduction_commutes(&examples::cyclic_anyons(4, 1).unwrap(), 17, 2);
    assert_reduction_commutes(&examples::pointed(5, 2).unwrap(), 11, 3);
    assert_reduction_commutes(&rep_s3(), 5, 1);
    assert_reduction_commutes(&rep_s3(), 7, 1);
    // The denominators 2, 3 of Rep(S_3) have no image mod 2 or 3.
    assert_eq!(rep_s3().reduce(3, 1).unwrap_err(), Error::NotInvertible);
    // Reduction commutes with the Deligne product and with embeddings:
    // Q(ζ_5) → Q(ζ_10) → F_11 with ζ_10 ↦ 6 is ζ_5 ↦ 6² = 3.
    let fib = examples::fibonacci().unwrap();
    let f11 = fib.reduce(11, 3).unwrap();
    assert_eq!(
        fib.deligne_product(&fib).unwrap().reduce(11, 3).unwrap(),
        f11.deligne_product(&f11).unwrap()
    );
    let k10 = Cyclotomic::new(10).unwrap();
    assert_eq!(fib.embed(&k10).unwrap().reduce(11, 6).unwrap(), f11);
}

// ----- the modular derivation's assumptions, and ribbon vs spherical -----

/// The derivation of `(ST)³ = p_+ E S²` uses `d_{a*} = d_a` and `θ_{a*} =
/// θ_a` (spherical, ribbon). On the examples with simples that are not
/// self-dual both hold; with a pivotal structure that is not spherical
/// (`Z_3^{(2)}` twisted by the character `χ(a) = ω^a`, `ω = e^{2πi/3}`) the
/// twist is not a ribbon structure (`θ_{a*} = θ_a χ(a)⁻¹ ≠ θ_a χ(a)`), and
/// the modular relations are not claimed.
#[test]
fn dual_symmetry_of_dimensions_and_twists() {
    for c in [
        examples::cyclic_anyons(3, 2).unwrap(),
        examples::cyclic_anyons(5, 2).unwrap(),
        examples::cyclic_anyons(8, 3).unwrap(),
        examples::fibonacci().unwrap(),
        examples::ising().unwrap(),
    ] {
        let (d, theta) = (c.dimensions().unwrap(), c.twists().unwrap());
        for a in 0..c.rank() {
            let da = c.rules().dual(a);
            assert_eq!(d[da], d[a]);
            assert_eq!(theta[da], theta[a]);
        }
    }
    let c = examples::cyclic_anyons(3, 2).unwrap();
    let k = c.field().clone();
    let omega = k.zeta(2).unwrap();
    let t = (0..3)
        .map(|a| {
            k.times(
                c.pivotal_coefficient(a).unwrap(),
                &k.power(&omega, a as i64)?,
            )
        })
        .collect::<Result<Vec<_>>>()
        .unwrap();
    let twisted = c.without_pivotal().with_pivotal(t).unwrap();
    assert!(!twisted.is_spherical().unwrap());
    assert_eq!(
        check::ribbon_coherence(&twisted, &twisted.simples()),
        Err(Error::AxiomFails("θ_{a*} ≠ (θ_a)*"))
    );
    assert!(!twisted.is_modular().unwrap());
    assert!(matches!(
        twisted.check_modular_relations(),
        Err(Error::NotWellDefined(_))
    ));
    // The global dimension does not see the pivotal structure.
    assert_eq!(
        twisted.global_dimension().unwrap(),
        c.global_dimension().unwrap()
    );
}

/// The pivotal structures of `Z_3^{(2)}` are its reference structure times
/// the characters of the universal grading group `Z/3`: among `t_ref · (χ_1,
/// χ_2)` with `χ_i ∈ {1, ω, ω², −1, 2}`, exactly the three with `(χ_1, χ_2)
/// = (ω^j, ω^{2j})` are accepted (the torsor, from my knowledge of EGNO),
/// checked against `pivotal_coherence` (monoidality iff `φ^L = φ^R`).
#[test]
fn pivotal_structures_are_a_torsor_under_characters() {
    let c = examples::cyclic_anyons(3, 2).unwrap();
    let k = c.field().clone();
    let omega = k.zeta(2).unwrap();
    let omega2 = k.zeta(4).unwrap();
    let values = [
        k.one(),
        omega.clone(),
        omega2.clone(),
        k.integer(-1),
        k.integer(2),
    ];
    let mut accepted = Vec::new();
    for (i, x1) in values.iter().enumerate() {
        for (j, x2) in values.iter().enumerate() {
            let t = vec![
                k.one(),
                k.times(c.pivotal_coefficient(1).unwrap(), x1).unwrap(),
                k.times(c.pivotal_coefficient(2).unwrap(), x2).unwrap(),
            ];
            if c.without_pivotal().with_pivotal(t).is_ok() {
                accepted.push((i, j));
            }
        }
    }
    assert_eq!(accepted, vec![(0, 0), (1, 2), (2, 1)]);
}

// ----- daggers -----

/// The conjugate transpose is compatible with the duality (`ev' = coev†`,
/// `coev' = ev†`) only if every dimension `d^L_a = t_a e_{a*}` is `1`, as
/// `coev_a` is the basis vector, of norm 1 for this dagger: the toric code
/// and the semion (`t_s = −1`) are; the semion with `t_s = 1` (`d_s = −1`)
/// and Ising (`d_σ = √2`, although its F- and R-symbols are unitary) are
/// not. (A unitary pivotal structure would need the vertices of `Hom(c, a ⊗
/// b)` weighted by `√(d_a d_b / d_c)`.)
#[test]
fn dagger_and_duality() {
    for c in [examples::toric_code().unwrap(), examples::semion().unwrap()] {
        check::dagger_duality_coherence(&c, &c.simples()).unwrap();
    }
    let semion = examples::semion().unwrap();
    let k = semion.field().clone();
    let other = semion
        .without_pivotal()
        .with_pivotal(vec![k.one(), k.one()])
        .unwrap();
    assert_eq!(
        check::dagger_duality_coherence(&other, &other.simples()),
        Err(Error::AxiomFails("ev'_a ≠ coev_a†"))
    );
    let ising = examples::ising().unwrap();
    check::dagger_braided_coherence(&ising, &ising.simples()).unwrap();
    assert_eq!(
        check::dagger_duality_coherence(&ising, &ising.simples()),
        Err(Error::AxiomFails("ev'_a ≠ coev_a†"))
    );
}

// ----- the boundary -----

#[test]
fn rank_one_and_the_zero_object() {
    let k = Cyclotomic::new(1).unwrap();
    let vec = FusionCategory::new(
        k.clone(),
        FusionRules::new(1, vec![vec![0]]).unwrap(),
        |_| Ok(k.one()),
    )
    .unwrap()
    .with_braiding(|_| Ok(k.one()))
    .unwrap()
    .with_pivotal(vec![k.one()])
    .unwrap();
    assert!(vec.is_modular().unwrap());
    vec.check_modular_relations().unwrap();
    assert_eq!(vec.central_charge_mod_4().unwrap(), (0, 1));
    assert_eq!(vec.frobenius_schur_indicators().unwrap(), vec![k.one()]);
    // The zero object: dimension 0, and it is a zero for ⊗.
    let fib = examples::fibonacci().unwrap();
    let zero = vec![0, 0];
    let d = fib
        .scalar(&duality::left_dimension(&fib, &zero).unwrap())
        .unwrap();
    assert!(fib.field().is_zero(&d));
    assert_eq!(
        fib.tensor_product_on_objects(&zero, &vec![3, 2]).unwrap(),
        zero
    );
    check::monoidal_coherence(&fib, &[zero.clone(), vec![0, 1]]).unwrap();
    check::pivotal_coherence(&fib, &[zero.clone(), vec![1, 1]]).unwrap();
    check::ribbon_coherence(&fib, &[zero]).unwrap();
}

/// Objects of the wrong length and indices out of range are errors or
/// `None`, never a panic or a value.
#[test]
fn wrong_objects_and_indices() {
    let fib = examples::fibonacci().unwrap();
    let bad = vec![1, 0, 0];
    assert!(fib.tensor_product_on_objects(&bad, &bad).is_err());
    assert!(fib.dual_on_objects(&bad).is_err());
    assert!(fib.associator_left_to_right(&bad, &bad, &bad).is_err());
    assert!(fib.braiding(&bad, &vec![0, 1]).is_err());
    assert!(fib.left_unitor(&bad).is_err());
    assert!(check::rigid_coherence(&fib, std::slice::from_ref(&bad)).is_err());
    assert!(check::monoidal_coherence(&fib, std::slice::from_ref(&bad)).is_err());
    let id = fib.identity_morphism(&bad);
    assert!(!fib.is_well_defined_morphism(&id));
    assert!(fib.tensor_product_on_morphisms(&id, &id).is_err());
    assert!(duality::left_trace(&fib, &id).is_err());
    // `f_symbol` and `r_symbol` return `None` off the admissible indices,
    // also for simples out of range.
    assert_eq!(fib.f_symbol([1, 1, 1, 1, 0, 2]), None);
    assert_eq!(fib.f_symbol([2, 0, 0, 2, 2, 2]), None);
    assert_eq!(fib.r_symbol([1, 1, 2]), None);
    assert_eq!(fib.r_symbol([5, 1, 1]), None);
    // Elements of another field are refused by the constructors.
    let k16 = Cyclotomic::new(16).unwrap();
    let alien = k16.zeta(1).unwrap();
    assert!(matches!(
        FusionCategory::new(fib.field().clone(), fib.rules().clone(), |_| Ok(
            alien.clone()
        )),
        Err(Error::NotWellDefined(_))
    ));
}

/// The reduction and the embedding refuse elements of another field (of
/// another degree) instead of reading a prefix of their coefficients.
#[test]
fn elements_of_another_field() {
    let k5 = Cyclotomic::new(5).unwrap();
    let k16 = Cyclotomic::new(16).unwrap();
    let alien = k16.zeta(5).unwrap();
    let red = k5.reduction(PrimeField::new(11).unwrap(), 3).unwrap();
    assert!(matches!(red.apply(&alien), Err(Error::NotWellDefined(_))));
    assert!(matches!(
        k5.embed(&alien, &Cyclotomic::new(10).unwrap()),
        Err(Error::NotWellDefined(_))
    ));
}

/// The reduction refuses every number whose representation has `p` in the
/// denominator, also when the number lies in the local ring of the kernel
/// `𝔭 = (p, ζ − r)` and so has an image: in `Q(ζ_3)` with `p = 7`, `r = 2`,
/// `(ζ − 2) / 7 = 1 / (ζ² − 2)`, whose image would be `1 / 2 = 4`. The
/// refusal is an error, never a wrong value.
#[test]
fn the_reduction_refuses_conservatively() {
    let k = Cyclotomic::new(3).unwrap();
    let red = k.reduction(PrimeField::new(7).unwrap(), 2).unwrap();
    let x = k.from_powers(&[-2, 1], 7).unwrap();
    let y = k.from_powers(&[-2, 0, 1], 1).unwrap();
    assert!(k.is_one(&k.times(&x, &y).unwrap()));
    assert_eq!(red.apply(&y).unwrap(), 2);
    assert_eq!(red.apply(&x), Err(Error::NotInvertible));
    assert_eq!(k.invert(&y).unwrap(), x);
}

/// Near the largest order: `Q(ζ_4096)` (`Φ = x^2048 + 1`) and `Q(ζ_4095)`
/// (degree `φ(4095) = 1728`) are built and compute; `4097` is refused.
#[test]
fn the_largest_cyclotomic_orders() {
    let k = Cyclotomic::new(4096).unwrap();
    assert_eq!(k.degree(), 2048);
    let mut phi = vec![0i128; 2049];
    phi[0] = 1;
    phi[2048] = 1;
    assert_eq!(k.modulus(), &phi[..]);
    let z = k.zeta(1).unwrap();
    assert_eq!(k.power(&z, 2048).unwrap(), k.integer(-1));
    assert_eq!(k.as_root_of_unity(&k.zeta(-3).unwrap()), Some((4093, 4096)));
    let k = Cyclotomic::new(4095).unwrap();
    assert_eq!(k.degree(), 1728);
    // ζ has order exactly 4095 = 3² · 5 · 7 · 13, and ζ^2000 ζ^2095 = 1.
    for m in [1365, 819, 585, 315] {
        assert!(!k.is_one(&k.zeta(m).unwrap()), "ζ^{m}");
    }
    let product = k
        .times(&k.zeta(2000).unwrap(), &k.zeta(2095).unwrap())
        .unwrap();
    assert!(k.is_one(&product));
    assert!(matches!(
        Cyclotomic::new(caylex_cap::field::MAX_CYCLOTOMIC_ORDER + 1),
        Err(Error::OutOfRange { .. })
    ));
}

/// `Fib ⊠ Ising` over `Q(ζ_80)` (degree 32; not tried in round 4) stays
/// within `i128`: it is built, modular, with the central charge of the
/// factors added (`14/5 + 1/2 = 33/10`, the embeddings `ζ_5 ↦ ζ_80^16`,
/// `ζ_16 ↦ ζ_80^5` agreeing with `ζ_80 ↦ e^{2πi/80}`), and its relations
/// hold.
#[test]
fn fibonacci_times_ising_over_q_zeta_80() {
    let k = Cyclotomic::new(80).unwrap();
    let fib = examples::fibonacci().unwrap().embed(&k).unwrap();
    let ising = examples::ising().unwrap().embed(&k).unwrap();
    let c = fib.deligne_product(&ising).unwrap();
    assert!(c.is_modular().unwrap());
    assert_eq!(c.central_charge_mod_4().unwrap(), (33, 10));
    c.check_modular_relations().unwrap();
}

// ----- regressions of the fixes of this review -----

/// `is_spherical` and `is_modular` without a pivotal structure: the
/// documented [`Error::DoesNotExist`], not `Ok(false)` (before the fix,
/// every error of the computation, an overflow included, was read as "not
/// spherical").
#[test]
fn sphericality_without_a_pivotal_structure_is_an_error() {
    let fib = examples::fibonacci().unwrap().without_pivotal();
    assert_eq!(
        fib.is_spherical(),
        Err(Error::DoesNotExist("pivotal structure"))
    );
    assert_eq!(
        fib.is_modular(),
        Err(Error::DoesNotExist("pivotal structure"))
    );
}

/// An R-symbol or a pivotal coefficient that is not zero but whose inverse
/// overflows `i128` (`10^6 + ζ_16`: the product of its seven other Galois
/// conjugates has coefficients near `10^42`) is an [`Error::Overflow`]; the
/// first version reported "an R-symbol is zero" and "a pivotal coefficient
/// is zero", axioms failing for a reason that was false.
#[test]
fn an_overflow_is_not_a_zero_symbol() {
    let ising = examples::ising().unwrap();
    let k = ising.field().clone();
    let big = k.from_powers(&[1_000_000, 1], 1).unwrap();
    assert!(matches!(k.invert(&big), Err(Error::Overflow(_))));
    let braided = ising.without_braiding().with_braiding(|[a, b, c]| {
        if (a, b, c) == (1, 1, 0) {
            Ok(big.clone())
        } else {
            Ok(ising.r_symbol([a, b, c]).unwrap().clone())
        }
    });
    assert!(matches!(braided, Err(Error::Overflow(_))), "{braided:?}");
    let pivotal = ising
        .without_pivotal()
        .with_pivotal(vec![k.one(), big.clone(), k.one()]);
    assert!(matches!(pivotal, Err(Error::Overflow(_))), "{pivotal:?}");
}

/// The central charge is defined for modular categories: `Z_4^{(2)}` (not
/// modular, `p_+ p_- = 8 ≠ dim = 4`) has `p_+ / p_- = i`, which the first
/// version reported as `c ≡ 1`.
#[test]
fn central_charge_needs_a_modular_category() {
    let c = examples::cyclic_anyons(4, 2).unwrap();
    let k = c.field().clone();
    let (plus, minus) = c.gauss_sums().unwrap();
    assert_eq!(k.times(&plus, &minus).unwrap(), k.integer(8));
    assert_eq!(k.divide(&plus, &minus).unwrap(), k.zeta(2).unwrap());
    assert!(matches!(
        c.central_charge_mod_4(),
        Err(Error::NotWellDefined(_))
    ));
}
