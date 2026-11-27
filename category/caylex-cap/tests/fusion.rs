//! Fusion categories: the checked constructors (fusion rules, pentagon,
//! hexagons, rigidity, pivotal structures) accept the known examples and
//! reject perturbed data; the generic coherence checks of `check` agree on
//! simple and non-simple objects over cyclotomic fields; and over finite
//! fields, where every hom-set can be listed, the full axioms (category,
//! preadditive, monoidal, braided, rigid, pivotal, spherical, ribbon,
//! dagger) hold by definition on non-simple objects.
use caylex_cap::fusion::examples;
use caylex_cap::{
    Category, Cyclotomic, DaggerCategory, DenseMatrix, Error, Field, FusionCategory, FusionRules,
    MonoidalCategory, PrimeField, check, duality,
};

const LIMIT: usize = 1 << 16;

fn fib_rules() -> FusionRules {
    FusionRules::new(2, vec![vec![0], vec![1], vec![1], vec![0, 1]]).unwrap()
}

#[test]
fn fusion_rules_are_checked() {
    let fail = |r: usize, p: Vec<Vec<usize>>| FusionRules::new(r, p).unwrap_err();
    assert!(matches!(fail(0, vec![]), Error::NotWellDefined(_)));
    // Not unital.
    assert_eq!(
        fail(2, vec![vec![1], vec![1], vec![1], vec![0]]),
        Error::NotWellDefined("fusion rules (0 is not a unit)")
    );
    // `τ ⊗ τ = τ`: associative, but τ has no dual.
    assert_eq!(
        fail(2, vec![vec![0], vec![1], vec![1], vec![1]]),
        Error::NotWellDefined("fusion rules (a simple has no unique two-sided dual)")
    );
    // Multiplicities are not supported.
    assert!(matches!(
        fail(2, vec![vec![0], vec![1], vec![1], vec![0, 1, 1]]),
        Error::NotWellDefined(_)
    ));
    // `Z/3` with `1 ⊗ 1 = 1`: not associative.
    let bad = FusionRules::from_fn(3, |a, b| match (a, b) {
        (0, x) | (x, 0) => vec![x],
        (1, 1) => vec![1],
        (1, 2) | (2, 1) => vec![0],
        _ => vec![1],
    });
    assert!(matches!(bad, Err(Error::NotWellDefined(_))));
    let r = fib_rules();
    assert_eq!(r.dual(1), 1);
    assert_eq!(r.products(1, 1), &[0, 1]);
    let rr = r.deligne_product(&r).unwrap();
    assert_eq!(rr.rank(), 4);
    assert_eq!(rr.products(3, 3), &[0, 1, 2, 3]);
}

/// The F-matrix of Fibonacci in the gauge of `examples::fibonacci`.
fn fib_with(f01: i64) -> Result<FusionCategory<Cyclotomic>, Error> {
    let k = Cyclotomic::new(5).unwrap();
    let inv_phi = k.from_powers(&[0, 1, 0, 0, 1], 1).unwrap();
    let minus = k.negate(&inv_phi).unwrap();
    FusionCategory::new(k.clone(), fib_rules(), move |[a, b, c, d, e, f]| {
        Ok(match ([a, b, c, d], e, f) {
            ([1, 1, 1, 1], 0, 0) | ([1, 1, 1, 1], 1, 0) => inv_phi.clone(),
            ([1, 1, 1, 1], 0, 1) => k.integer(f01),
            ([1, 1, 1, 1], 1, 1) => minus.clone(),
            _ => k.one(),
        })
    })
}

#[test]
fn constructors_reject_wrong_data() {
    fib_with(1).unwrap();
    // A gauge cannot change `F_{01} F_{10}`, so `F_{01} = 2` breaks the pentagon.
    assert_eq!(
        fib_with(2).unwrap_err(),
        Error::AxiomFails("pentagon (on simple objects)")
    );
    assert_eq!(
        fib_with(0).unwrap_err(),
        Error::AxiomFails("pentagon (on simple objects)")
    );
    // Not normalized.
    let k = Cyclotomic::new(1).unwrap();
    let two = k.integer(2);
    let z2 = FusionRules::from_fn(2, |a, b| vec![a ^ b]).unwrap();
    assert!(matches!(
        FusionCategory::new(k.clone(), z2.clone(), |[a, ..]| Ok(if a == 0 {
            two.clone()
        } else {
            k.one()
        })),
        Err(Error::AxiomFails(_))
    ));
    // `F^{111}_0 = 0` is not invertible.
    assert_eq!(
        FusionCategory::new(k.clone(), z2.clone(), |[a, b, c, ..]| Ok(
            k.integer(i64::from(!(a == 1 && b == 1 && c == 1)))
        ))
        .unwrap_err(),
        Error::AxiomFails("an F-matrix is not invertible")
    );
    // Braidings: the Fibonacci R-symbols with `R^{ττ}_1` negated fail.
    let fib = examples::fibonacci().unwrap();
    let k = fib.field().clone();
    let bad = fib
        .without_braiding()
        .with_braiding(|[a, b, c]| match (a, b, c) {
            (1, 1, 0) => k.negate(&k.zeta(3)?),
            (1, 1, 1) => k.negate(&k.zeta(4)?),
            _ => Ok(k.one()),
        });
    assert!(matches!(bad, Err(Error::AxiomFails(_))));
    // `Z_3^{(1)}` (odd n, odd p) fails the pentagon.
    assert_eq!(
        examples::cyclic_anyons(3, 1).unwrap_err(),
        Error::AxiomFails("pentagon (on simple objects)")
    );
}

/// Only the exponents modulo the order of the roots of unity matter, also
/// for exponents whose products with the simples overflow `i64` (in debug
/// builds, `Z_3^{(p)}` with `p = i64::MAX − 5` panicked; in release builds,
/// the wrapped products were rejected by the hexagons).
#[test]
fn exponents_of_the_cyclic_examples() {
    // `i64::MAX − 5 = 2^63 − 6 ≡ 2 (mod 6)`.
    assert_eq!(
        examples::cyclic_anyons(3, i64::MAX - 5).unwrap(),
        examples::cyclic_anyons(3, 2).unwrap()
    );
    assert_eq!(
        examples::cyclic_anyons(2, -1).unwrap(),
        examples::cyclic_anyons(2, 3).unwrap()
    );
    // `i64::MAX − 1 ≡ 0 (mod 3)`.
    assert_eq!(
        examples::pointed(3, i64::MAX - 1).unwrap(),
        examples::pointed(3, 0).unwrap()
    );
}

/// The mirror braiding `σ⁻¹_{b,a}` has the R-symbols `(R^{ba}_c)⁻¹`: the
/// constructor accepts the inverses of Fibonacci's, and the central charge
/// changes sign, `−14/5 ≡ 6/5 (mod 4)`.
#[test]
fn mirror_braiding() {
    let fib = examples::fibonacci().unwrap();
    let k = fib.field().clone();
    let mirror = fib
        .without_braiding()
        .with_braiding(|[a, b, c]| k.invert(fib.r_symbol([b, a, c]).unwrap()))
        .unwrap();
    assert_eq!(mirror.central_charge_mod_4().unwrap(), (6, 5));
    mirror.check_modular_relations().unwrap();
    let twists = mirror.twists().unwrap();
    assert_eq!(twists[1], k.zeta(-2).unwrap());
}

/// The pivotal structures of a fusion category form a torsor under the
/// characters `χ` of its universal grading (`χ_c = χ_a χ_b` when `c ∈ a ⊗
/// b`). Ising grades by `Z/2` (`σ` odd), so `t = (1, −1, 1)` is a second
/// pivotal structure (spherical, `d_σ = −√2`), while `t = (1, 1, −1)` is not
/// monoidal; Fibonacci has trivial grading (`τ ∈ τ ⊗ τ`), so `t_τ = −1` is
/// rejected.
#[test]
fn pivotal_structures() {
    let ising = examples::ising().unwrap();
    let k = ising.field().clone();
    let (one, minus) = (k.one(), k.integer(-1));
    let other = ising
        .without_pivotal()
        .with_pivotal(vec![one.clone(), minus.clone(), one.clone()])
        .unwrap();
    assert!(other.is_spherical().unwrap());
    let d = other.dimensions().unwrap();
    assert_eq!(d[1], k.negate(&ising.dimensions().unwrap()[1]).unwrap());
    assert!(other.is_modular().unwrap());
    other.check_modular_relations().unwrap();
    assert_eq!(
        ising
            .without_pivotal()
            .with_pivotal(vec![one.clone(), one.clone(), minus.clone()])
            .unwrap_err(),
        Error::AxiomFails("the pivotal structure is not monoidal: φ^L_{a,b} ≠ φ^R_{a,b}")
    );
    let fib = examples::fibonacci().unwrap();
    assert!(
        fib.without_pivotal()
            .with_pivotal(vec![fib.field().one(), fib.field().integer(-1)])
            .is_err()
    );
    // The global dimension does not depend on the pivotal structure.
    assert_eq!(
        other.global_dimension().unwrap(),
        ising.global_dimension().unwrap()
    );
    // The semion's pivotal structure of dimension 1 has `t_s = −1`; `t_s =
    // 1` is also pivotal (`Z/2`-grading) and gives `d_s = −1`.
    let semion = examples::semion().unwrap();
    let ks = semion.field().clone();
    assert_eq!(semion.pivotal_coefficient(1), Some(&ks.integer(-1)));
    let other = semion
        .without_pivotal()
        .with_pivotal(vec![ks.one(), ks.one()])
        .unwrap();
    assert_eq!(other.dimensions().unwrap()[1], ks.integer(-1));
}

/// A character of order 3 of the grading of `Vec_{Z/3}` gives a pivotal
/// structure that is not spherical: `t = (1, ζ, ζ²)` has `d^L_1 = ζ` and
/// `d^R_1 = ζ⁻¹`. Without a pivotal structure, the predicates are errors,
/// not `false`.
#[test]
fn spherical_or_not() {
    let pointed = examples::pointed(3, 0).unwrap();
    let k = pointed.field().clone();
    let t = (0..3).map(|a| k.zeta(a).unwrap()).collect();
    let twisted = pointed.without_pivotal().with_pivotal(t).unwrap();
    assert!(!twisted.is_spherical().unwrap());
    // Not spherical, so not modular, before the missing braiding matters.
    assert!(!twisted.is_modular().unwrap());
    assert_eq!(
        twisted.dimensions().unwrap()[1],
        k.invert(&twisted.right_dimensions().unwrap()[1]).unwrap()
    );
    let simples = twisted.simples();
    let failure = Err(Error::AxiomFails("the left and right dimensions differ"));
    assert_eq!(check::spherical_coherence(&twisted, &simples), failure);
    check::pivotal_coherence(&twisted, &simples).unwrap();
    // Over `F_7` (`ζ_3 ↦ 2`), by listing: pivotal, not spherical.
    let reduced = twisted.reduce(7, 2).unwrap();
    let simples = reduced.simples();
    check::pivotal_axioms(&reduced, &simples, LIMIT).unwrap();
    assert_eq!(
        check::spherical_axioms(&reduced, &simples, LIMIT),
        Err(Error::AxiomFails("the left and right dimensions differ"))
    );
    // No pivotal structure.
    let bare = examples::fibonacci().unwrap().without_pivotal();
    let missing = Error::DoesNotExist("pivotal structure");
    assert_eq!(bare.is_spherical(), Err(missing.clone()));
    assert_eq!(bare.is_modular(), Err(missing.clone()));
    assert_eq!(bare.dimensions(), Err(missing));
}

#[test]
fn coherence_over_cyclotomic_fields() {
    for c in [
        examples::fibonacci().unwrap(),
        examples::ising().unwrap(),
        examples::semion().unwrap(),
        examples::toric_code().unwrap(),
        examples::cyclic_anyons(3, 2).unwrap(),
    ] {
        let simples = c.simples();
        check::monoidal_coherence(&c, &simples).unwrap();
        check::braided_coherence(&c, &simples, false).unwrap();
        check::rigid_coherence(&c, &simples).unwrap();
        check::pivotal_coherence(&c, &simples).unwrap();
        check::spherical_coherence(&c, &simples).unwrap();
        check::ribbon_coherence(&c, &simples).unwrap();
        check::dagger_braided_coherence(&c, &simples).unwrap();
    }
    // Non-simple objects: `1 + τ` and `τ` in Fibonacci, `1 + σ + ψ` in
    // Ising.
    let fib = examples::fibonacci().unwrap();
    let objects = [vec![1, 1], vec![0, 1]];
    check::monoidal_coherence(&fib, &objects).unwrap();
    check::braided_coherence(&fib, &objects, false).unwrap();
    check::pivotal_coherence(&fib, &objects).unwrap();
    check::ribbon_coherence(&fib, &objects).unwrap();
    let ising = examples::ising().unwrap();
    let objects = [vec![1, 1, 1], vec![0, 1, 0]];
    check::monoidal_coherence(&ising, &objects).unwrap();
    check::braided_coherence(&ising, &objects, false).unwrap();
    check::rigid_coherence(&ising, &objects).unwrap();
    // A braided category that is not symmetric.
    assert_eq!(
        check::braided_coherence(&fib, &fib.simples(), true),
        Err(Error::AxiomFails("symmetry: σ_{a,b} ; σ_{b,a} ≠ id"))
    );
    // Ising's F-matrices are unitary; this gauge of Fibonacci's is not.
    check::dagger_monoidal_coherence(&ising, &ising.simples()).unwrap();
    assert_eq!(
        check::dagger_monoidal_coherence(&fib, &fib.simples()),
        Err(Error::AxiomFails("the associator is not unitary: α† ≠ α⁻¹"))
    );
}

#[test]
fn modular_data_of_the_examples() {
    let fib = examples::fibonacci().unwrap();
    let k = fib.field().clone();
    let phi = k
        .plus(&k.one(), &k.from_powers(&[0, 1, 0, 0, 1], 1).unwrap())
        .unwrap();
    assert_eq!(fib.dimensions().unwrap(), vec![k.one(), phi.clone()]);
    assert_eq!(fib.twists().unwrap()[1], k.zeta(2).unwrap());
    // `dim = 1 + φ² = 2 + φ`.
    assert_eq!(
        fib.global_dimension().unwrap(),
        k.plus(&k.integer(2), &phi).unwrap()
    );
    assert_eq!(fib.central_charge_mod_4().unwrap(), (14, 5));
    // `S = [[1, φ], [φ, −1]]`.
    let s = fib.s_matrix().unwrap();
    assert_eq!(s.entries(), &[k.one(), phi.clone(), phi, k.integer(-1)]);

    let ising = examples::ising().unwrap();
    let k = ising.field().clone();
    let sqrt2 = k
        .from_powers(&[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1)
        .unwrap();
    assert_eq!(
        ising.dimensions().unwrap(),
        vec![k.one(), sqrt2.clone(), k.one()]
    );
    assert_eq!(
        ising.twists().unwrap(),
        vec![k.one(), k.zeta(1).unwrap(), k.integer(-1)]
    );
    assert_eq!(ising.central_charge_mod_4().unwrap(), (1, 2));
    // `S = [[1, √2, 1], [√2, 0, −√2], [1, −√2, 1]]`.
    let minus_sqrt2 = k.negate(&sqrt2).unwrap();
    let (one, zero) = (k.one(), k.zero());
    let expected = vec![
        one.clone(),
        sqrt2.clone(),
        one.clone(),
        sqrt2,
        zero,
        minus_sqrt2.clone(),
        one.clone(),
        minus_sqrt2,
        one,
    ];
    assert_eq!(ising.s_matrix().unwrap().entries(), &expected[..]);
    assert_eq!(
        ising.frobenius_schur_indicators().unwrap(),
        vec![k.one(); 3]
    );

    let semion = examples::semion().unwrap();
    let k = semion.field().clone();
    assert_eq!(semion.twists().unwrap(), vec![k.one(), k.zeta(1).unwrap()]);
    assert_eq!(
        semion.frobenius_schur_indicators().unwrap()[1],
        k.integer(-1)
    );
    assert_eq!(semion.central_charge_mod_4().unwrap(), (1, 1));

    let toric = examples::toric_code().unwrap();
    assert_eq!(toric.central_charge_mod_4().unwrap(), (0, 1));
    let k = toric.field().clone();
    assert_eq!(
        toric.twists().unwrap(),
        vec![k.one(), k.one(), k.one(), k.integer(-1)]
    );

    for c in [
        fib,
        ising,
        semion,
        toric,
        examples::cyclic_anyons(4, 1).unwrap(),
    ] {
        assert!(c.is_modular().unwrap());
        c.check_modular_relations().unwrap();
    }
    // `Z_4^{(2)}`: θ = (1, i, 1, i); the object 2 is transparent.
    let degenerate = examples::cyclic_anyons(4, 2).unwrap();
    assert!(!degenerate.is_modular().unwrap());
    // A pointed category without braiding has no S-matrix.
    let pointed = examples::pointed(3, 1).unwrap();
    assert_eq!(
        pointed.s_matrix().unwrap_err(),
        Error::DoesNotExist("braiding")
    );
    assert!(pointed.is_spherical().unwrap());
}

#[test]
fn deligne_products() {
    let fib = examples::fibonacci().unwrap();
    let ff = fib.deligne_product(&fib).unwrap();
    assert_eq!(ff.rank(), 4);
    assert!(ff.is_modular().unwrap());
    ff.check_modular_relations().unwrap();
    // `14/5 + 14/5 = 28/5 ≡ 8/5`.
    assert_eq!(ff.central_charge_mod_4().unwrap(), (8, 5));
    // The double semion `Sem ⊠ \overline{Sem}` has central charge 0.
    let ds = examples::semion()
        .unwrap()
        .deligne_product(&examples::cyclic_anyons(2, 3).unwrap())
        .unwrap();
    ds.check_modular_relations().unwrap();
    assert_eq!(ds.central_charge_mod_4().unwrap(), (0, 1));
    // Over different fields: embed the toric code (over Q) into Q(ζ_4).
    let toric = examples::toric_code().unwrap();
    assert_eq!(
        toric
            .deligne_product(&examples::semion().unwrap())
            .unwrap_err(),
        Error::CategoryMismatch
    );
    let k4 = Cyclotomic::new(4).unwrap();
    let product = toric
        .embed(&k4)
        .unwrap()
        .deligne_product(&examples::semion().unwrap())
        .unwrap();
    assert_eq!(product.rank(), 8);
    assert_eq!(product.central_charge_mod_4().unwrap(), (1, 1));
}

/// The reductions: Fibonacci over `F_11` (`ζ_5 ↦ 3`), Ising over `F_17`
/// (`ζ_16 ↦ 3`), the semion over `F_5` (`ζ_4 ↦ 2`), the toric code over
/// `F_3`. Modular data reduce with the category.
#[test]
fn reductions_mod_p() {
    let fib = examples::fibonacci().unwrap();
    let fib11 = fib.reduce(11, 3).unwrap();
    let red = fib
        .field()
        .reduction(PrimeField::new(11).unwrap(), 3)
        .unwrap();
    let s = fib.s_matrix().unwrap().map(|x| red.apply(x)).unwrap();
    assert_eq!(fib11.s_matrix().unwrap(), s);
    assert!(fib11.is_modular().unwrap());
    fib11.check_modular_relations().unwrap();
    // `ζ_5 ↦ 1` is not primitive.
    assert!(matches!(fib.reduce(11, 1), Err(Error::NotWellDefined(_))));
    let ising17 = examples::ising().unwrap().reduce(17, 3).unwrap();
    ising17.check_modular_relations().unwrap();
    examples::semion()
        .unwrap()
        .reduce(5, 2)
        .unwrap()
        .check_modular_relations()
        .unwrap();
    examples::toric_code()
        .unwrap()
        .reduce(3, 1)
        .unwrap()
        .check_modular_relations()
        .unwrap();
}

/// Over finite fields every hom-set is listed, and the generic checks
/// verify the definitions on non-simple objects, independently of the
/// constructors' formulas.
#[test]
fn full_axioms_over_finite_fields() {
    let toric = examples::toric_code().unwrap().reduce(3, 1).unwrap();
    let objects = [vec![1, 0, 0, 0], vec![0, 1, 0, 0], vec![1, 1, 0, 0]];
    check::category_axioms(&toric, &objects, LIMIT).unwrap();
    check::preadditive_axioms(&toric, &objects, LIMIT).unwrap();
    check::monoidal_axioms(&toric, &objects, LIMIT).unwrap();
    check::braided_axioms(&toric, &objects, false, LIMIT).unwrap();
    check::rigid_axioms(&toric, &objects, LIMIT).unwrap();
    check::pivotal_axioms(&toric, &objects, LIMIT).unwrap();
    check::spherical_axioms(&toric, &objects, LIMIT).unwrap();
    check::ribbon_axioms(&toric, &objects, LIMIT).unwrap();
    check::dagger_axioms(&toric, &objects, LIMIT).unwrap();
    check::dagger_monoidal_axioms(&toric, &objects[..2], LIMIT).unwrap();

    let fib = examples::fibonacci().unwrap().reduce(11, 3).unwrap();
    let simples = fib.simples();
    check::monoidal_axioms(&fib, &simples, LIMIT).unwrap();
    check::braided_axioms(&fib, &simples, false, LIMIT).unwrap();
    let objects = [vec![1, 0], vec![0, 1], vec![1, 1]];
    check::category_axioms(&fib, &objects, LIMIT).unwrap();
    check::rigid_axioms(&fib, &objects, LIMIT).unwrap();
    check::pivotal_axioms(&fib, &objects, LIMIT).unwrap();
    check::spherical_axioms(&fib, &objects, LIMIT).unwrap();
    check::ribbon_axioms(&fib, &objects, LIMIT).unwrap();
    check::dagger_axioms(&fib, &objects, LIMIT).unwrap();

    let semion = examples::semion().unwrap().reduce(5, 2).unwrap();
    let objects = [vec![1, 0], vec![0, 1], vec![1, 1]];
    check::pivotal_axioms(&semion, &objects, LIMIT).unwrap();
    check::ribbon_axioms(&semion, &objects, LIMIT).unwrap();
    if !cfg!(debug_assertions) {
        // About two million composites.
        check::monoidal_axioms(&semion, &objects, LIMIT).unwrap();
        let ising = examples::ising().unwrap().reduce(17, 3).unwrap();
        check::monoidal_axioms(&ising, &ising.simples(), LIMIT).unwrap();
        check::braided_axioms(&ising, &ising.simples(), false, LIMIT).unwrap();
    }
}

/// Tensor products and duals of non-simple morphisms, read off by hand.
#[test]
fn morphisms_of_fusion_categories() {
    let fib = examples::fibonacci().unwrap();
    let k = fib.field().clone();
    let x = vec![1, 1];
    // `(1 + τ) ⊗ (1 + τ) = 2·1 + 3τ`.
    assert_eq!(fib.tensor_product_on_objects(&x, &x).unwrap(), vec![2, 3]);
    let id = fib.identity_morphism(&x);
    let t = fib.tensor_product_on_morphisms(&id, &id).unwrap();
    assert_eq!(t, fib.identity_morphism(&vec![2, 3]));
    // The scalar `2` on `1` and on τ, tensored: `4` on every component.
    let two = k.integer(2);
    let f = fib
        .morphism(
            &x,
            &x,
            vec![
                DenseMatrix::new(1, 1, vec![two.clone()]).unwrap(),
                DenseMatrix::new(1, 1, vec![two.clone()]).unwrap(),
            ],
        )
        .unwrap();
    let ff = fib.tensor_product_on_morphisms(&f, &f).unwrap();
    for b in ff.blocks() {
        for i in 0..b.rows() {
            assert_eq!(b.entry(i, i), &k.integer(4));
        }
    }
    // Traces are additive: `tr(f) = 2 d_1 + 2 d_τ = 2 (1 + φ)`.
    let tr = fib.scalar(&duality::left_trace(&fib, &f).unwrap()).unwrap();
    let d = fib.dimensions().unwrap();
    assert_eq!(tr, k.times(&two, &k.plus(&d[0], &d[1]).unwrap()).unwrap());
    // The dagger is the conjugate transpose.
    let z = fib
        .morphism(
            &[0, 2],
            &[0, 1],
            vec![
                DenseMatrix::new(0, 0, vec![]).unwrap(),
                DenseMatrix::new(2, 1, vec![k.zeta(1).unwrap(), k.one()]).unwrap(),
            ],
        )
        .unwrap();
    let zd = fib.dagger(&z).unwrap();
    assert_eq!(zd.block(1).entries(), &[k.zeta(4).unwrap(), k.one()]);
    // Wrong shapes are refused.
    assert!(fib.morphism(&x, &x, vec![]).is_err());
}
