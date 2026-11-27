//! Exact scalar fields: the cyclotomic fields `Q(ζ_n)` agree with complex
//! arithmetic at `ζ = e^{2πi/n}` (the representation is exact; the
//! floating-point values only witness it), inverses multiply to 1, the
//! Galois action and conjugation are field automorphisms, roots of unity
//! are recognized, embeddings and reductions modulo primes are ring
//! homomorphisms, and dense matrices over a field invert.
use caylex_cap::{
    Cyclotomic, CyclotomicNumber, DenseMatrix, Error, Field, FiniteField, PrimeField,
};

/// A deterministic sequence of small integers.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self, m: i64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % (2 * m as u64 + 1)) as i64 - m
    }
}

fn random(k: &Cyclotomic, rng: &mut Lcg) -> CyclotomicNumber {
    let coefficients: Vec<i64> = (0..k.order()).map(|_| rng.next(3)).collect();
    let den = rng.next(4).unsigned_abs() as i64 + 1;
    k.from_powers(&coefficients, den).unwrap()
}

fn close(a: (f64, f64), b: (f64, f64)) -> bool {
    (a.0 - b.0).abs() < 1e-7 * (1.0 + b.0.abs()) && (a.1 - b.1).abs() < 1e-7 * (1.0 + b.1.abs())
}

#[test]
fn cyclotomic_polynomials() {
    // `deg Φ_n = φ(n)`, and known polynomials.
    for (n, phi) in [
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 2),
        (5, 4),
        (6, 2),
        (8, 4),
        (12, 4),
        (16, 8),
        (105, 48),
    ] {
        assert_eq!(Cyclotomic::new(n).unwrap().degree(), phi, "n = {n}");
    }
    assert_eq!(Cyclotomic::new(6).unwrap().modulus(), &[1, -1, 1]);
    assert_eq!(Cyclotomic::new(12).unwrap().modulus(), &[1, 0, -1, 0, 1]);
    // `Φ_105` is the first with a coefficient −2.
    assert!(Cyclotomic::new(105).unwrap().modulus().contains(&-2));
    assert!(matches!(Cyclotomic::new(0), Err(Error::OutOfRange { .. })));
}

#[test]
fn arithmetic_agrees_with_complex_numbers() {
    let mut rng = Lcg(7);
    for n in [3, 4, 5, 7, 8, 9, 12, 15, 16, 20] {
        let k = Cyclotomic::new(n).unwrap();
        // `ζ^n = 1` and `Σ_{j<n} ζ^j = 0` for `n > 1`.
        assert!(k.is_one(&k.power(&k.zeta(1).unwrap(), n.into()).unwrap()));
        let all: Vec<_> = (0..n).map(|j| k.zeta(j.into()).unwrap()).collect();
        assert!(k.is_zero(&k.sum(&all).unwrap()));
        for _ in 0..20 {
            let (a, b) = (random(&k, &mut rng), random(&k, &mut rng));
            assert!(k.is_well_defined_element(&a));
            let (za, zb) = (k.to_complex(&a), k.to_complex(&b));
            let sum = k.to_complex(&k.plus(&a, &b).unwrap());
            assert!(close(sum, (za.0 + zb.0, za.1 + zb.1)));
            let product = k.to_complex(&k.times(&a, &b).unwrap());
            assert!(close(
                product,
                (za.0 * zb.0 - za.1 * zb.1, za.0 * zb.1 + za.1 * zb.0)
            ));
            if !k.is_zero(&a) {
                let inv = k.invert(&a).unwrap();
                assert!(k.is_one(&k.times(&a, &inv).unwrap()));
            }
            let conj = k.to_complex(&k.conjugate(&a).unwrap());
            assert!(close(conj, (za.0, -za.1)));
            // `σ_k` is multiplicative.
            let s = k
                .galois(&k.times(&a, &b).unwrap(), 2 * i64::from(n) - 1)
                .unwrap();
            let t = k
                .times(&k.galois(&a, -1).unwrap(), &k.galois(&b, -1).unwrap())
                .unwrap();
            assert_eq!(s, t);
        }
    }
    let k = Cyclotomic::new(6).unwrap();
    assert_eq!(k.invert(&k.zero()), Err(Error::NotInvertible));
    assert_eq!(k.galois(&k.one(), 2), Err(Error::NotInvertible));
}

#[test]
fn roots_of_unity_and_embeddings() {
    let k = Cyclotomic::new(16).unwrap();
    assert_eq!(k.as_root_of_unity(&k.zeta(3).unwrap()), Some((3, 16)));
    assert_eq!(k.as_root_of_unity(&k.zeta(4).unwrap()), Some((1, 4)));
    assert_eq!(k.as_root_of_unity(&k.integer(-1)), Some((1, 2)));
    assert_eq!(k.as_root_of_unity(&k.integer(2)), None);
    // In Q(ζ_5), −ζ is a primitive 10th root.
    let k5 = Cyclotomic::new(5).unwrap();
    let minus = k5.negate(&k5.zeta(1).unwrap()).unwrap();
    assert_eq!(k5.as_root_of_unity(&minus), Some((7, 10)));
    // `√2 = ζ_8 + ζ_8⁻¹` squares to 2, in Q(ζ_8) and after embedding into
    // Q(ζ_16).
    let k8 = Cyclotomic::new(8).unwrap();
    let sqrt2 = k8
        .plus(&k8.zeta(1).unwrap(), &k8.zeta(-1).unwrap())
        .unwrap();
    assert_eq!(k8.times(&sqrt2, &sqrt2).unwrap(), k8.integer(2));
    let up = k8.embed(&sqrt2, &k).unwrap();
    assert_eq!(k.times(&up, &up).unwrap(), k.integer(2));
    assert!(k.is_real(&up).unwrap());
    assert!(matches!(
        k8.embed(&sqrt2, &Cyclotomic::new(12).unwrap()),
        Err(Error::NotWellDefined(_))
    ));
}

/// `ζ_16 ↦ 3` over `F_17` (3 has order 16) is a ring homomorphism.
#[test]
fn reductions_are_homomorphisms() {
    let k = Cyclotomic::new(16).unwrap();
    let f = PrimeField::new(17).unwrap();
    let red = k.reduction(f, 3).unwrap();
    assert_eq!(red.apply(&k.zeta(1).unwrap()).unwrap(), 3);
    let mut rng = Lcg(11);
    for _ in 0..50 {
        let (a, b) = (random(&k, &mut rng), random(&k, &mut rng));
        let (ra, rb) = (red.apply(&a).unwrap(), red.apply(&b).unwrap());
        assert_eq!(
            red.apply(&k.plus(&a, &b).unwrap()).unwrap(),
            f.plus(&ra, &rb).unwrap()
        );
        assert_eq!(
            red.apply(&k.times(&a, &b).unwrap()).unwrap(),
            f.times(&ra, &rb).unwrap()
        );
    }
    // 9 = 3² has order 8, not 16; 5 has order 16; and `F_13` has no 16th
    // root of unity (16 does not divide 12).
    assert!(matches!(k.reduction(f, 9), Err(Error::NotWellDefined(_))));
    assert!(k.reduction(f, 5).is_ok());
    assert!(matches!(
        k.reduction(PrimeField::new(13).unwrap(), 2),
        Err(Error::NotWellDefined(_))
    ));
    // `1/17` has no image mod 17.
    assert_eq!(
        red.apply(&k.rational(1, 17).unwrap()),
        Err(Error::NotInvertible)
    );
}

#[test]
fn prime_fields_and_dense_matrices() {
    let f = PrimeField::new(7).unwrap();
    assert_eq!(f.elements(), (0..7).collect::<Vec<u32>>());
    assert_eq!(f.power(&3, -1).unwrap(), 5);
    assert_eq!(f.invert(&0), Err(Error::NotInvertible));
    let a = DenseMatrix::new(3, 3, vec![2, 1, 0, 0, 3, 1, 1, 0, 4]).unwrap();
    let inv = a.inverse(&f).unwrap();
    assert_eq!(
        a.product(&f, &inv).unwrap(),
        DenseMatrix::identity(&f, 3).unwrap()
    );
    let singular = DenseMatrix::new(2, 2, vec![1, 2, 2, 4]).unwrap();
    assert_eq!(singular.inverse(&f), Err(Error::NotInvertible));
    assert_eq!(singular.rank(&f).unwrap(), 1);
    // Over Q(ζ_3): the matrix of the Fourier transform of Z/3 is invertible.
    let k = Cyclotomic::new(3).unwrap();
    let z = |j| k.zeta(j).unwrap();
    let fourier = DenseMatrix::new(3, 3, (0..9).map(|t| z((t / 3) * (t % 3))).collect()).unwrap();
    let inv = fourier.inverse(&k).unwrap();
    assert_eq!(
        fourier.product(&k, &inv).unwrap(),
        DenseMatrix::identity(&k, 3).unwrap()
    );
    // Its inverse is a third of its adjoint.
    assert_eq!(
        inv,
        fourier
            .adjoint(&k)
            .unwrap()
            .scale(&k, &k.rational(1, 3).unwrap())
            .unwrap()
    );
}

#[test]
fn overflow_is_an_error() {
    let k = Cyclotomic::new(1).unwrap();
    let big = k.integer(i64::MAX);
    let mut x = big.clone();
    let mut overflowed = false;
    for _ in 0..4 {
        match k.times(&x, &big) {
            Ok(y) => x = y,
            Err(e) => {
                assert!(matches!(e, Error::Overflow(_)));
                overflowed = true;
                break;
            }
        }
    }
    assert!(overflowed);
}
