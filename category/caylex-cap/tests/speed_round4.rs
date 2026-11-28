//! The speed changes of the round-4 review, checked against the algorithms
//! of ea5adb1 written here on the public API, on many inputs, element by
//! element and error by error:
//!
//! - the cyclotomic arithmetic (the first version's numerator vector and
//!   denominator, its normalization, reduction, product, sum, negation,
//!   Galois action, embedding, and inverse by the norm);
//! - dense matrices (product, Kronecker product, rank, inverse);
//! - the structure morphisms of fusion categories (tensor products of
//!   objects and morphisms, associators, braidings, evaluations and
//!   coevaluations, composition);
//! - the constructors' pentagon and hexagons on perturbed symbols (the
//!   accepted symbols and the errors must not change; a proposal to skip
//!   the equations with a unit index in release builds was not taken,
//!   see the record §11);
//! - the Deligne product (release builds assemble it from the factors);
//! - the modular data and relations;
//! - `FinRel` (composition, tensor product, converse, listing).
//!
//! The one allowed difference: an inverse that the first version could not
//! compute (its products of conjugates overflowed) may now be computed; it
//! is then checked to be the inverse with the first version's product.
use caylex_cap::duality;
use caylex_cap::fusion::examples;
use caylex_cap::{
    BraidedMonoidalCategory, Category, Cyclotomic, CyclotomicNumber, DaggerCategory, DenseMatrix,
    Error, Field, FinRel, FiniteHomSets, FusionCategory, FusionMorphism, FusionRules,
    MonoidalCategory, PivotalCategory, PreAdditive, PrimeField, Relation, RigidMonoidalCategory,
};

type Result<T> = std::result::Result<T, Error>;

/// A deterministic sequence of integers.
struct Lcg(u64);
impl Lcg {
    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    /// Uniform in `−m..=m`.
    fn int(&mut self, m: i64) -> i64 {
        (self.next_u64() % (2 * m as u64 + 1)) as i64 - m
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }
}

// ----- the first version's cyclotomic arithmetic -----

/// An element as the first version stored it: the numerator in the power
/// basis (length `φ(n)`) and the denominator.
type Num = (Vec<i128>, i128);

fn parts(x: &CyclotomicNumber) -> Num {
    (x.numerator().to_vec(), x.denominator())
}

fn ov() -> Error {
    Error::Overflow("cyclotomic number")
}
fn add_i(a: i128, b: i128) -> Result<i128> {
    a.checked_add(b).ok_or_else(ov)
}
fn sub_i(a: i128, b: i128) -> Result<i128> {
    a.checked_sub(b).ok_or_else(ov)
}
fn mul_i(a: i128, b: i128) -> Result<i128> {
    a.checked_mul(b).ok_or_else(ov)
}
fn gcd_u(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn content(values: &[i128]) -> u128 {
    values.iter().fold(0u128, |g, &x| {
        if g == 1 {
            1
        } else {
            gcd_u(g, x.unsigned_abs())
        }
    })
}
fn div_exact(x: i128, g: u128) -> Result<i128> {
    if g == 1 {
        return Ok(x);
    }
    let g = i128::try_from(g).map_err(|_| ov())?;
    Ok(x / g)
}

/// The cyclotomic field of ea5adb1 (`field.rs`), on pairs [`Num`].
struct OldField {
    n: u32,
    phi: Vec<i128>,
    units: Vec<u32>,
}

impl OldField {
    fn new(k: &Cyclotomic) -> Self {
        let n = k.order();
        Self {
            n,
            phi: k.modulus().to_vec(),
            units: (2..n).filter(|&j| gcd_u(j.into(), n.into()) == 1).collect(),
        }
    }
    fn d(&self) -> usize {
        self.phi.len() - 1
    }
    fn normalize(&self, mut num: Vec<i128>, mut den: i128) -> Result<Num> {
        if den == 0 {
            return Err(Error::NotInvertible);
        }
        num.resize(self.d(), 0);
        if num.iter().all(|&x| x == 0) {
            return Ok((num, 1));
        }
        if den < 0 {
            den = den.checked_neg().ok_or_else(ov)?;
            for x in &mut num {
                *x = x.checked_neg().ok_or_else(ov)?;
            }
        }
        let g = gcd_u(content(&num), den.unsigned_abs());
        for x in &mut num {
            *x = div_exact(*x, g)?;
        }
        Ok((num, div_exact(den, g)?))
    }
    fn reduce(&self, mut c: Vec<i128>) -> Result<Vec<i128>> {
        let d = self.d();
        for i in (d..c.len()).rev() {
            let q = c[i];
            if q != 0 {
                for j in 0..d {
                    c[i - d + j] = sub_i(c[i - d + j], mul_i(q, self.phi[j])?)?;
                }
                c[i] = 0;
            }
        }
        c.truncate(d);
        Ok(c)
    }
    fn zero(&self) -> Num {
        (vec![0; self.d()], 1)
    }
    fn integer(&self, n: i64) -> Num {
        let mut c = vec![0; self.d()];
        c[0] = n.into();
        (c, 1)
    }
    fn is_zero(&self, a: &Num) -> bool {
        a.0.iter().all(|&x| x == 0)
    }
    fn zeta(&self, k: i64) -> Result<Num> {
        let k = k.rem_euclid(self.n.into()) as usize;
        let mut c = vec![0i128; (k + 1).max(self.d())];
        c[k] = 1;
        Ok((self.reduce(c)?, 1))
    }
    fn powers(&self, coefficients: &[i64], den: i64) -> Result<Num> {
        let n = self.n as usize;
        let mut c = vec![0i128; n.max(self.d())];
        for (i, &x) in coefficients.iter().enumerate() {
            c[i % n] = add_i(c[i % n], x.into())?;
        }
        let c = self.reduce(c)?;
        self.normalize(c, den.into())
    }
    fn plus(&self, a: &Num, b: &Num) -> Result<Num> {
        if a.1 == b.1 {
            let num =
                a.0.iter()
                    .zip(&b.0)
                    .map(|(&x, &y)| add_i(x, y))
                    .collect::<Result<_>>()?;
            return self.normalize(num, a.1);
        }
        let g = gcd_u(a.1.unsigned_abs(), b.1.unsigned_abs());
        let (fa, fb) = (div_exact(b.1, g)?, div_exact(a.1, g)?);
        let den = mul_i(a.1, fa)?;
        let num =
            a.0.iter()
                .zip(&b.0)
                .map(|(&x, &y)| add_i(mul_i(x, fa)?, mul_i(y, fb)?))
                .collect::<Result<_>>()?;
        self.normalize(num, den)
    }
    fn negate(&self, a: &Num) -> Result<Num> {
        let num =
            a.0.iter()
                .map(|x| x.checked_neg().ok_or_else(ov))
                .collect::<Result<_>>()?;
        Ok((num, a.1))
    }
    fn times(&self, a: &Num, b: &Num) -> Result<Num> {
        if self.is_zero(a) || self.is_zero(b) {
            return Ok(self.zero());
        }
        let ga = gcd_u(content(&a.0), b.1.unsigned_abs());
        let gb = gcd_u(content(&b.0), a.1.unsigned_abs());
        let d = self.d();
        let mut c = vec![0i128; 2 * d - 1];
        for (i, &x) in a.0.iter().enumerate() {
            if x == 0 {
                continue;
            }
            let x = div_exact(x, ga)?;
            for (j, &y) in b.0.iter().enumerate() {
                if y != 0 {
                    c[i + j] = add_i(c[i + j], mul_i(x, div_exact(y, gb)?)?)?;
                }
            }
        }
        let den = mul_i(div_exact(a.1, gb)?, div_exact(b.1, ga)?)?;
        let c = self.reduce(c)?;
        self.normalize(c, den)
    }
    fn galois(&self, a: &Num, k: i64) -> Result<Num> {
        let n = u64::from(self.n);
        let k = k.rem_euclid(n as i64) as u64;
        if gcd_u(k.into(), n.into()) != 1 && n > 1 {
            return Err(Error::NotInvertible);
        }
        let mut c = vec![0i128; (n as usize).max(self.d())];
        for (i, &x) in a.0.iter().enumerate() {
            let at = ((i as u64 * k) % n) as usize;
            c[at] = add_i(c[at], x)?;
        }
        let c = self.reduce(c)?;
        self.normalize(c, a.1)
    }
    fn as_rational(&self, a: &Num) -> Option<(i128, i128)> {
        match a.0.split_first() {
            Some((&c, rest)) if rest.iter().all(|&x| x == 0) => Some((c, a.1)),
            None => Some((0, 1)),
            _ => None,
        }
    }
    fn invert(&self, a: &Num) -> Result<Num> {
        if self.is_zero(a) {
            return Err(Error::NotInvertible);
        }
        if let Some((num, den)) = self.as_rational(a) {
            let mut c = vec![0i128; self.d()];
            c[0] = den;
            return self.normalize(c, num);
        }
        let mut beta = self.integer(1);
        for &k in &self.units {
            beta = self.times(&beta, &self.galois(a, k.into())?)?;
        }
        let norm = self.times(a, &beta)?;
        let (num, den) = self
            .as_rational(&norm)
            .ok_or(Error::UniversalPropertyFails(
                "the norm of a cyclotomic number is not rational",
            ))?;
        let mut scale = vec![0i128; self.d()];
        scale[0] = den;
        let inverse = self.times(&beta, &self.normalize(scale, num)?)?;
        if self.times(a, &inverse)? != self.integer(1) {
            return Err(Error::UniversalPropertyFails(
                "a cyclotomic inverse does not multiply to 1",
            ));
        }
        Ok(inverse)
    }
    fn embed(&self, a: &Num, target: &OldField) -> Result<Num> {
        let step = (target.n / self.n) as usize;
        let mut c = vec![0i128; (target.n as usize).max(target.d())];
        for (i, &x) in a.0.iter().enumerate() {
            c[i * step] = x;
        }
        let c = target.reduce(c)?;
        target.normalize(c, a.1)
    }
    fn as_root_of_unity(&self, a: &Num) -> Option<(u64, u64)> {
        let n = u64::from(self.n);
        let reduced = |k: u64, m: u64| {
            let g = gcd_u(k.into(), m.into()) as u64;
            (k / g, m / g)
        };
        for j in 0..n {
            let z = self.zeta(j as i64).ok()?;
            if *a == z {
                return Some(reduced(j, n));
            }
            if self.negate(&z).is_ok_and(|minus| *a == minus) {
                return Some(reduced((2 * j + n) % (2 * n), 2 * n));
            }
        }
        None
    }
}

/// The new result equals the old one, values and errors alike.
fn agree(new: Result<CyclotomicNumber>, old: Result<Num>) -> bool {
    match (new, old) {
        (Ok(x), Ok(y)) => parts(&x) == y,
        (Err(e), Err(f)) => e == f,
        _ => false,
    }
}

const ORDERS: [u32; 16] = [1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 20, 24, 30, 80, 105];

/// A random element whose coefficients have up to `bits` bits, a fifth of
/// them zero, over a random denominator.
fn random_element(k: &Cyclotomic, rng: &mut Lcg, bits: u32) -> CyclotomicNumber {
    let m = if bits >= 63 {
        i64::MAX
    } else {
        (1i64 << bits) - 1
    };
    let coefficients: Vec<i64> = (0..k.order())
        .map(|_| if rng.below(5) == 0 { 0 } else { rng.int(m) })
        .collect();
    let den = match rng.below(4) {
        0 => 1,
        1 => rng.int(5).abs() + 1,
        2 => rng.int(1 << 20).abs() + 1,
        _ => rng.int(m).abs().max(1),
    };
    k.from_powers(&coefficients, den).unwrap()
}

/// Elements of every kind: zero, integers, rationals, monomials, roots of
/// unity, sparse and dense ones of small, medium and huge coefficients,
/// and products of huge ones (near the bounds of `i128`).
fn samples(k: &Cyclotomic, rng: &mut Lcg, count: usize) -> Vec<CyclotomicNumber> {
    let n = i64::from(k.order());
    let mut out = vec![
        k.zero(),
        k.one(),
        k.integer(-1),
        k.integer(i64::MAX),
        k.integer(i64::MIN),
        k.rational(3, -7).unwrap(),
        k.rational(i64::MAX, 3).unwrap(),
    ];
    for j in 0..n.min(12) {
        out.push(k.zeta(j).unwrap());
        out.push(k.negate(&k.zeta(j).unwrap()).unwrap());
        let mut powers = vec![0i64; j as usize + 1];
        powers[j as usize] = rng.int(9);
        out.push(k.from_powers(&powers, rng.int(4).abs() + 1).unwrap());
    }
    for i in 0..count {
        let bits = [2, 2, 2, 8, 20, 40, 62, 63][i % 8];
        out.push(random_element(k, rng, bits));
    }
    // Products of large elements, some of which overflow.
    for _ in 0..count / 4 {
        let (a, b) = (random_element(k, rng, 40), random_element(k, rng, 40));
        if let Ok(p) = k.times(&a, &b) {
            out.push(p);
        }
    }
    out
}

#[test]
fn cyclotomic_arithmetic_matches_the_first_version() {
    let mut rng = Lcg(2026);
    let mut overflows = 0;
    for n in ORDERS {
        let k = Cyclotomic::new(n).unwrap();
        let old = OldField::new(&k);
        // The field's own data and the constructors.
        assert_eq!(
            format!("{k:?}"),
            format!(
                "Cyclotomic {{ n: {n}, modulus: {:?}, units: {:?} }}",
                old.phi, old.units
            )
        );
        for j in -3..2 * i64::from(n) + 3 {
            assert!(agree(k.zeta(j), old.zeta(j)));
        }
        for (num, den) in [
            (0, 1),
            (0, -5),
            (6, -4),
            (-9, 12),
            (i64::MIN, -1),
            (1, i64::MIN),
        ] {
            let mut c = vec![0i128; old.d()];
            c[0] = num.into();
            assert!(agree(k.rational(num, den), old.normalize(c, den.into())));
            assert_eq!(parts(&k.integer(num)), old.integer(num));
        }
        for _ in 0..20 {
            let len = rng.below(3 * n as usize + 2);
            let coefficients: Vec<i64> = (0..len).map(|_| rng.int(1 << 40)).collect();
            let den = rng.int(1 << 30);
            assert!(agree(
                k.from_powers(&coefficients, den),
                old.powers(&coefficients, den)
            ));
        }
        let xs = samples(&k, &mut rng, if n > 30 { 24 } else { 60 });
        for x in &xs {
            let ox = parts(x);
            assert!(k.is_well_defined_element(x));
            assert_eq!(k.is_zero(x), old.is_zero(&ox));
            assert_eq!(k.is_one(x), ox == old.integer(1));
            assert_eq!(x.as_rational(), old.as_rational(&ox));
            assert_eq!(
                format!("{x:?}"),
                format!(
                    "CyclotomicNumber {{ numerator: {:?}, denominator: {} }}",
                    ox.0, ox.1
                )
            );
            assert!(agree(k.negate(x), old.negate(&ox)));
            assert!(agree(k.conjugate(x), old.galois(&ox, -1)));
            for g in [2, 3, 5, 7, -1, -3] {
                assert!(agree(k.galois(x, g), old.galois(&ox, g)));
            }
            assert_eq!(k.as_root_of_unity(x), old.as_root_of_unity(&ox));
        }
        for (i, x) in xs.iter().enumerate() {
            for y in xs.iter().skip(i % 3).step_by(3) {
                let (ox, oy) = (parts(x), parts(y));
                let product = k.times(x, y);
                overflows += usize::from(matches!(product, Err(Error::Overflow(_))));
                assert!(agree(product, old.times(&ox, &oy)), "{x:?} · {y:?}");
                assert!(agree(k.plus(x, y), old.plus(&ox, &oy)), "{x:?} + {y:?}");
                let difference = old.negate(&oy).and_then(|m| old.plus(&ox, &m));
                assert!(agree(k.minus(x, y), difference));
            }
        }
        // Embeddings into the multiples present.
        for m in ORDERS.iter().filter(|&&m| m % n == 0 && m != n) {
            let target = Cyclotomic::new(*m).unwrap();
            let old_target = OldField::new(&target);
            for x in xs.iter().take(30) {
                assert!(agree(
                    k.embed(x, &target),
                    old.embed(&parts(x), &old_target)
                ));
            }
        }
    }
    // The large samples do reach the bounds of `i128`.
    assert!(overflows > 100, "only {overflows} overflows");
}

#[test]
fn cyclotomic_inverses_match_the_first_version() {
    let mut rng = Lcg(7);
    let (mut same, mut now_computed, mut both_overflow) = (0, 0, 0);
    for n in ORDERS {
        let k = Cyclotomic::new(n).unwrap();
        let old = OldField::new(&k);
        let count = match n {
            80 | 105 => 12,
            24 | 30 => 40,
            _ => 120,
        };
        for x in samples(&k, &mut rng, count) {
            let ox = parts(&x);
            match (k.invert(&x), old.invert(&ox)) {
                (Ok(y), Ok(z)) => {
                    assert_eq!(parts(&y), z, "the inverse of {x:?}");
                    same += 1;
                }
                (Ok(y), Err(Error::Overflow(_))) => {
                    assert_eq!(old.times(&ox, &parts(&y)), Ok(old.integer(1)));
                    now_computed += 1;
                }
                (Err(e), Err(f)) => {
                    assert_eq!(e, f, "the inverse of {x:?}");
                    both_overflow += usize::from(matches!(e, Error::Overflow(_)));
                }
                (new, old) => panic!("the inverse of {x:?}: {new:?} against {old:?}"),
            }
        }
    }
    println!(
        "inverses: {same} equal, {now_computed} now computed, {both_overflow} overflow in both"
    );
    assert!(same > 1000 && both_overflow > 10);
}

// ----- the first version's dense matrices -----

fn old_product<K: Field>(
    k: &K,
    a: &DenseMatrix<K::Element>,
    b: &DenseMatrix<K::Element>,
) -> Result<DenseMatrix<K::Element>> {
    if a.cols() != b.rows() {
        return Err(Error::NotComposable);
    }
    let mut out = vec![k.zero(); a.rows() * b.cols()];
    for i in 0..a.rows() {
        for l in 0..a.cols() {
            let x = a.entry(i, l);
            if k.is_zero(x) {
                continue;
            }
            for j in 0..b.cols() {
                let y = b.entry(l, j);
                if k.is_zero(y) {
                    continue;
                }
                let at = &mut out[i * b.cols() + j];
                *at = k.plus(at, &k.times(x, y)?)?;
            }
        }
    }
    DenseMatrix::new(a.rows(), b.cols(), out)
}

fn old_kronecker<K: Field>(
    k: &K,
    a: &DenseMatrix<K::Element>,
    b: &DenseMatrix<K::Element>,
) -> Result<DenseMatrix<K::Element>> {
    let (rows, cols) = (a.rows() * b.rows(), a.cols() * b.cols());
    let mut out = vec![k.zero(); rows * cols];
    for i in 0..a.rows() {
        for j in 0..a.cols() {
            let x = a.entry(i, j);
            if k.is_zero(x) {
                continue;
            }
            for p in 0..b.rows() {
                for q in 0..b.cols() {
                    out[(i * b.rows() + p) * cols + j * b.cols() + q] =
                        k.times(x, b.entry(p, q))?;
                }
            }
        }
    }
    DenseMatrix::new(rows, cols, out)
}

/// The reduced row echelon form of ea5adb1 and its pivots.
fn old_rref<K: Field>(k: &K, a: &DenseMatrix<K::Element>) -> Result<(Vec<K::Element>, Vec<usize>)> {
    let (rows, cols) = (a.rows(), a.cols());
    let mut m = a.entries().to_vec();
    let mut pivots = Vec::new();
    let mut r = 0;
    for col in 0..cols {
        let Some(found) = (r..rows).find(|&i| !k.is_zero(&m[i * cols + col])) else {
            continue;
        };
        for j in 0..cols {
            m.swap(r * cols + j, found * cols + j);
        }
        let inv = k.invert(&m[r * cols + col])?;
        for j in 0..cols {
            m[r * cols + j] = k.times(&inv, &m[r * cols + j])?;
        }
        for i in 0..rows {
            if i == r || k.is_zero(&m[i * cols + col]) {
                continue;
            }
            let factor = m[i * cols + col].clone();
            for j in 0..cols {
                m[i * cols + j] =
                    k.minus(&m[i * cols + j], &k.times(&factor, &m[r * cols + j])?)?;
            }
        }
        pivots.push(col);
        r += 1;
        if r == rows {
            break;
        }
    }
    Ok((m, pivots))
}

fn old_inverse<K: Field>(k: &K, a: &DenseMatrix<K::Element>) -> Result<DenseMatrix<K::Element>> {
    let n = a.rows();
    if a.cols() != n {
        return Err(Error::NotParallel);
    }
    if n == 0 {
        return Ok(a.clone());
    }
    let mut wide = vec![k.zero(); 2 * n * n];
    for i in 0..n {
        for j in 0..n {
            wide[i * 2 * n + j] = a.entry(i, j).clone();
        }
        wide[i * 2 * n + n + i] = k.one();
    }
    let (reduced, pivots) = old_rref(k, &DenseMatrix::new(n, 2 * n, wide)?)?;
    if pivots.len() < n || pivots[n - 1] != n - 1 {
        return Err(Error::NotInvertible);
    }
    let inv: Vec<_> = (0..n * n)
        .map(|t| reduced[(t / n) * 2 * n + n + t % n].clone())
        .collect();
    let inv = DenseMatrix::new(n, n, inv)?;
    if old_product(k, a, &inv)? != DenseMatrix::identity(k, n)? {
        return Err(Error::UniversalPropertyFails(
            "a matrix inverse does not multiply to I",
        ));
    }
    Ok(inv)
}

fn random_matrix<K: Field>(
    k: &K,
    shape: (usize, usize),
    density: usize,
    rng: &mut Lcg,
    entry: &mut impl FnMut(&mut Lcg) -> K::Element,
) -> DenseMatrix<K::Element> {
    let entries = (0..shape.0 * shape.1)
        .map(|_| {
            if rng.below(100) < density {
                entry(rng)
            } else {
                k.zero()
            }
        })
        .collect();
    DenseMatrix::new(shape.0, shape.1, entries).unwrap()
}

fn check_matrices<K: Field>(k: &K, rng: &mut Lcg, mut entry: impl FnMut(&mut Lcg) -> K::Element) {
    for _ in 0..60 {
        let (n, m, p) = (rng.below(14), rng.below(14), rng.below(14));
        let density = [3, 20, 60, 100][rng.below(4)];
        let a = random_matrix(k, (n, m), density, rng, &mut entry);
        let b = random_matrix(k, (m, p), density, rng, &mut entry);
        assert_eq!(a.product(k, &b), old_product(k, &a, &b));
        assert_eq!(
            a.product(k, &a.transpose()),
            old_product(k, &a, &a.transpose())
        );
        assert_eq!(a.product(k, &a), old_product(k, &a, &a));
        let (s, t) = (rng.below(4), rng.below(4));
        let small_a = random_matrix(k, (s, t), density, rng, &mut entry);
        let small_b = random_matrix(k, (t, s + 1), density, rng, &mut entry);
        assert_eq!(
            small_a.kronecker(k, &small_b),
            old_kronecker(k, &small_a, &small_b)
        );
        let square = random_matrix(k, (n.min(7), n.min(7)), density, rng, &mut entry);
        assert_eq!(square.inverse(k), old_inverse(k, &square));
        assert_eq!(a.rank(k), old_rref(k, &a).map(|(_, p)| p.len()));
    }
}

#[test]
fn dense_matrices_match_the_first_version() {
    let mut rng = Lcg(99);
    for n in [3, 5, 16] {
        let k = Cyclotomic::new(n).unwrap();
        check_matrices(&k, &mut rng, |r| random_element(&k, r, 3));
        // Large entries, so that some products overflow.
        check_matrices(&k, &mut rng, |r| random_element(&k, r, 50));
    }
    for p in [2, 7, 65521] {
        let f = PrimeField::new(p).unwrap();
        check_matrices(&f, &mut rng, |r| (r.next_u64() % u64::from(p)) as u32);
    }
}

// ----- the first version's structure morphisms of fusion categories -----

/// The offsets of ea5adb1's layout, `offsets[c][a r + b]`, and the sizes.
type OldLayout = (Vec<Vec<Option<usize>>>, Vec<usize>);

fn old_layout<K: Field>(c: &FusionCategory<K>, x: &[usize], y: &[usize]) -> OldLayout {
    let rules = c.rules();
    let r = rules.rank();
    let mut offsets = vec![vec![None; r * r]; r];
    let mut sizes = vec![0usize; r];
    for a in 0..r {
        for b in 0..r {
            if x[a] == 0 || y[b] == 0 {
                continue;
            }
            for &cc in rules.products(a, b) {
                offsets[cc][a * r + b] = Some(sizes[cc]);
                sizes[cc] += x[a] * y[b];
            }
        }
    }
    (offsets, sizes)
}

/// `F^{abc}_d` (rows, columns, matrix, inverse) from the public symbols.
type FData<E> = (Vec<usize>, Vec<usize>, DenseMatrix<E>, DenseMatrix<E>);

fn f_matrix<K: Field>(c: &FusionCategory<K>, [a, b, cc, d]: [usize; 4]) -> FData<K::Element> {
    let rules = c.rules();
    let r = rules.rank();
    let n = |x, y, z| rules.multiplicity(x, y, z) == 1;
    let rows: Vec<usize> = (0..r).filter(|&e| n(a, b, e) && n(e, cc, d)).collect();
    let cols: Vec<usize> = (0..r).filter(|&f| n(b, cc, f) && n(a, f, d)).collect();
    let entries = rows
        .iter()
        .flat_map(|&e| cols.iter().map(move |&f| (e, f)))
        .map(|(e, f)| c.f_symbol([a, b, cc, d, e, f]).unwrap().clone())
        .collect();
    let m = DenseMatrix::new(rows.len(), cols.len(), entries).unwrap();
    let inverse = old_inverse(c.field(), &m).unwrap();
    (rows, cols, m, inverse)
}

/// Blocks given as entry vectors, as a morphism `source → range`.
fn assemble<K: Field>(
    c: &FusionCategory<K>,
    source: &[usize],
    range: &[usize],
    blocks: Vec<Vec<K::Element>>,
) -> Result<FusionMorphism<K::Element>> {
    let blocks = blocks
        .into_iter()
        .enumerate()
        .map(|(d, e)| DenseMatrix::new(source[d], range[d], e).unwrap())
        .collect();
    c.morphism(source, range, blocks)
}

fn zero_entries<K: Field>(k: &K, source: &[usize], range: &[usize]) -> Vec<Vec<K::Element>> {
    source
        .iter()
        .zip(range)
        .map(|(&m, &n)| vec![k.zero(); m * n])
        .collect()
}

fn old_associator<K: Field>(
    c: &FusionCategory<K>,
    (x, y, z): (&[usize], &[usize], &[usize]),
    inverse: bool,
) -> Result<FusionMorphism<K::Element>> {
    let k = c.field();
    let r = c.rank();
    let (xy, w) = old_layout(c, x, y);
    let (wz, left) = old_layout(c, &w, z);
    let (yz, u) = old_layout(c, y, z);
    let (xu, right) = old_layout(c, x, &u);
    let (source, range) = if inverse {
        (&right, &left)
    } else {
        (&left, &right)
    };
    let mut blocks = zero_entries(k, source, range);
    for d in 0..r {
        for e in 0..r {
            for cc in 0..r {
                let Some(o2) = wz[d][e * r + cc] else {
                    continue;
                };
                for a in 0..r {
                    for b in 0..r {
                        let Some(o1) = xy[e][a * r + b] else { continue };
                        let (rows, cols, m, inv) = f_matrix(c, [a, b, cc, d]);
                        let row_e = rows.iter().position(|&t| t == e).unwrap();
                        for (col_f, &f) in cols.iter().enumerate() {
                            let (Some(o3), Some(o4)) = (yz[f][b * r + cc], xu[d][a * r + f]) else {
                                continue;
                            };
                            let value = if inverse {
                                inv.entry(col_f, row_e)
                            } else {
                                m.entry(row_e, col_f)
                            };
                            if k.is_zero(value) {
                                continue;
                            }
                            for i in 0..x[a] {
                                for j in 0..y[b] {
                                    let kk = o1 + i * y[b] + j;
                                    for l in 0..z[cc] {
                                        let row = o2 + kk * z[cc] + l;
                                        let col = o4 + i * u[f] + o3 + j * z[cc] + l;
                                        let (p, q) = if inverse { (col, row) } else { (row, col) };
                                        blocks[d][p * range[d] + q] = value.clone();
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assemble(c, source, range, blocks)
}

fn old_braiding<K: Field>(
    c: &FusionCategory<K>,
    x: &[usize],
    y: &[usize],
    inverse: bool,
) -> Result<FusionMorphism<K::Element>> {
    let k = c.field();
    let r = c.rank();
    let (xy, sxy) = old_layout(c, x, y);
    let (yx, syx) = old_layout(c, y, x);
    let (source, range) = if inverse { (&syx, &sxy) } else { (&sxy, &syx) };
    let mut blocks = zero_entries(k, source, range);
    for cc in 0..r {
        for a in 0..r {
            for b in 0..r {
                let (Some(o), Some(o2)) = (xy[cc][a * r + b], yx[cc][b * r + a]) else {
                    continue;
                };
                let rr = c
                    .r_symbol([a, b, cc])
                    .ok_or(Error::DoesNotExist("braiding"))?;
                let value = if inverse { k.invert(rr)? } else { rr.clone() };
                for i in 0..x[a] {
                    for j in 0..y[b] {
                        let (row, col) = (o + i * y[b] + j, o2 + j * x[a] + i);
                        let (p, q) = if inverse { (col, row) } else { (row, col) };
                        blocks[cc][p * range[cc] + q] = value.clone();
                    }
                }
            }
        }
    }
    assemble(c, source, range, blocks)
}

fn old_tensor<K: Field>(
    c: &FusionCategory<K>,
    f: &FusionMorphism<K::Element>,
    g: &FusionMorphism<K::Element>,
) -> Result<FusionMorphism<K::Element>> {
    let k = c.field();
    let r = c.rank();
    let (so, ss) = old_layout(c, f.source(), g.source());
    let (ro, rs) = old_layout(c, f.range(), g.range());
    let mut blocks = zero_entries(k, &ss, &rs);
    for cc in 0..r {
        for a in 0..r {
            for b in 0..r {
                let (Some(o), Some(o2)) = (so[cc][a * r + b], ro[cc][a * r + b]) else {
                    continue;
                };
                let kron = old_kronecker(k, f.block(a), g.block(b))?;
                for i in 0..kron.rows() {
                    for j in 0..kron.cols() {
                        blocks[cc][(o + i) * rs[cc] + o2 + j] = kron.entry(i, j).clone();
                    }
                }
            }
        }
    }
    assemble(c, &ss, &rs, blocks)
}

/// The first version's pairing of the `i`-th copies of each `a` and `a*`
/// in `first ⊗ second` (`x ⊗ x*` or `x* ⊗ x`), into or out of the unit.
fn old_pairing<K: Field>(
    c: &FusionCategory<K>,
    x: &[usize],
    dual_first: bool,
    into_unit: bool,
    scalar: &dyn Fn(usize) -> K::Element,
) -> Result<FusionMorphism<K::Element>> {
    let k = c.field();
    let r = c.rank();
    let dx = c.dual_on_objects(&x.to_vec())?;
    let (offsets, sizes) = if dual_first {
        old_layout(c, &dx, x)
    } else {
        old_layout(c, x, &dx)
    };
    let unit = c.simple(0);
    let (source, range) = if into_unit {
        (sizes, unit)
    } else {
        (unit, sizes)
    };
    let mut blocks = zero_entries(k, &source, &range);
    for a in 0..r {
        let d = c.rules().dual(a);
        let (p, q) = if dual_first { (d, a) } else { (a, d) };
        let Some(o) = offsets[0][p * r + q] else {
            continue;
        };
        for i in 0..x[a] {
            blocks[0][o + i * x[a] + i] = scalar(a);
        }
    }
    assemble(c, &source, &range, blocks)
}

/// A random morphism `x → y` with a quarter of its entries nonzero.
fn random_morphism<K: Field>(
    c: &FusionCategory<K>,
    (x, y): (&[usize], &[usize]),
    rng: &mut Lcg,
    entry: &mut impl FnMut(&mut Lcg) -> K::Element,
) -> FusionMorphism<K::Element> {
    let k = c.field();
    let blocks = x
        .iter()
        .zip(y)
        .map(|(&m, &n)| {
            let entries = (0..m * n)
                .map(|_| {
                    if rng.below(4) == 0 {
                        entry(rng)
                    } else {
                        k.zero()
                    }
                })
                .collect();
            DenseMatrix::new(m, n, entries).unwrap()
        })
        .collect();
    c.morphism(x, y, blocks).unwrap()
}

fn random_object(rank: usize, rng: &mut Lcg, most: usize) -> Vec<usize> {
    (0..rank).map(|_| rng.below(most + 1)).collect()
}

fn check_structure<K: Field>(
    c: &FusionCategory<K>,
    rng: &mut Lcg,
    (most, rounds): (usize, usize),
    mut entry: impl FnMut(&mut Lcg) -> K::Element,
) {
    let r = c.rank();
    let k = c.field();
    for _ in 0..rounds {
        let x = random_object(r, rng, most);
        let y = random_object(r, rng, most);
        let z = random_object(r, rng, most);
        assert_eq!(
            c.tensor_product_on_objects(&x, &y).unwrap(),
            old_layout(c, &x, &y).1
        );
        assert_eq!(
            c.associator_left_to_right(&x, &y, &z),
            old_associator(c, (&x, &y, &z), false)
        );
        assert_eq!(
            c.associator_right_to_left(&x, &y, &z),
            old_associator(c, (&x, &y, &z), true)
        );
        if c.is_braided() {
            assert_eq!(c.braiding(&x, &y), old_braiding(c, &x, &y, false));
            assert_eq!(c.braiding_inverse(&x, &y), old_braiding(c, &x, &y, true));
        }
        // Tensor products, composites, sums and daggers of random morphisms.
        let (x2, y2) = (random_object(r, rng, most), random_object(r, rng, most));
        let f = random_morphism(c, (&x, &x2), rng, &mut entry);
        let g = random_morphism(c, (&y, &y2), rng, &mut entry);
        assert_eq!(c.tensor_product_on_morphisms(&f, &g), old_tensor(c, &f, &g));
        assert_eq!(c.tensor_product_on_morphisms(&g, &f), old_tensor(c, &g, &f));
        let h = random_morphism(c, (&x2, &z), rng, &mut entry);
        let blocks: Result<Vec<_>> = (0..r)
            .map(|a| old_product(k, f.block(a), h.block(a)))
            .collect();
        assert_eq!(
            c.pre_compose(&f, &h),
            blocks.and_then(|b| c.morphism(&x, &z, b))
        );
        let id = c.identity_morphism(&z);
        assert_eq!(
            c.pre_compose_list(&[f.clone(), h.clone(), id.clone()]),
            c.pre_compose(&f, &h).and_then(|fh| c.pre_compose(&fh, &id))
        );
        assert_eq!(c.pre_compose_list(std::slice::from_ref(&f)), Ok(f.clone()));
        assert!(c.pre_compose_list(&[]).is_err());
        let f2 = random_morphism(c, (&x, &x2), rng, &mut entry);
        let sum: Result<Vec<_>> = (0..r).map(|a| f.block(a).sum(k, f2.block(a))).collect();
        assert_eq!(
            c.addition_for_morphisms(&f, &f2),
            sum.and_then(|b| c.morphism(&x, &x2, b))
        );
        let adjoint: Result<Vec<_>> = (0..r).map(|a| f.block(a).adjoint(k)).collect();
        assert_eq!(c.dagger(&f), adjoint.and_then(|b| c.morphism(&x2, &x, b)));
        // The duality data.
        let ev = |a: usize| c.evaluation_scalar(a).clone();
        assert_eq!(
            c.evaluation_for_dual(&x),
            old_pairing(c, &x, true, true, &ev)
        );
        assert_eq!(
            c.coevaluation_for_dual(&x),
            old_pairing(c, &x, false, false, &|_| k.one())
        );
        if c.is_pivotal() {
            let right = |a: usize| {
                let t = c.pivotal_coefficient(a).unwrap();
                k.times(t, c.evaluation_scalar(c.rules().dual(a))).unwrap()
            };
            let inverse = |a: usize| k.invert(c.pivotal_coefficient(a).unwrap()).unwrap();
            assert_eq!(
                c.right_evaluation_for_dual(&x),
                old_pairing(c, &x, false, true, &right)
            );
            assert_eq!(
                c.right_coevaluation_for_dual(&x),
                old_pairing(c, &x, true, false, &inverse)
            );
        }
    }
}

#[test]
fn fusion_structure_morphisms_match_the_first_version() {
    let mut rng = Lcg(4);
    let fib = examples::fibonacci().unwrap();
    let ising = examples::ising().unwrap();
    for c in [
        fib.clone(),
        ising.clone(),
        examples::semion().unwrap(),
        examples::toric_code().unwrap(),
        examples::cyclic_anyons(3, 2).unwrap(),
        examples::pointed(4, 1).unwrap(),
    ] {
        let most = if c.rank() <= 3 { 3 } else { 2 };
        let k = c.field().clone();
        check_structure(&c, &mut rng, (most, 25), |r| random_element(&k, r, 3));
    }
    let ff = fib.deligne_product(&fib).unwrap();
    let k = ff.field().clone();
    check_structure(&ff, &mut rng, (1, 15), |r| random_element(&k, r, 3));
    // Large entries: some tensor products and composites overflow.
    let k = fib.field().clone();
    check_structure(&fib, &mut rng, (2, 25), |r| random_element(&k, r, 62));
    // Over finite fields.
    let fib11 = fib.reduce(11, 3).unwrap();
    check_structure(&fib11, &mut rng, (3, 25), |r| (r.next_u64() % 11) as u32);
    let ising17 = ising.reduce(17, 3).unwrap();
    check_structure(&ising17, &mut rng, (2, 25), |r| (r.next_u64() % 17) as u32);
}

// ----- the first version's checks in the constructors -----

fn quadruples(n: usize) -> impl Iterator<Item = [usize; 4]> {
    (0..n * n * n * n).map(move |t| [t / (n * n * n), t / (n * n) % n, t / n % n, t % n])
}

/// An F-matrix of the first version: rows, columns, matrix, inverse.
struct OldF<E> {
    rows: Vec<usize>,
    cols: Vec<usize>,
    matrix: DenseMatrix<E>,
    inverse: DenseMatrix<E>,
}

impl<E: Clone + PartialEq> OldF<E> {
    fn get(&self, e: usize, f: usize) -> Option<&E> {
        let i = self.rows.iter().position(|&x| x == e)?;
        let j = self.cols.iter().position(|&x| x == f)?;
        Some(self.matrix.entry(i, j))
    }
    fn get_inverse(&self, f: usize, e: usize) -> Option<&E> {
        let i = self.rows.iter().position(|&x| x == e)?;
        let j = self.cols.iter().position(|&x| x == f)?;
        Some(self.inverse.entry(j, i))
    }
}

type Symbols<'a, E> = &'a dyn Fn([usize; 6]) -> Result<E>;

/// The F-matrices as ea5adb1's `FusionCategory::new` built and checked
/// them (squareness, elements, normalization, invertibility, in this
/// order).
fn old_f_matrices<K: Field>(
    k: &K,
    rules: &FusionRules,
    f: Symbols<K::Element>,
) -> Result<Vec<OldF<K::Element>>> {
    let r = rules.rank();
    let n = |a, b, c| rules.multiplicity(a, b, c) == 1;
    let mut out = Vec::new();
    for [a, b, c, d] in quadruples(r) {
        let rows: Vec<usize> = (0..r).filter(|&e| n(a, b, e) && n(e, c, d)).collect();
        let cols: Vec<usize> = (0..r).filter(|&x| n(b, c, x) && n(a, x, d)).collect();
        if rows.len() != cols.len() {
            return Err(Error::AxiomFails("an F-matrix is not square"));
        }
        let mut entries = Vec::new();
        for &e in &rows {
            for &x in &cols {
                let value = f([a, b, c, d, e, x])?;
                if !k.is_well_defined_element(&value) {
                    return Err(Error::NotWellDefined(
                        "F-symbol (not an element of the field)",
                    ));
                }
                entries.push(value);
            }
        }
        let matrix = DenseMatrix::new(rows.len(), cols.len(), entries)?;
        if (a == 0 || b == 0 || c == 0)
            && !rows.is_empty()
            && matrix != DenseMatrix::identity(k, 1)?
        {
            return Err(Error::AxiomFails(
                "the F-symbols are not normalized: F^{abc}_d ≠ 1 with a, b or c the unit",
            ));
        }
        let inverse = old_inverse(k, &matrix).map_err(|e| match e {
            Error::NotInvertible => Error::AxiomFails("an F-matrix is not invertible"),
            e => e,
        })?;
        out.push(OldF {
            rows,
            cols,
            matrix,
            inverse,
        });
    }
    Ok(out)
}

/// The outcome of ea5adb1's `FusionCategory::new`: the F-matrices, the
/// whole pentagon, and the evaluation scalars (rigidity).
fn old_new_outcome<K: Field>(k: &K, rules: &FusionRules, f: Symbols<K::Element>) -> Result<()> {
    let r = rules.rank();
    let table = old_f_matrices(k, rules, f)?;
    let symbol = |a: usize, b: usize, c: usize, d: usize| &table[((a * r + b) * r + c) * r + d];
    let has = |a, b, c| rules.multiplicity(a, b, c) == 1;
    let zero = k.zero();
    for [a, b, c, d] in quadruples(r) {
        for x in 0..r {
            for &e in rules.products(a, b) {
                for &g in rules.products(e, c) {
                    if !has(g, d, x) {
                        continue;
                    }
                    for &l in rules.products(c, d) {
                        for &kk in rules.products(b, l) {
                            if !has(a, kk, x) {
                                continue;
                            }
                            let left = k.times(
                                symbol(e, c, d, x).get(g, l).unwrap_or(&zero),
                                symbol(a, b, l, x).get(e, kk).unwrap_or(&zero),
                            )?;
                            let mut right = k.zero();
                            for &f in rules.products(b, c) {
                                let (Some(p), Some(q), Some(s)) = (
                                    symbol(a, b, c, g).get(e, f),
                                    symbol(a, f, d, x).get(g, kk),
                                    symbol(b, c, d, kk).get(f, l),
                                ) else {
                                    continue;
                                };
                                right = k.plus(&right, &k.times(&k.times(p, q)?, s)?)?;
                            }
                            if left != right {
                                return Err(Error::AxiomFails("pentagon (on simple objects)"));
                            }
                        }
                    }
                }
            }
        }
    }
    for a in 0..r {
        let d = rules.dual(a);
        let first = symbol(a, d, a, a).get(0, 0).ok_or(Error::AxiomFails(
            "rigidity: F^{a a* a}_a has no entry (0, 0)",
        ))?;
        let e = k.invert(first).map_err(|_| {
            Error::AxiomFails("rigidity: F^{a a* a}_{a; 0, 0} = 0, so a has no dual")
        })?;
        let second = symbol(d, a, d, d)
            .get_inverse(0, 0)
            .ok_or(Error::AxiomFails(
                "rigidity: F^{a* a a*}_{a*} has no entry (0, 0)",
            ))?;
        if !k.is_one(&k.times(second, &e)?) {
            return Err(Error::AxiomFails(
                "rigidity: the second snake fails ((F^{a* a a*}_{a*})⁻¹_{00} e_a ≠ 1)",
            ));
        }
    }
    Ok(())
}

/// The outcome of ea5adb1's `with_braiding` on a category `c` (built
/// without errors), with all of its hexagons.
fn old_braiding_outcome<K: Field>(
    c: &FusionCategory<K>,
    rr: &dyn Fn([usize; 3]) -> Result<K::Element>,
) -> Result<()> {
    let k = c.field();
    let rules = c.rules();
    let n = rules.rank();
    if (0..n).any(|a| (0..n).any(|b| rules.products(a, b) != rules.products(b, a))) {
        return Err(Error::AxiomFails(
            "the fusion rules are not commutative, so there is no braiding",
        ));
    }
    let mut values = vec![k.zero(); n * n * n];
    for a in 0..n {
        for b in 0..n {
            for &cc in rules.products(a, b) {
                let value = rr([a, b, cc])?;
                if !k.is_well_defined_element(&value) {
                    return Err(Error::NotWellDefined(
                        "R-symbol (not an element of the field)",
                    ));
                }
                if (a == 0 || b == 0) && !k.is_one(&value) {
                    return Err(Error::AxiomFails(
                        "the R-symbols are not normalized: R^{0a} or R^{a0} ≠ 1",
                    ));
                }
                k.invert(&value)
                    .map_err(|_| Error::AxiomFails("an R-symbol is zero"))?;
                values[(a * n + b) * n + cc] = value;
            }
        }
    }
    let table: Vec<OldF<K::Element>> = quadruples(n)
        .map(|q| {
            let (rows, cols, matrix, inverse) = f_matrix(c, q);
            OldF {
                rows,
                cols,
                matrix,
                inverse,
            }
        })
        .collect();
    let symbol = |a: usize, b: usize, cc: usize, d: usize| &table[((a * n + b) * n + cc) * n + d];
    let r = |a: usize, b: usize, cc: usize| &values[(a * n + b) * n + cc];
    let zero = k.zero();
    for [a, b, cc, x] in quadruples(n) {
        let first = symbol(a, b, cc, x);
        for &e in &first.rows {
            for &g in &symbol(b, cc, a, x).cols {
                let mut left = k.zero();
                for &f in &first.cols {
                    let (Some(p), Some(q)) = (first.get(e, f), symbol(b, cc, a, x).get(f, g))
                    else {
                        continue;
                    };
                    left = k.plus(&left, &k.times(&k.times(p, r(a, f, x))?, q)?)?;
                }
                let right = match symbol(b, a, cc, x).get(e, g) {
                    Some(m) => k.times(&k.times(r(a, b, e), m)?, r(a, cc, g))?,
                    None => zero.clone(),
                };
                if left != right {
                    return Err(Error::AxiomFails("first hexagon (on simple objects)"));
                }
            }
        }
        for &f in &first.cols {
            for &g in &symbol(cc, a, b, x).rows {
                let mut left = k.zero();
                for &e in &first.rows {
                    let (Some(p), Some(q)) = (
                        first.get_inverse(f, e),
                        symbol(cc, a, b, x).get_inverse(e, g),
                    ) else {
                        continue;
                    };
                    left = k.plus(&left, &k.times(&k.times(p, r(e, cc, x))?, q)?)?;
                }
                let right = match symbol(a, cc, b, x).get_inverse(f, g) {
                    Some(m) => k.times(&k.times(r(b, cc, f), m)?, r(a, cc, g))?,
                    None => zero.clone(),
                };
                if left != right {
                    return Err(Error::AxiomFails("second hexagon (on simple objects)"));
                }
            }
        }
    }
    Ok(())
}

/// The admissible indices `[a, b, c, d, e, f]` of the F-symbols.
fn admissible_f(rules: &FusionRules) -> Vec<[usize; 6]> {
    let r = rules.rank();
    let n = |a, b, c| rules.multiplicity(a, b, c) == 1;
    let mut out = Vec::new();
    for [a, b, c, d] in quadruples(r) {
        for e in (0..r).filter(|&e| n(a, b, e) && n(e, c, d)) {
            for f in (0..r).filter(|&f| n(b, c, f) && n(a, f, d)) {
                out.push([a, b, c, d, e, f]);
            }
        }
    }
    out
}

/// A replacement for one symbol: its negative, plus one, zero, a root of
/// unity times it, a random element, or itself.
fn perturb<K: Field>(k: &K, x: &K::Element, choice: usize, other: K::Element) -> K::Element {
    match choice {
        0 => k.negate(x).unwrap(),
        1 => k.plus(x, &k.one()).unwrap(),
        2 => k.zero(),
        3 => k.times(x, &other).unwrap_or_else(|_| other.clone()),
        4 => other,
        _ => x.clone(),
    }
}

fn check_constructors<K: Field>(
    c: &FusionCategory<K>,
    rng: &mut Lcg,
    rounds: usize,
    mut other: impl FnMut(&mut Lcg) -> K::Element,
) -> (usize, usize) {
    let k = c.field();
    let rules = c.rules();
    let indices = admissible_f(rules);
    let (mut accepted, mut rejected) = (0, 0);
    for round in 0..rounds {
        // One or two changed F-symbols; every fourth round, one with a
        // unit index.
        let mut changes: Vec<([usize; 6], K::Element)> = Vec::new();
        for _ in 0..1 + round % 2 {
            let at = if round % 4 == 0 {
                let units: Vec<_> = indices.iter().filter(|t| t[..3].contains(&0)).collect();
                *units[rng.below(units.len())]
            } else {
                indices[rng.below(indices.len())]
            };
            let value = perturb(k, c.f_symbol(at).unwrap(), rng.below(7), other(rng));
            changes.push((at, value));
        }
        let symbols = |t: [usize; 6]| -> Result<K::Element> {
            Ok(match changes.iter().find(|(at, _)| *at == t) {
                Some((_, v)) => v.clone(),
                None => c.f_symbol(t).unwrap().clone(),
            })
        };
        let new = FusionCategory::new(k.clone(), rules.clone(), symbols).map(|_| ());
        let old = old_new_outcome(k, rules, &symbols);
        assert_eq!(
            new,
            old,
            "F-symbols changed at {:?}",
            changes.iter().map(|c| c.0).collect::<Vec<_>>()
        );
        if new.is_ok() {
            accepted += 1
        } else {
            rejected += 1
        }
    }
    if c.is_braided() {
        let plain = c.without_braiding();
        let n = c.rank();
        let triples: Vec<[usize; 3]> = (0..n * n * n)
            .map(|t| [t / (n * n), t / n % n, t % n])
            .filter(|&[a, b, cc]| rules.multiplicity(a, b, cc) == 1)
            .collect();
        for round in 0..rounds {
            let at = if round % 4 == 0 {
                let units: Vec<_> = triples.iter().filter(|t| t[..2].contains(&0)).collect();
                *units[rng.below(units.len())]
            } else {
                triples[rng.below(triples.len())]
            };
            let value = perturb(k, c.r_symbol(at).unwrap(), rng.below(7), other(rng));
            let symbols = |t: [usize; 3]| -> Result<K::Element> {
                Ok(if t == at {
                    value.clone()
                } else {
                    c.r_symbol(t).unwrap().clone()
                })
            };
            let new = plain.clone().with_braiding(symbols).map(|_| ());
            assert_eq!(
                new,
                old_braiding_outcome(&plain, &symbols),
                "R-symbol changed at {at:?}"
            );
            if new.is_ok() {
                accepted += 1
            } else {
                rejected += 1
            }
        }
    }
    (accepted, rejected)
}

#[test]
fn constructors_decide_as_the_first_version() {
    let mut rng = Lcg(31);
    let (mut accepted, mut rejected) = (0, 0);
    let mut add = |(a, r): (usize, usize)| {
        accepted += a;
        rejected += r;
    };
    for c in [
        examples::fibonacci().unwrap(),
        examples::ising().unwrap(),
        examples::semion().unwrap(),
        examples::toric_code().unwrap(),
        examples::cyclic_anyons(3, 2).unwrap(),
        examples::cyclic_anyons(4, 1).unwrap(),
        examples::pointed(3, 1).unwrap(),
    ] {
        let k = c.field().clone();
        let roots = k.order() as i64;
        add(check_constructors(&c, &mut rng, 60, |r| {
            if r.below(2) == 0 {
                k.zeta(r.int(roots)).unwrap()
            } else {
                random_element(&k, r, 2)
            }
        }));
    }
    let fib11 = examples::fibonacci().unwrap().reduce(11, 3).unwrap();
    add(check_constructors(&fib11, &mut rng, 60, |r| {
        (r.next_u64() % 11) as u32
    }));
    println!("constructors: {accepted} accepted, {rejected} rejected");
    assert!(accepted > 50 && rejected > 300);
}

#[test]
fn deligne_products_match_the_checked_construction() {
    // The first version built the product with the checked constructors;
    // so does this, on the public API.
    let checked = |c: &FusionCategory<Cyclotomic>, d: &FusionCategory<Cyclotomic>| {
        let k = c.field().clone();
        let s = d.rank();
        let split = |x: usize| (x / s, x % s);
        let p = FusionCategory::new(
            k.clone(),
            c.rules().deligne_product(d.rules())?,
            |[a, b, cc, dd, e, f]| {
                let (x, y) = (split(a), split(b));
                let (z, w) = (split(cc), split(dd));
                let (u, v) = (split(e), split(f));
                k.times(
                    c.f_symbol([x.0, y.0, z.0, w.0, u.0, v.0]).unwrap(),
                    d.f_symbol([x.1, y.1, z.1, w.1, u.1, v.1]).unwrap(),
                )
            },
        )?;
        let p = if c.is_braided() && d.is_braided() {
            p.with_braiding(|[a, b, cc]| {
                let (x, y, z) = (split(a), split(b), split(cc));
                k.times(
                    c.r_symbol([x.0, y.0, z.0]).unwrap(),
                    d.r_symbol([x.1, y.1, z.1]).unwrap(),
                )
            })?
        } else {
            p
        };
        if c.is_pivotal() && d.is_pivotal() {
            let t = (0..c.rank() * s)
                .map(|x| {
                    let (a, b) = split(x);
                    k.times(
                        c.pivotal_coefficient(a).unwrap(),
                        d.pivotal_coefficient(b).unwrap(),
                    )
                })
                .collect::<Result<Vec<_>>>()?;
            p.with_pivotal(t)
        } else {
            Ok(p)
        }
    };
    let fib = examples::fibonacci().unwrap();
    let ising = examples::ising().unwrap();
    let semion = examples::semion().unwrap();
    let toric4 = examples::toric_code()
        .unwrap()
        .embed(&Cyclotomic::new(4).unwrap())
        .unwrap();
    let z3 = examples::cyclic_anyons(3, 2).unwrap();
    let mirror = fib
        .without_braiding()
        .with_braiding(|[a, b, cc]| fib.field().invert(fib.r_symbol([b, a, cc]).unwrap()))
        .unwrap();
    let pairs = [
        (&fib, &fib),
        (&fib, &mirror),
        (&ising, &ising),
        (&semion, &semion),
        (&semion, &toric4),
        (&toric4, &semion),
        (&z3, &z3),
    ];
    for (c, d) in pairs {
        assert_eq!(c.deligne_product(d), checked(c, d));
        // Without a braiding, or without a pivotal structure, on one side.
        assert_eq!(
            c.without_braiding().deligne_product(d),
            checked(&c.without_braiding(), d)
        );
        assert_eq!(
            c.deligne_product(&d.without_pivotal()),
            checked(c, &d.without_pivotal())
        );
    }
    // Different fields.
    assert_eq!(fib.deligne_product(&ising), Err(Error::CategoryMismatch));
}

// ----- the first version's modular data -----

fn old_modular_relations<K: Field>(c: &FusionCategory<K>) -> Result<()> {
    let fail = Error::AxiomFails;
    let k = c.field();
    let r = c.rank();
    if !c.is_modular()? {
        return Err(Error::NotWellDefined(
            "modular relations (not a modular category)",
        ));
    }
    let s = c.s_matrix()?;
    let t = c.t_matrix()?;
    let d = c.dimensions()?;
    let dim = c.global_dimension()?;
    if s.transpose() != s {
        return Err(fail("the S-matrix is not symmetric"));
    }
    if (0..r).any(|a| *s.entry(0, a) != d[a]) {
        return Err(fail("s_{0a} ≠ d_a"));
    }
    let s2 = old_product(k, &s, &s)?;
    if s2 != c.charge_conjugation()?.scale(k, &dim)? {
        return Err(fail("S² ≠ dim C · E"));
    }
    let (theta, (plus, minus)) = (c.twists()?, c.gauss_sums()?);
    for a in 0..r {
        for b in 0..r {
            let mut sum = k.zero();
            for &cc in c.rules().products(a, b) {
                sum = k.plus(&sum, &k.times(&theta[cc], &d[cc])?)?;
            }
            if *s.entry(a, b) != k.divide(&sum, &k.times(&theta[a], &theta[b])?)? {
                return Err(fail("s_{ab} ≠ θ_a⁻¹ θ_b⁻¹ Σ_c N_{ab}^c θ_c d_c"));
            }
        }
    }
    let cube = |m: &DenseMatrix<K::Element>| old_product(k, &old_product(k, m, m)?, m);
    let e = c.charge_conjugation()?;
    if cube(&old_product(k, &s, &t)?)? != old_product(k, &e, &s2)?.scale(k, &plus)? {
        return Err(fail("(ST)³ ≠ p_+ E S²"));
    }
    let inverses = theta
        .iter()
        .map(|x| k.invert(x))
        .collect::<Result<Vec<_>>>()?;
    let t_inverse = DenseMatrix::diagonal(k, &inverses)?;
    if cube(&old_product(k, &s, &t_inverse)?)? != s2.scale(k, &minus)? {
        return Err(fail("(ST⁻¹)³ ≠ p_- S²"));
    }
    if k.times(&plus, &minus)? != dim {
        return Err(fail("p_+ p_- ≠ dim C"));
    }
    for a in 0..r {
        for b in 0..r {
            for cc in 0..r {
                let cd = c.rules().dual(cc);
                let mut sum = k.zero();
                for x in 0..r {
                    let num = k.times(&k.times(s.entry(a, x), s.entry(b, x))?, s.entry(x, cd))?;
                    sum = k.plus(&sum, &k.divide(&num, s.entry(0, x))?)?;
                }
                if k.divide(&sum, &dim)? != k.integer(c.rules().multiplicity(a, b, cc) as i64) {
                    return Err(fail("the Verlinde formula fails"));
                }
            }
        }
    }
    Ok(())
}

fn check_modular<K: Field>(c: &FusionCategory<K>) {
    assert_eq!(c.check_modular_relations(), old_modular_relations(c));
    let old_data = c.s_matrix().and_then(|s| {
        let modular = c.is_spherical()? && s.rank(c.field())? == c.rank();
        Ok((
            c.dimensions()?,
            c.global_dimension()?,
            c.twists()?,
            c.t_matrix()?,
            c.gauss_sums()?,
            s,
            modular,
        ))
    });
    let new_data = c.modular_data().map(|m| {
        (
            m.dimensions,
            m.global_dimension,
            m.twists,
            m.t,
            m.gauss_sums,
            m.s,
            m.modular,
        )
    });
    assert_eq!(new_data, old_data);
}

#[test]
fn modular_data_match_the_first_version() {
    let fib = examples::fibonacci().unwrap();
    let ising = examples::ising().unwrap();
    let k = ising.field().clone();
    let other_pivotal = ising
        .without_pivotal()
        .with_pivotal(vec![k.one(), k.integer(-1), k.one()])
        .unwrap();
    for c in [
        fib.clone(),
        ising.clone(),
        other_pivotal,
        examples::semion().unwrap(),
        examples::toric_code().unwrap(),
        examples::cyclic_anyons(3, 2).unwrap(),
        examples::cyclic_anyons(4, 1).unwrap(),
        examples::cyclic_anyons(4, 2).unwrap(),
        examples::cyclic_anyons(5, 2).unwrap(),
        examples::pointed(4, 1).unwrap(),
        fib.deligne_product(&fib).unwrap(),
        ising.without_pivotal(),
        fib.without_braiding(),
    ] {
        check_modular(&c);
    }
    check_modular(&fib.reduce(11, 3).unwrap());
    check_modular(&ising.reduce(17, 3).unwrap());
}

// ----- the first version's `FinRel` -----

fn old_compose(f: &Relation, g: &Relation) -> Relation {
    FinRel
        .relation_from_fn(f.source(), g.range(), |x, z| {
            (0..f.range()).any(|y| f.contains(x, y) && g.contains(y, z))
        })
        .unwrap()
}

fn old_tensor_rel(f: &Relation, g: &Relation) -> Relation {
    let (n2, m2) = (g.source(), g.range());
    FinRel
        .relation_from_fn(f.source() * n2, f.range() * m2, |s, t| {
            f.contains(s / n2.max(1), t / m2.max(1)) && g.contains(s % n2.max(1), t % m2.max(1))
        })
        .unwrap()
}

fn old_listing(a: usize, b: usize, limit: usize) -> Result<Vec<Relation>> {
    let len = a * b;
    let count = u32::try_from(len)
        .ok()
        .and_then(|e| 1usize.checked_shl(e).filter(|_| e < usize::BITS))
        .filter(|&n| n <= limit)
        .ok_or(Error::LimitExceeded { limit })?;
    Ok((0..count)
        .map(|code| {
            let pairs: Vec<_> = (0..len)
                .filter(|&t| code >> (len - 1 - t) & 1 == 1)
                .map(|t| (t / b, t % b))
                .collect();
            FinRel.relation(a, b, &pairs).unwrap()
        })
        .collect())
}

fn random_relation(n: usize, m: usize, density: u64, rng: &mut Lcg) -> Relation {
    let bits: Vec<bool> = (0..n * m)
        .map(|_| rng.next_u64() % 1000 < density)
        .collect();
    FinRel
        .relation_from_fn(n, m, |x, y| bits[x * m + y])
        .unwrap()
}

#[test]
fn relations_match_the_first_version() {
    let mut rng = Lcg(64);
    let sizes = [0, 1, 2, 3, 7, 63, 64, 65, 127, 128, 130, 200];
    for _ in 0..120 {
        let (n, m, p) = (
            sizes[rng.below(12)],
            sizes[rng.below(12)],
            sizes[rng.below(12)],
        );
        let density = [0, 2, 30, 300, 700, 1000][rng.below(6)];
        let f = random_relation(n, m, density, &mut rng);
        let g = random_relation(m, p, density, &mut rng);
        assert_eq!(FinRel.pre_compose(&f, &g).unwrap(), old_compose(&f, &g));
        let converse = FinRel
            .relation_from_fn(m, n, |y, x| f.contains(x, y))
            .unwrap();
        let dagger = FinRel.dagger(&f).unwrap();
        assert_eq!(dagger, converse);
        assert!(FinRel.is_well_defined_morphism(&dagger));
        let (s, t) = (rng.below(9), rng.below(9));
        let small = random_relation(s, t, density, &mut rng);
        let other = random_relation(t, rng.below(9), density, &mut rng);
        assert_eq!(
            FinRel.tensor_product_on_morphisms(&small, &other).unwrap(),
            old_tensor_rel(&small, &other)
        );
    }
    for a in 0..5 {
        for b in 0..5 {
            assert_eq!(
                FinRel.morphisms(&a, &b, 1 << 16),
                old_listing(a, b, 1 << 16)
            );
        }
    }
    assert_eq!(
        FinRel.morphisms(&2, &9, 1 << 18),
        old_listing(2, 9, 1 << 18)
    );
    assert_eq!(
        FinRel.morphisms(&1, &16, 1 << 16),
        old_listing(1, 16, 1 << 16)
    );
    assert_eq!(
        FinRel.morphisms(&16, &1, 1 << 16),
        old_listing(16, 1, 1 << 16)
    );
    assert_eq!(FinRel.morphisms(&0, &100, 4), old_listing(0, 100, 4));
    assert_eq!(FinRel.morphisms(&100, &0, 4), old_listing(100, 0, 4));
    assert_eq!(
        FinRel.morphisms(&3, &3, 100),
        Err(Error::LimitExceeded { limit: 100 })
    );
}

// ----- the mate computed directly -----

fn check_mates<K: Field>(
    c: &FusionCategory<K>,
    rng: &mut Lcg,
    (most, rounds): (usize, usize),
    mut entry: impl FnMut(&mut Lcg) -> K::Element,
) {
    let r = c.rank();
    for _ in 0..rounds {
        let (x, y) = (random_object(r, rng, most), random_object(r, rng, most));
        let f = random_morphism(c, (&x, &y), rng, &mut entry);
        assert_eq!(
            c.dual_on_morphisms(&f),
            duality::left_dual_on_morphisms(c, &f)
        );
        let id = c.identity_morphism(&x);
        assert_eq!(
            c.dual_on_morphisms(&id),
            duality::left_dual_on_morphisms(c, &id)
        );
        let zero = c.zero_morphism(&x, &y).unwrap();
        assert_eq!(
            c.dual_on_morphisms(&zero),
            duality::left_dual_on_morphisms(c, &zero)
        );
    }
}

/// The direct mate of fusion categories (the transposed blocks, the block
/// of `a` moved to `a*`) agrees with the derived one, also where `a* ≠ a`.
#[test]
fn mates_match_the_derived_ones() {
    let mut rng = Lcg(8);
    let fib = examples::fibonacci().unwrap();
    for c in [
        fib.clone(),
        examples::ising().unwrap(),
        examples::semion().unwrap(),
        examples::toric_code().unwrap(),
        examples::cyclic_anyons(3, 2).unwrap(),
        examples::cyclic_anyons(4, 1).unwrap(),
        examples::pointed(4, 1).unwrap(),
        examples::pointed(5, 2).unwrap(),
    ] {
        let k = c.field().clone();
        let most = if c.rank() <= 3 { 3 } else { 2 };
        check_mates(&c, &mut rng, (most, 30), |r| random_element(&k, r, 3));
    }
    let ff = fib.deligne_product(&fib).unwrap();
    let k = ff.field().clone();
    check_mates(&ff, &mut rng, (1, 20), |r| random_element(&k, r, 3));
    let fib11 = fib.reduce(11, 3).unwrap();
    check_mates(&fib11, &mut rng, (3, 30), |r| (r.next_u64() % 11) as u32);
}

/// `ζ ↦ r` modulo `p`, as ea5adb1 computed it (every coefficient reduced
/// by an `i128` remainder).
fn old_reduction(f: PrimeField, powers: &[u32], a: &Num) -> Result<u32> {
    let p = i128::from(f.characteristic());
    let to_field = |x: i128| x.rem_euclid(p) as u32;
    let mut acc = 0u32;
    for (&c, &r) in a.0.iter().zip(powers) {
        acc = f.plus(&acc, &f.times(&to_field(c), &r)?)?;
    }
    f.divide(&acc, &to_field(a.1))
}

#[test]
fn reductions_match_the_first_version() {
    let mut rng = Lcg(17);
    for (n, p, root) in [
        (16, 17, 3),
        (5, 11, 3),
        (4, 5, 2),
        (3, 7, 2),
        (20, 41, 2),
        (1, 3, 1),
    ] {
        let k = Cyclotomic::new(n).unwrap();
        let f = PrimeField::new(p).unwrap();
        let reduction = k.reduction(f, root).unwrap();
        let powers: Vec<u32> = (0..k.degree() as i64)
            .map(|i| f.power(&root, i).unwrap())
            .collect();
        let mut xs = samples(&k, &mut rng, 80);
        xs.push(k.rational(1, i64::from(p)).unwrap());
        xs.push(k.rational(-5, 3 * i64::from(p)).unwrap());
        for x in &xs {
            assert_eq!(
                reduction.apply(x),
                old_reduction(f, &powers, &parts(x)),
                "{x:?}"
            );
        }
    }
}
