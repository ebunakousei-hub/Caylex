//! Fields of scalars for the linear categories of this crate (the fusion
//! categories of [`crate::fusion`]): the prime fields `F_p`
//! ([`PrimeField`]) and the cyclotomic fields `Q(ζ_n)` ([`Cyclotomic`]),
//! with exact arithmetic in both, and dense matrices over any of them
//! ([`DenseMatrix`]).
//!
//! **Cyclotomic numbers.** An element of `Q(ζ_n)` is written in the power
//! basis `1, ζ, …, ζ^{φ(n) − 1}` as `(c_0 + c_1 ζ + … ) / d` with integers
//! `c_i` and `d > 0`, `gcd(c_0, c_1, …, d) = 1` (and `d = 1` for zero).
//! The power basis is a basis of `Q(ζ_n)` over `Q`, so this form is unique
//! and two elements are equal iff their representations are. A product is
//! reduced modulo the cyclotomic polynomial `Φ_n`, the minimal polynomial
//! of `ζ_n`, monic with integer coefficients, so the reduction stays in the
//! integers. The integers are `i128`; an operation whose exact result does
//! not fit is [`Error::Overflow`], never a wrong answer.
//!
//! The inverse of `α ≠ 0` is `β / N(α)` with `β = Π_{k ≠ 1} σ_k(α)` over
//! the units `k` of `Z/n`, `σ_k: ζ ↦ ζ^k` the Galois automorphisms: the
//! norm `N(α) = α β = Π_k σ_k(α)` is fixed by the Galois group, hence a
//! rational number, and it is not zero as each `σ_k` is injective. The
//! result is checked, `α · α⁻¹ = 1`, before it is returned.
//!
//! Complex conjugation is `σ_{−1}` (under the embedding `ζ ↦ e^{2πi/n}`,
//! the conjugate of `ζ^j` is `ζ^{−j}`); it is the involution
//! [`Field::conjugate`] that the dagger of a fusion category uses. On `F_p`
//! the involution is the identity.
//!
//! **Reduction modulo a prime.** For a prime `p` and a primitive `n`-th
//! root of unity `r ∈ F_p`, `ζ ↦ r` is a ring homomorphism from `Z[ζ_n]`
//! onto `F_p`: `r^n = 1` gives `Π_{d | n} Φ_d(r) = 0`, and `Φ_d(r) ≠ 0` for
//! `d < n` since `Φ_d` divides `x^d − 1` and `r^d ≠ 1`; so `Φ_n(r) = 0`.
//! It extends to the numbers whose denominator is prime to `p`
//! ([`CyclotomicReduction`]). Polynomial identities with integer
//! coefficients (the pentagon and hexagon equations) are preserved by it;
//! inequalities (an invertible matrix, a nonzero dimension) need not be.
use crate::error::{Error, Result};
use crate::matrices::PrimeField;
use std::fmt::Debug;
use std::sync::Arc;

/// A field with exact arithmetic. The operations return [`Result`] since
/// the integers of an exact representation are bounded
/// ([`Error::Overflow`]); [`Field::invert`] of zero is
/// [`Error::NotInvertible`].
pub trait Field: Clone + Debug + PartialEq {
    type Element: Clone + Debug + PartialEq;
    fn zero(&self) -> Self::Element;
    fn one(&self) -> Self::Element;
    /// The image of an integer.
    fn integer(&self, n: i64) -> Self::Element;
    fn plus(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    fn negate(&self, a: &Self::Element) -> Result<Self::Element>;
    fn times(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    /// `a⁻¹`; [`Error::NotInvertible`] for `a = 0`.
    fn invert(&self, a: &Self::Element) -> Result<Self::Element>;
    fn is_zero(&self, a: &Self::Element) -> bool;
    /// Whether `a` is an element of this field in its normal form.
    fn is_well_defined_element(&self, a: &Self::Element) -> bool;
    /// A field automorphism of order at most 2: the identity on `F_p`,
    /// complex conjugation on `Q(ζ_n)`.
    fn conjugate(&self, a: &Self::Element) -> Result<Self::Element>;
    /// `0` for a field of characteristic zero.
    fn characteristic(&self) -> u32;

    fn minus(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.plus(a, &self.negate(b)?)
    }
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.times(a, &self.invert(b)?)
    }
    fn is_one(&self, a: &Self::Element) -> bool {
        *a == self.one()
    }
    /// `a^n` for any integer `n` (`a⁻¹` raised to `−n` for `n < 0`), by
    /// repeated squaring.
    fn power(&self, a: &Self::Element, n: i64) -> Result<Self::Element> {
        let mut base = if n < 0 { self.invert(a)? } else { a.clone() };
        let mut e = n.unsigned_abs();
        let mut acc = self.one();
        while e > 0 {
            if e & 1 == 1 {
                acc = self.times(&acc, &base)?;
            }
            e >>= 1;
            if e > 0 {
                base = self.times(&base, &base)?;
            }
        }
        Ok(acc)
    }
    /// `Σ terms`.
    fn sum<'a>(&self, terms: impl IntoIterator<Item = &'a Self::Element>) -> Result<Self::Element>
    where
        Self::Element: 'a,
    {
        terms
            .into_iter()
            .try_fold(self.zero(), |acc, x| self.plus(&acc, x))
    }
}

/// A finite field, whose elements can be listed (to list hom-sets of
/// linear categories over it).
pub trait FiniteField: Field {
    /// Every element, each once, in the same order at every call.
    fn elements(&self) -> Vec<Self::Element>;
}

impl Field for PrimeField {
    type Element = u32;
    fn zero(&self) -> u32 {
        0
    }
    fn one(&self) -> u32 {
        1
    }
    fn integer(&self, n: i64) -> u32 {
        self.reduce(n)
    }
    fn plus(&self, a: &u32, b: &u32) -> Result<u32> {
        Ok(self.add(*a, *b))
    }
    fn negate(&self, a: &u32) -> Result<u32> {
        Ok(self.neg(*a))
    }
    fn times(&self, a: &u32, b: &u32) -> Result<u32> {
        // Both below `p < 2^32`, so the product fits in `u64`.
        Ok((u64::from(*a) * u64::from(*b) % u64::from(self.characteristic())) as u32)
    }
    fn invert(&self, a: &u32) -> Result<u32> {
        if *a == 0 {
            return Err(Error::NotInvertible);
        }
        Ok(self.inv(*a))
    }
    fn is_zero(&self, a: &u32) -> bool {
        *a == 0
    }
    fn is_well_defined_element(&self, a: &u32) -> bool {
        *a < self.characteristic()
    }
    fn conjugate(&self, a: &u32) -> Result<u32> {
        Ok(*a)
    }
    fn characteristic(&self) -> u32 {
        PrimeField::characteristic(*self)
    }
}

impl FiniteField for PrimeField {
    /// `0, 1, …, p − 1`.
    fn elements(&self) -> Vec<u32> {
        (0..PrimeField::characteristic(*self)).collect()
    }
}

/// The largest order `n` of [`Cyclotomic`] (so that `n` and its powers in
/// index arithmetic stay far from overflow and `Φ_n` is computed quickly).
pub const MAX_CYCLOTOMIC_ORDER: u32 = 1 << 12;

/// The cyclotomic field `Q(ζ_n)`, exactly (see the module documentation).
#[derive(Clone, Debug)]
pub struct Cyclotomic {
    n: u32,
    /// `Φ_n`, monic, coefficients from the constant term up (`φ(n) + 1` of
    /// them).
    modulus: Arc<[i128]>,
    /// The units `k` of `Z/n` other than `1`, in increasing order.
    units: Arc<[u32]>,
}

impl PartialEq for Cyclotomic {
    fn eq(&self, other: &Self) -> bool {
        self.n == other.n
    }
}
impl Eq for Cyclotomic {}

/// An element of a cyclotomic field, `(Σ c_i ζ^i) / d` in lowest terms
/// with `d > 0` (see the module documentation); its field is implicit, as
/// for the entries of [`crate::Matrix`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CyclotomicNumber {
    numerator: Vec<i128>,
    denominator: i128,
}

impl CyclotomicNumber {
    /// The coefficients `c_i` of the numerator in the power basis.
    pub fn numerator(&self) -> &[i128] {
        &self.numerator
    }
    /// The denominator `d > 0`.
    pub fn denominator(&self) -> i128 {
        self.denominator
    }
    /// The rational number `c_0 / d` if this is rational (all other `c_i`
    /// zero).
    pub fn as_rational(&self) -> Option<(i128, i128)> {
        match self.numerator.split_first() {
            Some((&c, rest)) if rest.iter().all(|&x| x == 0) => Some((c, self.denominator)),
            None => Some((0, 1)),
            _ => None,
        }
    }
}

fn overflow() -> Error {
    Error::Overflow("cyclotomic number")
}
fn add_i(a: i128, b: i128) -> Result<i128> {
    a.checked_add(b).ok_or_else(overflow)
}
fn sub_i(a: i128, b: i128) -> Result<i128> {
    a.checked_sub(b).ok_or_else(overflow)
}
fn mul_i(a: i128, b: i128) -> Result<i128> {
    a.checked_mul(b).ok_or_else(overflow)
}
fn gcd_u(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn gcd_u64(a: u64, b: u64) -> u64 {
    gcd_u(a.into(), b.into()) as u64
}
/// The gcd of the absolute values of the entries (`0` for none or all zero).
fn content(values: &[i128]) -> u128 {
    values.iter().fold(0u128, |g, &x| {
        if g == 1 {
            1
        } else {
            gcd_u(g, x.unsigned_abs())
        }
    })
}
/// `x / g` for a divisor `g ≥ 1` of `|x|` given as `u128`.
fn div_exact(x: i128, g: u128) -> Result<i128> {
    if g == 1 {
        return Ok(x);
    }
    let g = i128::try_from(g).map_err(|_| overflow())?;
    Ok(x / g)
}

/// The quotient of `a` by a monic `b` (coefficients from the constant term
/// up), which must divide it.
fn exact_monic_division(a: &[i128], b: &[i128]) -> Result<Vec<i128>> {
    let (m, k) = (a.len(), b.len());
    debug_assert!(k >= 1 && b[k - 1] == 1 && m >= k);
    let mut rem = a.to_vec();
    let mut q = vec![0i128; m - k + 1];
    for i in (0..=m - k).rev() {
        let c = rem[i + k - 1];
        q[i] = c;
        if c != 0 {
            for j in 0..k {
                rem[i + j] = sub_i(rem[i + j], mul_i(c, b[j])?)?;
            }
        }
    }
    debug_assert!(rem.iter().all(|&x| x == 0));
    Ok(q)
}

/// `Φ_n`, from `x^n − 1 = Π_{d | n} Φ_d`, dividing by the `Φ_d` of the
/// proper divisors in increasing order.
fn cyclotomic_polynomial(n: u32) -> Result<Vec<i128>> {
    let divisors: Vec<u32> = (1..=n).filter(|d| n % d == 0).collect();
    let mut phis: Vec<(u32, Vec<i128>)> = Vec::with_capacity(divisors.len());
    for &d in &divisors {
        let mut p = vec![0i128; d as usize + 1];
        p[0] = -1;
        p[d as usize] = 1;
        for (e, phi) in &phis {
            if d % e == 0 {
                p = exact_monic_division(&p, phi)?;
            }
        }
        phis.push((d, p));
    }
    Ok(phis.pop().map(|(_, p)| p).unwrap_or_default())
}

impl Cyclotomic {
    /// `Q(ζ_n)` for `1 ≤ n ≤` [`MAX_CYCLOTOMIC_ORDER`]
    /// ([`Error::OutOfRange`] otherwise). `Q(ζ_1) = Q(ζ_2) = Q`.
    pub fn new(n: u32) -> Result<Self> {
        if n == 0 || n > MAX_CYCLOTOMIC_ORDER {
            return Err(Error::OutOfRange {
                what: "order of a cyclotomic field",
                index: n as usize,
            });
        }
        let units = (2..n)
            .filter(|&k| gcd_u64(k.into(), n.into()) == 1)
            .collect();
        Ok(Self {
            n,
            modulus: cyclotomic_polynomial(n)?.into(),
            units,
        })
    }
    /// `n`.
    pub fn order(&self) -> u32 {
        self.n
    }
    /// `φ(n) = [Q(ζ_n) : Q]`.
    pub fn degree(&self) -> usize {
        self.modulus.len() - 1
    }
    /// The coefficients of `Φ_n`, from the constant term up.
    pub fn modulus(&self) -> &[i128] {
        &self.modulus
    }

    /// The element of the numerator `num` (of length at most `φ(n)`, in
    /// the power basis) over `den ≠ 0`, in lowest terms.
    fn normalize(&self, mut num: Vec<i128>, mut den: i128) -> Result<CyclotomicNumber> {
        if den == 0 {
            return Err(Error::NotInvertible);
        }
        num.resize(self.degree(), 0);
        if num.iter().all(|&x| x == 0) {
            return Ok(CyclotomicNumber {
                numerator: num,
                denominator: 1,
            });
        }
        if den < 0 {
            den = den.checked_neg().ok_or_else(overflow)?;
            for x in &mut num {
                *x = x.checked_neg().ok_or_else(overflow)?;
            }
        }
        let g = gcd_u(content(&num), den.unsigned_abs());
        for x in &mut num {
            *x = div_exact(*x, g)?;
        }
        Ok(CyclotomicNumber {
            numerator: num,
            denominator: div_exact(den, g)?,
        })
    }

    /// `c` reduced modulo `Φ_n` (any length), as a numerator of length
    /// `φ(n)`.
    fn reduce(&self, mut c: Vec<i128>) -> Result<Vec<i128>> {
        let d = self.degree();
        let phi = &self.modulus;
        for i in (d..c.len()).rev() {
            let q = c[i];
            if q != 0 {
                for j in 0..d {
                    c[i - d + j] = sub_i(c[i - d + j], mul_i(q, phi[j])?)?;
                }
                c[i] = 0;
            }
        }
        c.truncate(d);
        Ok(c)
    }

    /// `ζ^k` for any integer `k` (`x^{k mod n}` reduced modulo `Φ_n`).
    pub fn zeta(&self, k: i64) -> Result<CyclotomicNumber> {
        let n = i64::from(self.n);
        let k = k.rem_euclid(n) as usize;
        let mut c = vec![0i128; (k + 1).max(self.degree())];
        c[k] = 1;
        Ok(CyclotomicNumber {
            numerator: self.reduce(c)?,
            denominator: 1,
        })
    }
    /// The rational number `num / den` ([`Error::NotInvertible`] for `den =
    /// 0`).
    pub fn rational(&self, num: i64, den: i64) -> Result<CyclotomicNumber> {
        let mut c = vec![0i128; self.degree()];
        c[0] = num.into();
        self.normalize(c, den.into())
    }
    /// `(Σ coefficients[i] ζ^i) / den`, for any number of coefficients.
    pub fn from_powers(&self, coefficients: &[i64], den: i64) -> Result<CyclotomicNumber> {
        let n = self.n as usize;
        let mut c = vec![0i128; n.max(self.degree())];
        for (i, &x) in coefficients.iter().enumerate() {
            c[i % n] = add_i(c[i % n], x.into())?;
        }
        let c = self.reduce(c)?;
        self.normalize(c, den.into())
    }

    /// The Galois automorphism `σ_k: ζ ↦ ζ^k` applied to `a`, for `k` prime
    /// to `n` ([`Error::NotInvertible`] otherwise, as `σ_k` is then not an
    /// automorphism).
    pub fn galois(&self, a: &CyclotomicNumber, k: i64) -> Result<CyclotomicNumber> {
        let n = u64::from(self.n);
        let k = k.rem_euclid(n as i64) as u64;
        if gcd_u64(k, n) != 1 && n > 1 {
            return Err(Error::NotInvertible);
        }
        let mut c = vec![0i128; (n as usize).max(self.degree())];
        for (i, &x) in a.numerator.iter().enumerate() {
            let at = ((i as u64 * k) % n) as usize;
            c[at] = add_i(c[at], x)?;
        }
        let c = self.reduce(c)?;
        self.normalize(c, a.denominator)
    }

    /// The value at `ζ = e^{2πi/n}`, as `(re, im)` in floating point (an
    /// approximation, for display; every decision of this crate is exact).
    pub fn to_complex(&self, a: &CyclotomicNumber) -> (f64, f64) {
        let n = f64::from(self.n);
        let (mut re, mut im) = (0.0, 0.0);
        for (i, &c) in a.numerator.iter().enumerate() {
            let t = std::f64::consts::TAU * i as f64 / n;
            re += c as f64 * t.cos();
            im += c as f64 * t.sin();
        }
        let d = a.denominator as f64;
        (re / d, im / d)
    }

    /// `(k, m)` with `a = e^{2πi k / m}`, `0 ≤ k < m`, `gcd(k, m) = 1`, if
    /// `a` is a root of unity. The roots of unity of `Q(ζ_n)` are the `±ζ^j`
    /// (those of order dividing `lcm(2, n)`), each tried exactly.
    pub fn as_root_of_unity(&self, a: &CyclotomicNumber) -> Option<(u64, u64)> {
        let n = u64::from(self.n);
        let reduced = |k: u64, m: u64| {
            let g = gcd_u64(k, m);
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

    /// The image of `a` under `Q(ζ_n) → Q(ζ_m)`, `ζ_n ↦ ζ_m^{m/n}`, for a
    /// multiple `m` of `n` ([`Error::NotWellDefined`] otherwise, or if `a`
    /// has not the `φ(n)` coefficients of an element of this field).
    pub fn embed(&self, a: &CyclotomicNumber, target: &Cyclotomic) -> Result<CyclotomicNumber> {
        if target.n % self.n != 0 {
            return Err(Error::NotWellDefined(
                "embedding of cyclotomic fields (the order does not divide)",
            ));
        }
        if a.numerator.len() != self.degree() {
            return Err(Error::NotWellDefined(
                "embedding of cyclotomic fields (not an element of the source)",
            ));
        }
        let step = (target.n / self.n) as usize;
        let mut c = vec![0i128; (target.n as usize).max(target.degree())];
        for (i, &x) in a.numerator.iter().enumerate() {
            c[i * step] = x;
        }
        let c = target.reduce(c)?;
        target.normalize(c, a.denominator)
    }

    /// The reduction `ζ ↦ root` onto `F_p` (see the module documentation):
    /// [`Error::NotWellDefined`] unless `root` is a primitive `n`-th root
    /// of unity mod `p`.
    pub fn reduction(&self, field: PrimeField, root: u32) -> Result<CyclotomicReduction> {
        let p = PrimeField::characteristic(field);
        let n = u64::from(self.n);
        let pow = |e: u64| field.power(&root, e as i64);
        if root >= p || pow(n)? != 1 {
            return Err(Error::NotWellDefined(
                "reduction of a cyclotomic field (not an n-th root of unity mod p)",
            ));
        }
        let mut m = n;
        let mut q = 2;
        while m > 1 {
            if m % q == 0 {
                if pow(n / q)? == 1 {
                    return Err(Error::NotWellDefined(
                        "reduction of a cyclotomic field (not a primitive n-th root of unity)",
                    ));
                }
                while m % q == 0 {
                    m /= q;
                }
            }
            q += 1;
        }
        let mut powers = Vec::with_capacity(self.degree());
        let mut x = 1u32;
        for _ in 0..self.degree() {
            powers.push(x);
            x = field.times(&x, &root)?;
        }
        Ok(CyclotomicReduction {
            source: self.clone(),
            field,
            powers,
        })
    }

    /// Whether `a` is real (fixed by complex conjugation).
    pub fn is_real(&self, a: &CyclotomicNumber) -> Result<bool> {
        Ok(self.conjugate(a)? == *a)
    }
}

impl Field for Cyclotomic {
    type Element = CyclotomicNumber;
    fn zero(&self) -> CyclotomicNumber {
        CyclotomicNumber {
            numerator: vec![0; self.degree()],
            denominator: 1,
        }
    }
    fn one(&self) -> CyclotomicNumber {
        self.integer(1)
    }
    fn integer(&self, n: i64) -> CyclotomicNumber {
        let mut numerator = vec![0i128; self.degree()];
        numerator[0] = n.into();
        CyclotomicNumber {
            numerator,
            denominator: 1,
        }
    }
    fn plus(&self, a: &CyclotomicNumber, b: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        if a.denominator == b.denominator {
            let num = a
                .numerator
                .iter()
                .zip(&b.numerator)
                .map(|(&x, &y)| add_i(x, y))
                .collect::<Result<Vec<_>>>()?;
            return self.normalize(num, a.denominator);
        }
        let g = gcd_u(a.denominator.unsigned_abs(), b.denominator.unsigned_abs());
        let (fa, fb) = (div_exact(b.denominator, g)?, div_exact(a.denominator, g)?);
        let den = mul_i(a.denominator, fa)?;
        let num = a
            .numerator
            .iter()
            .zip(&b.numerator)
            .map(|(&x, &y)| add_i(mul_i(x, fa)?, mul_i(y, fb)?))
            .collect::<Result<Vec<_>>>()?;
        self.normalize(num, den)
    }
    fn negate(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        let numerator = a
            .numerator
            .iter()
            .map(|x| x.checked_neg().ok_or_else(overflow))
            .collect::<Result<Vec<_>>>()?;
        Ok(CyclotomicNumber {
            numerator,
            denominator: a.denominator,
        })
    }
    /// The product of the numerators reduced mod `Φ_n`, after cancelling
    /// each numerator's content against the other denominator.
    fn times(&self, a: &CyclotomicNumber, b: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        if self.is_zero(a) || self.is_zero(b) {
            return Ok(self.zero());
        }
        let ga = gcd_u(content(&a.numerator), b.denominator.unsigned_abs());
        let gb = gcd_u(content(&b.numerator), a.denominator.unsigned_abs());
        let d = self.degree();
        let mut c = vec![0i128; 2 * d - 1];
        for (i, &x) in a.numerator.iter().enumerate() {
            if x == 0 {
                continue;
            }
            let x = div_exact(x, ga)?;
            for (j, &y) in b.numerator.iter().enumerate() {
                if y != 0 {
                    c[i + j] = add_i(c[i + j], mul_i(x, div_exact(y, gb)?)?)?;
                }
            }
        }
        let den = mul_i(div_exact(a.denominator, gb)?, div_exact(b.denominator, ga)?)?;
        let c = self.reduce(c)?;
        self.normalize(c, den)
    }
    /// `β / N(α)` with `β` the product of the other Galois conjugates (see
    /// the module documentation), checked.
    fn invert(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        if self.is_zero(a) {
            return Err(Error::NotInvertible);
        }
        if let Some((num, den)) = a.as_rational() {
            let mut c = vec![0i128; self.degree()];
            c[0] = den;
            return self.normalize(c, num);
        }
        let mut beta = self.one();
        for &k in self.units.iter() {
            beta = self.times(&beta, &self.galois(a, k.into())?)?;
        }
        let norm = self.times(a, &beta)?;
        let (num, den) = norm.as_rational().ok_or(Error::UniversalPropertyFails(
            "the norm of a cyclotomic number is not rational",
        ))?;
        let mut scale = vec![0i128; self.degree()];
        scale[0] = den;
        let inverse = self.times(&beta, &self.normalize(scale, num)?)?;
        if !self.is_one(&self.times(a, &inverse)?) {
            return Err(Error::UniversalPropertyFails(
                "a cyclotomic inverse does not multiply to 1",
            ));
        }
        Ok(inverse)
    }
    fn is_zero(&self, a: &CyclotomicNumber) -> bool {
        a.numerator.iter().all(|&x| x == 0)
    }
    fn is_well_defined_element(&self, a: &CyclotomicNumber) -> bool {
        a.numerator.len() == self.degree()
            && a.denominator > 0
            && if self.is_zero(a) {
                a.denominator == 1
            } else {
                gcd_u(content(&a.numerator), a.denominator.unsigned_abs()) == 1
            }
    }
    fn conjugate(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        self.galois(a, -1)
    }
    fn characteristic(&self) -> u32 {
        0
    }
}

/// The reduction of a cyclotomic field modulo a prime, `ζ ↦ r` for a
/// primitive `n`-th root of unity `r` mod `p` ([`Cyclotomic::reduction`]).
#[derive(Clone, Debug)]
pub struct CyclotomicReduction {
    source: Cyclotomic,
    field: PrimeField,
    /// `r^i` for `i < φ(n)`.
    powers: Vec<u32>,
}

impl CyclotomicReduction {
    pub fn source(&self) -> &Cyclotomic {
        &self.source
    }
    pub fn target(&self) -> PrimeField {
        self.field
    }
    /// The image of `a`; [`Error::NotInvertible`] if `p` divides the
    /// denominator `d` of its representation, and [`Error::NotWellDefined`]
    /// if `a` has not the `φ(n)` coefficients of an element of the source.
    ///
    /// The refusal for `p | d` is conservative: `a` may still lie in the
    /// local ring of the prime `𝔭 = (p, ζ − r)`, the kernel of `ζ ↦ r`, and
    /// so have an image. For `n = 3`, `p = 7`, `r = 2`: `(ζ − 2) / 7 = 1 /
    /// (ζ² − 2)` (as `(ζ − 2)(ζ² − 2) = 7`) would map to `1 / 2 = 4`, but its
    /// denominator is `7`. The map is a ring homomorphism on the elements it
    /// accepts (they form the subring `Z[ζ]` localized at the integers prime
    /// to `p`), so an accepted value is never wrong.
    pub fn apply(&self, a: &CyclotomicNumber) -> Result<u32> {
        if a.numerator.len() != self.powers.len() {
            return Err(Error::NotWellDefined(
                "reduction of a cyclotomic number (not an element of the source)",
            ));
        }
        let f = self.field;
        let p = i128::from(PrimeField::characteristic(f));
        let to_field = |x: i128| x.rem_euclid(p) as u32;
        let mut acc = 0u32;
        for (&c, &r) in a.numerator.iter().zip(&self.powers) {
            acc = f.plus(&acc, &f.times(&to_field(c), &r)?)?;
        }
        f.divide(&acc, &to_field(a.denominator))
    }
}

/// A dense matrix over a field, row-major, with rows as vectors and
/// matrices acting on the right as for [`crate::Matrix`]: `x ↦ x · A`, so
/// that `f ; g` is the product `A · B`.
#[derive(Clone, Debug, PartialEq)]
pub struct DenseMatrix<E> {
    rows: usize,
    cols: usize,
    entries: Vec<E>,
}

impl<E: Clone + PartialEq> DenseMatrix<E> {
    /// The `rows × cols` matrix with these entries, row after row
    /// ([`Error::WrongLength`] for the wrong number).
    pub fn new(rows: usize, cols: usize, entries: Vec<E>) -> Result<Self> {
        let len = rows.checked_mul(cols).ok_or(Error::TooLarge)?;
        if entries.len() != len {
            return Err(Error::WrongLength {
                what: "matrix entries",
                expected: len,
                actual: entries.len(),
            });
        }
        Ok(Self {
            rows,
            cols,
            entries,
        })
    }
    pub fn zero<K: Field<Element = E>>(field: &K, rows: usize, cols: usize) -> Result<Self> {
        let len = rows.checked_mul(cols).ok_or(Error::TooLarge)?;
        Ok(Self {
            rows,
            cols,
            entries: vec![field.zero(); len],
        })
    }
    pub fn identity<K: Field<Element = E>>(field: &K, n: usize) -> Result<Self> {
        let mut m = Self::zero(field, n, n)?;
        for i in 0..n {
            m.entries[i * n + i] = field.one();
        }
        Ok(m)
    }
    /// The `n × n` diagonal matrix with these entries.
    pub fn diagonal<K: Field<Element = E>>(field: &K, diagonal: &[E]) -> Result<Self> {
        let n = diagonal.len();
        let mut m = Self::zero(field, n, n)?;
        for (i, x) in diagonal.iter().enumerate() {
            m.entries[i * n + i] = x.clone();
        }
        Ok(m)
    }
    pub fn rows(&self) -> usize {
        self.rows
    }
    pub fn cols(&self) -> usize {
        self.cols
    }
    pub fn entries(&self) -> &[E] {
        &self.entries
    }
    pub fn entry(&self, i: usize, j: usize) -> &E {
        &self.entries[i * self.cols + j]
    }
    pub(crate) fn entry_mut(&mut self, i: usize, j: usize) -> &mut E {
        &mut self.entries[i * self.cols + j]
    }
    pub fn row(&self, i: usize) -> &[E] {
        &self.entries[i * self.cols..(i + 1) * self.cols]
    }
    pub fn transpose(&self) -> Self {
        let mut entries = Vec::with_capacity(self.entries.len());
        for j in 0..self.cols {
            for i in 0..self.rows {
                entries.push(self.entry(i, j).clone());
            }
        }
        Self {
            rows: self.cols,
            cols: self.rows,
            entries,
        }
    }
    /// The conjugate transpose (with [`Field::conjugate`]).
    pub fn adjoint<K: Field<Element = E>>(&self, field: &K) -> Result<Self> {
        let mut entries = Vec::with_capacity(self.entries.len());
        for j in 0..self.cols {
            for i in 0..self.rows {
                entries.push(field.conjugate(self.entry(i, j))?);
            }
        }
        Ok(Self {
            rows: self.cols,
            cols: self.rows,
            entries,
        })
    }
    /// `A · B` ([`Error::NotComposable`] unless `A.cols = B.rows`).
    pub fn product<K: Field<Element = E>>(&self, field: &K, other: &Self) -> Result<Self> {
        if self.cols != other.rows {
            return Err(Error::NotComposable);
        }
        let mut out = Self::zero(field, self.rows, other.cols)?;
        for i in 0..self.rows {
            for (l, x) in self.row(i).iter().enumerate() {
                if field.is_zero(x) {
                    continue;
                }
                for (j, y) in other.row(l).iter().enumerate() {
                    if field.is_zero(y) {
                        continue;
                    }
                    let at = &mut out.entries[i * other.cols + j];
                    *at = field.plus(at, &field.times(x, y)?)?;
                }
            }
        }
        Ok(out)
    }
    /// `A + B` ([`Error::NotParallel`] unless of the same shape).
    pub fn sum<K: Field<Element = E>>(&self, field: &K, other: &Self) -> Result<Self> {
        if (self.rows, self.cols) != (other.rows, other.cols) {
            return Err(Error::NotParallel);
        }
        let entries = self
            .entries
            .iter()
            .zip(&other.entries)
            .map(|(x, y)| field.plus(x, y))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self { entries, ..*self })
    }
    /// `c · A`.
    pub fn scale<K: Field<Element = E>>(&self, field: &K, c: &E) -> Result<Self> {
        let entries = self
            .entries
            .iter()
            .map(|x| field.times(c, x))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self { entries, ..*self })
    }
    /// The Kronecker product: entry `(i r' + k, j c' + l)` is `A[i][j] ·
    /// B[k][l]`, as for [`crate::MatrixCategory::kronecker`].
    pub fn kronecker<K: Field<Element = E>>(&self, field: &K, other: &Self) -> Result<Self> {
        let rows = self.rows.checked_mul(other.rows).ok_or(Error::TooLarge)?;
        let cols = self.cols.checked_mul(other.cols).ok_or(Error::TooLarge)?;
        let mut out = Self::zero(field, rows, cols)?;
        for i in 0..self.rows {
            for j in 0..self.cols {
                let x = self.entry(i, j);
                if field.is_zero(x) {
                    continue;
                }
                for k in 0..other.rows {
                    for l in 0..other.cols {
                        *out.entry_mut(i * other.rows + k, j * other.cols + l) =
                            field.times(x, other.entry(k, l))?;
                    }
                }
            }
        }
        Ok(out)
    }
    /// The reduced row echelon form and its pivot columns, by Gauss–Jordan
    /// elimination.
    fn rref<K: Field<Element = E>>(&self, field: &K) -> Result<(Self, Vec<usize>)> {
        let mut m = self.clone();
        let mut pivots = Vec::new();
        let mut r = 0;
        for col in 0..m.cols {
            let Some(found) = (r..m.rows).find(|&i| !field.is_zero(m.entry(i, col))) else {
                continue;
            };
            for j in 0..m.cols {
                m.entries.swap(r * m.cols + j, found * m.cols + j);
            }
            let inv = field.invert(m.entry(r, col))?;
            for j in 0..m.cols {
                let x = field.times(&inv, m.entry(r, j))?;
                *m.entry_mut(r, j) = x;
            }
            for i in 0..m.rows {
                if i == r || field.is_zero(m.entry(i, col)) {
                    continue;
                }
                let factor = m.entry(i, col).clone();
                for j in 0..m.cols {
                    let x = field.minus(m.entry(i, j), &field.times(&factor, m.entry(r, j))?)?;
                    *m.entry_mut(i, j) = x;
                }
            }
            pivots.push(col);
            r += 1;
            if r == m.rows {
                break;
            }
        }
        Ok((m, pivots))
    }
    /// The rank.
    pub fn rank<K: Field<Element = E>>(&self, field: &K) -> Result<usize> {
        Ok(self.rref(field)?.1.len())
    }
    /// The inverse of a square matrix ([`Error::NotInvertible`] if
    /// singular, [`Error::NotParallel`] if not square), by elimination on
    /// `[A | I]`, checked: `A · A⁻¹ = I`.
    pub fn inverse<K: Field<Element = E>>(&self, field: &K) -> Result<Self> {
        let n = self.rows;
        if self.cols != n {
            return Err(Error::NotParallel);
        }
        if n == 0 {
            return Ok(self.clone());
        }
        let mut wide = Self::zero(field, n, 2 * n)?;
        for i in 0..n {
            for j in 0..n {
                *wide.entry_mut(i, j) = self.entry(i, j).clone();
            }
            *wide.entry_mut(i, n + i) = field.one();
        }
        let (reduced, pivots) = wide.rref(field)?;
        if pivots.len() < n || pivots[n - 1] != n - 1 {
            return Err(Error::NotInvertible);
        }
        let mut inv = Self::zero(field, n, n)?;
        for i in 0..n {
            for j in 0..n {
                *inv.entry_mut(i, j) = reduced.entry(i, n + j).clone();
            }
        }
        if self.product(field, &inv)? != Self::identity(field, n)? {
            return Err(Error::UniversalPropertyFails(
                "a matrix inverse does not multiply to I",
            ));
        }
        Ok(inv)
    }
    /// The image of every entry under `map` (a field homomorphism, say).
    pub fn map<F>(&self, map: impl Fn(&E) -> Result<F>) -> Result<DenseMatrix<F>> {
        Ok(DenseMatrix {
            rows: self.rows,
            cols: self.cols,
            entries: self.entries.iter().map(map).collect::<Result<Vec<_>>>()?,
        })
    }
}
