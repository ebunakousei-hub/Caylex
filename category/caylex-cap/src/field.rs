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

/// The numerator of zero, shared by every field: a field of order `n` has
/// degree `φ(n) ≤ n ≤` [`MAX_CYCLOTOMIC_ORDER`], so a prefix of this is
/// its `[0; φ(n)]` ([`CyclotomicNumber::numerator`]).
static ZEROS: [i128; MAX_CYCLOTOMIC_ORDER as usize] = [0; MAX_CYCLOTOMIC_ORDER as usize];

/// The cyclotomic field `Q(ζ_n)`, exactly (see the module documentation).
#[derive(Clone)]
pub struct Cyclotomic {
    n: u32,
    /// `Φ_n`, monic, coefficients from the constant term up (`φ(n) + 1` of
    /// them).
    modulus: Arc<[i128]>,
    /// The units `k` of `Z/n` other than `1`, in increasing order.
    units: Arc<[u32]>,
    /// The nonzero coefficients `(j, Φ_j)` of `Φ_n` below the leading one,
    /// for the reduction modulo `Φ_n`.
    terms: Arc<[(usize, i128)]>,
    /// A polycyclic generating sequence of the units of `Z/n`: the pairs
    /// `(g_i, m_i)` with `m_i ≥ 2` the order of `g_i` modulo the subgroup
    /// `U_{i−1}` generated by `g_1, …, g_{i−1}`, so that every unit is
    /// `g_1^{e_1} ⋯ g_r^{e_r}` with `0 ≤ e_i < m_i`, uniquely (for the
    /// inverse, [`Cyclotomic::invert`]).
    chain: Arc<[(u32, u32)]>,
}

/// As the derived form of the fields `n`, `modulus` and `units` (the other
/// fields are computed from `n`).
impl Debug for Cyclotomic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Cyclotomic")
            .field("n", &self.n)
            .field("modulus", &self.modulus)
            .field("units", &self.units)
            .finish()
    }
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
///
/// **Storage.** Zero is stored as the degree alone, without an allocation
/// (the matrices of the fusion categories are mostly zero); a nonzero
/// element as one allocation of the `φ(n)` coefficients followed by the
/// denominator. Each element has one representation, so the derived
/// equality and hash are those of the field.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct CyclotomicNumber {
    repr: Repr,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    /// Zero, in a field of this degree: numerator `[0; degree]`,
    /// denominator `1`.
    Zero(u32),
    /// `c_0, …, c_{φ(n)−1}, d`, with some `c_i ≠ 0`.
    Nonzero(Box<[i128]>),
}

/// As the derived form of a numerator and a denominator.
impl Debug for CyclotomicNumber {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CyclotomicNumber")
            .field("numerator", &self.numerator())
            .field("denominator", &self.denominator())
            .finish()
    }
}

impl CyclotomicNumber {
    /// The coefficients `c_i` of the numerator in the power basis.
    pub fn numerator(&self) -> &[i128] {
        match &self.repr {
            Repr::Zero(degree) => &ZEROS[..*degree as usize],
            Repr::Nonzero(s) => &s[..s.len() - 1],
        }
    }
    /// The denominator `d > 0`.
    pub fn denominator(&self) -> i128 {
        match &self.repr {
            Repr::Zero(_) => 1,
            Repr::Nonzero(s) => s[s.len() - 1],
        }
    }
    /// The rational number `c_0 / d` if this is rational (all other `c_i`
    /// zero).
    pub fn as_rational(&self) -> Option<(i128, i128)> {
        match self.numerator().split_first() {
            Some((&c, rest)) if rest.iter().all(|&x| x == 0) => Some((c, self.denominator())),
            None => Some((0, 1)),
            _ => None,
        }
    }
    fn zero(degree: usize) -> Self {
        Self {
            repr: Repr::Zero(degree as u32),
        }
    }
    /// The numerator and denominator of a nonzero element.
    fn parts(&self) -> Option<(&[i128], i128)> {
        match &self.repr {
            Repr::Zero(_) => None,
            Repr::Nonzero(s) => Some((&s[..s.len() - 1], s[s.len() - 1])),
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
/// The gcd, by Euclid's algorithm until both fit in `u64`, then by the
/// binary algorithm (no 128-bit divisions in the common case).
fn gcd_u(mut a: u128, mut b: u128) -> u128 {
    loop {
        if let (Ok(x), Ok(y)) = (u64::try_from(a), u64::try_from(b)) {
            return gcd_u64(x, y).into();
        }
        if b == 0 {
            return a;
        }
        (a, b) = (b, a % b);
    }
}
/// Stein's binary gcd.
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}
/// `gcd(start, |v_0|, |v_1|, …)`, stopping at `1`; with `start` the
/// denominator this is `gcd(content(v), d)`, the same number computed with
/// fewer steps (none at all for `d = 1`).
fn gcd_with(start: u128, values: &[i128]) -> u128 {
    let mut g = start;
    for &x in values {
        if g == 1 {
            break;
        }
        g = gcd_u(g, x.unsigned_abs());
    }
    g
}
/// `x / g` for a divisor `g ≥ 1` of `|x|` given as `u128`.
fn div_exact(x: i128, g: u128) -> Result<i128> {
    if g == 1 {
        return Ok(x);
    }
    let g = i128::try_from(g).map_err(|_| overflow())?;
    Ok(x / g)
}
/// `max |x|` over the values.
fn max_abs(values: &[i128]) -> u128 {
    values.iter().map(|x| x.unsigned_abs()).max().unwrap_or(0)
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

/// A polycyclic generating sequence of the units of `Z/n` (see
/// [`Cyclotomic`]): each `g_i` is the least unit outside `U_{i−1}`, and
/// `U_i = U_{i−1} ⟨g_i⟩` has `|U_{i−1}| m_i` elements, the products `h g_i^e`
/// with `h ∈ U_{i−1}` and `e < m_i`, all distinct (`m_i` is the order of
/// `g_i U_{i−1}` in the quotient).
fn units_chain(n: u32, units: &[u32]) -> Vec<(u32, u32)> {
    let n64 = u64::from(n);
    let mut member = vec![false; n as usize + 1];
    let mut group = vec![1 % n];
    member[(1 % n) as usize] = true;
    let mut chain = Vec::new();
    for &g in units {
        if member[g as usize] {
            continue;
        }
        let (mut m, mut p) = (1u32, g);
        while !member[p as usize] {
            p = (u64::from(p) * u64::from(g) % n64) as u32;
            m += 1;
        }
        let mut next = Vec::with_capacity(group.len() * m as usize);
        let mut power = 1u64;
        for _ in 0..m {
            next.extend(group.iter().map(|&h| (u64::from(h) * power % n64) as u32));
            power = power * u64::from(g) % n64;
        }
        for &x in &next {
            member[x as usize] = true;
        }
        group = next;
        chain.push((g, m));
    }
    chain
}

/// `items.map(f)` collected, failing at the first error, into a vector
/// allocated once (`collect` into a `Result` does not know the length and
/// grows the vector).
pub(crate) fn try_map<T, U>(
    items: impl ExactSizeIterator<Item = T>,
    mut f: impl FnMut(T) -> Result<U>,
) -> Result<Vec<U>> {
    let mut out = Vec::with_capacity(items.len());
    for x in items {
        out.push(f(x)?);
    }
    Ok(out)
}

/// Runs `f` on a zeroed scratch buffer of `len` integers, on the stack when
/// it is short.
fn with_scratch<R>(len: usize, f: impl FnOnce(&mut [i128]) -> R) -> R {
    if len <= 8 {
        f(&mut [0i128; 8][..len])
    } else if len <= 16 {
        f(&mut [0i128; 16][..len])
    } else if len <= 32 {
        f(&mut [0i128; 32][..len])
    } else if len <= 64 {
        f(&mut [0i128; 64][..len])
    } else if len <= 128 {
        f(&mut [0i128; 128][..len])
    } else {
        f(&mut vec![0i128; len])
    }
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
        let units: Vec<u32> = (2..n)
            .filter(|&k| gcd_u64(k.into(), n.into()) == 1)
            .collect();
        let modulus = cyclotomic_polynomial(n)?;
        let d = modulus.len() - 1;
        let terms: Vec<(usize, i128)> = modulus[..d]
            .iter()
            .enumerate()
            .filter(|&(_, &x)| x != 0)
            .map(|(j, &x)| (j, x))
            .collect();
        Ok(Self {
            n,
            chain: units_chain(n, &units).into(),
            modulus: modulus.into(),
            units: units.into(),
            terms: terms.into(),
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

    /// The element of the numerator `num` (of length `φ(n)`, in the power
    /// basis) over `den ≠ 0`, in lowest terms: zero if `num` is, else the
    /// sign moved to the numerator and `gcd(content(num), |den|)` divided
    /// out.
    fn finish(&self, num: &[i128], den: i128) -> Result<CyclotomicNumber> {
        if den != 0 && num.iter().all(|&x| x == 0) {
            return Ok(self.zero());
        }
        let mut s = Vec::with_capacity(num.len() + 1);
        s.extend_from_slice(num);
        self.finish_owned(s, den)
    }

    /// [`Cyclotomic::finish`] on a numerator already in its own vector
    /// (of length `φ(n)`), which becomes the storage of the element.
    fn finish_owned(&self, mut num: Vec<i128>, mut den: i128) -> Result<CyclotomicNumber> {
        debug_assert_eq!(num.len(), self.degree());
        if den == 0 {
            return Err(Error::NotInvertible);
        }
        if num.iter().all(|&x| x == 0) {
            return Ok(self.zero());
        }
        if den < 0 {
            den = den.checked_neg().ok_or_else(overflow)?;
            for x in num.iter_mut() {
                *x = x.checked_neg().ok_or_else(overflow)?;
            }
        }
        let g = gcd_with(den.unsigned_abs(), &num);
        if g != 1 {
            for x in num.iter_mut() {
                *x = div_exact(*x, g)?;
            }
        }
        num.push(div_exact(den, g)?);
        Ok(CyclotomicNumber {
            repr: Repr::Nonzero(num.into_boxed_slice()),
        })
    }

    /// The element of the numerator `num` (of length at most `φ(n)`, in
    /// the power basis) over `den ≠ 0`, in lowest terms.
    fn normalize(&self, mut num: Vec<i128>, den: i128) -> Result<CyclotomicNumber> {
        num.resize(self.degree(), 0);
        num.reserve_exact(1);
        self.finish_owned(num, den)
    }

    /// `c` reduced modulo `Φ_n` in place (any length at least `φ(n)`): the
    /// remainder is left in `c[..φ(n)]` and the rest is zeroed. The top
    /// coefficient `q` of `x^i` is taken off as `q x^{i − φ(n)} Φ_n`, the
    /// coefficients from the top down, with the same checked operations
    /// as `c[i − φ(n) + j] − q Φ_j` for every `j` (a zero `Φ_j` changes
    /// nothing; `q · 1 = q` and `q · (−1) = −q` overflow only for `q =
    /// i128::MIN` and `−1`).
    fn reduce_in_place(&self, c: &mut [i128]) -> Result<()> {
        let d = self.degree();
        for i in (d..c.len()).rev() {
            let q = c[i];
            if q == 0 {
                continue;
            }
            let base = i - d;
            for &(j, phi) in self.terms.iter() {
                let at = &mut c[base + j];
                *at = match phi {
                    1 => sub_i(*at, q)?,
                    -1 if q == i128::MIN => return Err(overflow()),
                    -1 => add_i(*at, q)?,
                    _ => sub_i(*at, mul_i(q, phi)?)?,
                };
            }
            c[i] = 0;
        }
        Ok(())
    }

    /// `c` reduced modulo `Φ_n` (any length), as a numerator of length
    /// `φ(n)`.
    fn reduce(&self, mut c: Vec<i128>) -> Result<Vec<i128>> {
        let d = self.degree();
        if c.len() < d {
            c.resize(d, 0);
        }
        self.reduce_in_place(&mut c)?;
        c.truncate(d);
        Ok(c)
    }

    /// `out[i + j] += a_i b_j` over the nonzero coefficients, `i` outer and
    /// `j` inner: the checked loop of the product. When `max |a| · max |b|
    /// · min(len a, len b)` fits in `i128`, no partial sum can overflow, in
    /// any order, so the loop runs unchecked (on 64-bit factors when both
    /// fit), with the same result.
    fn convolve(a: &[i128], b: &[i128], out: &mut [i128]) -> Result<()> {
        let (ma, mb) = (max_abs(a), max_abs(b));
        let terms = a.len().min(b.len()) as u128;
        let safe = ma
            .checked_mul(mb)
            .and_then(|p| p.checked_mul(terms))
            .is_some_and(|p| p <= i128::MAX as u128);
        if safe && ma <= i64::MAX as u128 && mb <= i64::MAX as u128 {
            for (i, &x) in a.iter().enumerate() {
                if x == 0 {
                    continue;
                }
                let x = x as i64 as i128;
                for (o, &y) in out[i..].iter_mut().zip(b) {
                    *o = o.wrapping_add(x.wrapping_mul(y as i64 as i128));
                }
            }
        } else if safe {
            for (i, &x) in a.iter().enumerate() {
                if x == 0 {
                    continue;
                }
                for (o, &y) in out[i..].iter_mut().zip(b) {
                    *o = o.wrapping_add(x.wrapping_mul(y));
                }
            }
        } else {
            for (i, &x) in a.iter().enumerate() {
                if x == 0 {
                    continue;
                }
                for (j, &y) in b.iter().enumerate() {
                    if y != 0 {
                        out[i + j] = add_i(out[i + j], mul_i(x, y)?)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The product of two integral numerators (length `φ(n)`), reduced.
    fn multiply_integral(&self, a: &[i128], b: &[i128]) -> Result<Vec<i128>> {
        let d = self.degree();
        let mut c = vec![0i128; 2 * d - 1];
        Self::convolve(a, b, &mut c)?;
        self.reduce_in_place(&mut c)?;
        c.truncate(d);
        Ok(c)
    }

    /// `σ_k` on an integral numerator, `k` a unit of `Z/n`.
    fn galois_integral(&self, a: &[i128], k: u64) -> Result<Vec<i128>> {
        let n = u64::from(self.n);
        let mut c = vec![0i128; (n as usize).max(self.degree())];
        for (i, &x) in a.iter().enumerate() {
            let at = ((i as u64 * k) % n) as usize;
            c[at] = add_i(c[at], x)?;
        }
        self.reduce(c)
    }

    /// `ζ^k` for any integer `k` (`x^{k mod n}` reduced modulo `Φ_n`).
    pub fn zeta(&self, k: i64) -> Result<CyclotomicNumber> {
        let n = i64::from(self.n);
        let k = k.rem_euclid(n) as usize;
        let d = self.degree();
        with_scratch((k + 1).max(d), |c| {
            c[k] = 1;
            self.reduce_in_place(c)?;
            self.finish(&c[..d], 1)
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
        let Some((num, den)) = a.parts() else {
            return Ok(self.zero());
        };
        let d = self.degree();
        with_scratch((n as usize).max(d), |c| {
            for (i, &x) in num.iter().enumerate() {
                let at = ((i as u64 * k) % n) as usize;
                c[at] = add_i(c[at], x)?;
            }
            self.reduce_in_place(c)?;
            self.finish(&c[..d], den)
        })
    }

    /// The value at `ζ = e^{2πi/n}`, as `(re, im)` in floating point (an
    /// approximation, for display; every decision of this crate is exact).
    pub fn to_complex(&self, a: &CyclotomicNumber) -> (f64, f64) {
        let n = f64::from(self.n);
        let (mut re, mut im) = (0.0, 0.0);
        for (i, &c) in a.numerator().iter().enumerate() {
            let t = std::f64::consts::TAU * i as f64 / n;
            re += c as f64 * t.cos();
            im += c as f64 * t.sin();
        }
        let d = a.denominator() as f64;
        (re / d, im / d)
    }

    /// `(k, m)` with `a = e^{2πi k / m}`, `0 ≤ k < m`, `gcd(k, m) = 1`, if
    /// `a` is a root of unity. The roots of unity of `Q(ζ_n)` are the `±ζ^j`
    /// (those of order dividing `lcm(2, n)`), each tried exactly; they all
    /// have denominator `1`, so another denominator answers at once.
    pub fn as_root_of_unity(&self, a: &CyclotomicNumber) -> Option<(u64, u64)> {
        if a.denominator() != 1 || self.is_zero(a) {
            return None;
        }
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
        if a.numerator().len() != self.degree() {
            return Err(Error::NotWellDefined(
                "embedding of cyclotomic fields (not an element of the source)",
            ));
        }
        let Some((num, den)) = a.parts() else {
            return Ok(target.zero());
        };
        let step = (target.n / self.n) as usize;
        let mut c = vec![0i128; (target.n as usize).max(target.degree())];
        for (i, &x) in num.iter().enumerate() {
            c[i * step] = x;
        }
        let c = target.reduce(c)?;
        target.normalize(c, den)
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

    /// `β / N(α)` with `β = Π_{k ≠ 1} σ_k(α)`, one conjugate at a time:
    /// the method of the first version, kept for the inputs on which the
    /// faster [`Cyclotomic::inverse_by_chain`] overflows.
    fn inverse_by_conjugates(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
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
        self.times(&beta, &self.normalize(scale, num)?)
    }

    /// `α⁻¹ = d β(c) / N(c)` for `α = c / d`, with `β(c) = Π_{k ≠ 1} σ_k(c)`
    /// and `N(c) = c β(c) ∈ Z` computed on the integral numerator along the
    /// chain of [`Cyclotomic`]: with `N_0 = c`, `B_0 = 1`, and `P_j(γ) =
    /// Π_{e < j} σ_g^e(γ)` by doubling (`P_{2j} = P_j σ_g^j(P_j)`, `P_{j+1}
    /// = P_j σ_g^j(γ)`), each step `(g, m)` sets `T = σ_g(P_{m−1}(N))`,
    /// the product of the `σ_g^e(N)` for `0 < e < m`, and `B ← B T`, `N ←
    /// N T`. Then `N_i = Π_{h ∈ U_i} σ_h(c)` and `B_i = N_i / c`, as the
    /// elements of `U_i` are the `h g^e`. This takes `O(Σ log m_i)` products
    /// instead of `φ(n) − 1`. A monomial `c = c_j x^j` is inverted directly,
    /// `x^{−j} = ζ^{n − j}`.
    fn inverse_by_chain(&self, num: &[i128], den: i128) -> Result<CyclotomicNumber> {
        let n = u64::from(self.n);
        let nonzero: Vec<usize> = (0..num.len()).filter(|&i| num[i] != 0).collect();
        if let [j] = nonzero[..] {
            let mut z = self
                .zeta(i64::from(self.n) - j as i64)?
                .numerator()
                .to_vec();
            for x in &mut z {
                *x = mul_i(*x, den)?;
            }
            return self.finish_owned(z, num[j]);
        }
        let power = |g: u64, e: u32| (0..e).fold(1u64, |acc, _| acc * g % n);
        let mut beta: Option<Vec<i128>> = None;
        let mut norm = num.to_vec();
        for &(g, m) in self.chain.iter() {
            let (g, k) = (u64::from(g), m - 1);
            // `P_k(norm)` under `σ_g`, by the binary digits of `k ≥ 1`.
            let mut p = norm.clone();
            let mut len = 1u32;
            for bit in (0..31 - k.leading_zeros()).rev() {
                let shifted = self.galois_integral(&p, power(g, len))?;
                p = self.multiply_integral(&p, &shifted)?;
                len *= 2;
                if k >> bit & 1 == 1 {
                    let next = self.galois_integral(&norm, power(g, len))?;
                    p = self.multiply_integral(&p, &next)?;
                    len += 1;
                }
            }
            debug_assert_eq!(len, k);
            let t = self.galois_integral(&p, g)?;
            beta = Some(match beta {
                None => t.clone(),
                Some(b) => self.multiply_integral(&b, &t)?,
            });
            norm = self.multiply_integral(&norm, &t)?;
        }
        let mut beta = beta.unwrap_or_else(|| {
            let mut one = vec![0i128; self.degree()];
            one[0] = 1;
            one
        });
        if norm[1..].iter().any(|&x| x != 0) {
            return Err(Error::UniversalPropertyFails(
                "the norm of a cyclotomic number is not rational",
            ));
        }
        for x in &mut beta {
            *x = mul_i(*x, den)?;
        }
        self.finish_owned(beta, norm[0])
    }
}

impl Field for Cyclotomic {
    type Element = CyclotomicNumber;
    fn zero(&self) -> CyclotomicNumber {
        CyclotomicNumber::zero(self.degree())
    }
    fn one(&self) -> CyclotomicNumber {
        self.integer(1)
    }
    fn integer(&self, n: i64) -> CyclotomicNumber {
        if n == 0 {
            return self.zero();
        }
        let mut s = vec![0i128; self.degree() + 1];
        s[0] = n.into();
        s[self.degree()] = 1;
        CyclotomicNumber {
            repr: Repr::Nonzero(s.into_boxed_slice()),
        }
    }
    fn plus(&self, a: &CyclotomicNumber, b: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        // `0 + b = b`: in the general formula, `0 · d_b + b_i · 1` over `1 ·
        // d_b`, nothing can overflow and `b` is already in lowest terms.
        let Some((na, da)) = a.parts() else {
            return Ok(b.clone());
        };
        let Some((nb, db)) = b.parts() else {
            return Ok(a.clone());
        };
        let mut num = Vec::with_capacity(self.degree() + 1);
        if da == db {
            for (&x, &y) in na.iter().zip(nb) {
                num.push(add_i(x, y)?);
            }
            return self.finish_owned(num, da);
        }
        let g = gcd_u(da.unsigned_abs(), db.unsigned_abs());
        let (fa, fb) = (div_exact(db, g)?, div_exact(da, g)?);
        let den = mul_i(da, fa)?;
        for (&x, &y) in na.iter().zip(nb) {
            num.push(add_i(mul_i(x, fa)?, mul_i(y, fb)?)?);
        }
        self.finish_owned(num, den)
    }
    fn negate(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        let Repr::Nonzero(s) = &a.repr else {
            return Ok(a.clone());
        };
        let last = s.len() - 1;
        let mut out = s.clone();
        for x in &mut out[..last] {
            *x = x.checked_neg().ok_or_else(overflow)?;
        }
        Ok(CyclotomicNumber {
            repr: Repr::Nonzero(out),
        })
    }
    /// The product of the numerators reduced mod `Φ_n`, after cancelling
    /// each numerator's content against the other denominator.
    fn times(&self, a: &CyclotomicNumber, b: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        let (Some((na, da)), Some((nb, db))) = (a.parts(), b.parts()) else {
            return Ok(self.zero());
        };
        // The lengths of the numerators without the trailing zeros (a
        // rational factor has length 1).
        let la = na.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
        let lb = nb.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
        // `±1 · y = ±y`: in the general formula both contents cancel
        // against `1`, the products are `±y_j` and the denominator is
        // `d_y`, so the result is `y` or its negation (which overflows
        // exactly when `−1 · y_j` does).
        if la == 1 && da == 1 && na[0].unsigned_abs() == 1 {
            return if na[0] == 1 {
                Ok(b.clone())
            } else {
                self.negate(b)
            };
        }
        if lb == 1 && db == 1 && nb[0].unsigned_abs() == 1 {
            return if nb[0] == 1 {
                Ok(a.clone())
            } else {
                self.negate(a)
            };
        }
        let d = self.degree();
        let ga = gcd_with(db.unsigned_abs(), na);
        let gb = gcd_with(da.unsigned_abs(), nb);
        let den = mul_i(div_exact(da, gb)?, div_exact(db, ga)?)?;
        // The numerators with the contents cancelled.
        with_scratch(la + lb, |buf| {
            let (xa, rest) = buf.split_at_mut(la);
            for (o, &x) in xa.iter_mut().zip(na) {
                *o = div_exact(x, ga)?;
            }
            let yb = &mut rest[..lb];
            for (o, &y) in yb.iter_mut().zip(nb) {
                *o = div_exact(y, gb)?;
            }
            with_scratch((la + lb - 1).max(d), |c| {
                Self::convolve(xa, yb, c)?;
                self.reduce_in_place(c)?;
                self.finish(&c[..d], den)
            })
        })
    }
    /// `β / N(α)` with `β` the product of the other Galois conjugates (see
    /// the module documentation), checked. A rational `α` is inverted
    /// directly; otherwise `β` is computed along a polycyclic generating
    /// sequence of the Galois group (`Cyclotomic::inverse_by_chain`),
    /// and, if that overflows, one conjugate at a time as in the first
    /// version (so that every input the first version inverted is still
    /// inverted; the inverse is unique and so is its normal form).
    fn invert(&self, a: &CyclotomicNumber) -> Result<CyclotomicNumber> {
        let Some((num, den)) = a.parts() else {
            return Err(Error::NotInvertible);
        };
        if let Some((num, den)) = a.as_rational() {
            let mut c = vec![0i128; self.degree()];
            c[0] = den;
            return self.normalize(c, num);
        }
        let inverse = match self.inverse_by_chain(num, den) {
            Err(Error::Overflow(_)) => self.inverse_by_conjugates(a)?,
            other => other?,
        };
        if !self.is_one(&self.times(a, &inverse)?) {
            return Err(Error::UniversalPropertyFails(
                "a cyclotomic inverse does not multiply to 1",
            ));
        }
        Ok(inverse)
    }
    fn is_zero(&self, a: &CyclotomicNumber) -> bool {
        matches!(a.repr, Repr::Zero(_))
    }
    /// The representation of `1`: `[1, 0, …, 0]` over `1`.
    fn is_one(&self, a: &CyclotomicNumber) -> bool {
        let d = self.degree();
        match &a.repr {
            Repr::Zero(_) => false,
            Repr::Nonzero(s) => {
                s.len() == d + 1 && s[0] == 1 && s[d] == 1 && s[1..d].iter().all(|&x| x == 0)
            }
        }
    }
    fn is_well_defined_element(&self, a: &CyclotomicNumber) -> bool {
        let d = self.degree();
        match &a.repr {
            Repr::Zero(degree) => *degree as usize == d,
            Repr::Nonzero(s) => {
                let (num, den) = (&s[..s.len() - 1], s[s.len() - 1]);
                num.len() == d
                    && den > 0
                    && num.iter().any(|&x| x != 0)
                    && gcd_with(den.unsigned_abs(), num) == 1
            }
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
        if a.numerator().len() != self.powers.len() {
            return Err(Error::NotWellDefined(
                "reduction of a cyclotomic number (not an element of the source)",
            ));
        }
        let f = self.field;
        let p = PrimeField::characteristic(f);
        // `x mod p`: without a division when `−p < x < p` (the usual small
        // coefficients), else the remainder (the same residue).
        let q = i128::from(p);
        let to_field = |x: i128| {
            if (0..q).contains(&x) {
                x as u32
            } else if (-q..0).contains(&x) {
                (x + q) as u32
            } else {
                x.rem_euclid(q) as u32
            }
        };
        let Some((num, den)) = a.parts() else {
            // Zero: `0 / 1`.
            return f.divide(&0, &1);
        };
        // `Σ (c_i mod p) r^i`, each term below `p² < 2^64`, summed exactly
        // in `u128` (`φ(n) < 2^64` terms) and reduced once: the residue of
        // the sum of the residues, as `F_p` adds and multiplies.
        let sum: u128 = num
            .iter()
            .zip(&self.powers)
            .map(|(&c, &r)| u128::from(to_field(c)) * u128::from(r))
            .sum();
        let acc = (sum % u128::from(p)) as u32;
        f.divide(&acc, &to_field(den))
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
    ///
    /// Entry `(i, j)` is `Σ_l A_{il} B_{lj}` over the nonzero terms, added
    /// in increasing `l` (the same operations whatever the storage: the
    /// nonzero columns of each row of `B` are found once, and the first
    /// term is stored rather than added to zero, `0 + t = t` exactly).
    pub fn product<K: Field<Element = E>>(&self, field: &K, other: &Self) -> Result<Self> {
        if self.cols != other.rows {
            return Err(Error::NotComposable);
        }
        let mut out = Self::zero(field, self.rows, other.cols)?;
        if other.cols <= 8 {
            // Small blocks: no index of the nonzero columns.
            for i in 0..self.rows {
                for (l, x) in self.row(i).iter().enumerate() {
                    if field.is_zero(x) {
                        continue;
                    }
                    for (j, y) in other.row(l).iter().enumerate() {
                        if field.is_zero(y) {
                            continue;
                        }
                        let term = field.times(x, y)?;
                        let at = &mut out.entries[i * other.cols + j];
                        *at = if field.is_zero(at) {
                            term
                        } else {
                            field.plus(at, &term)?
                        };
                    }
                }
            }
            return Ok(out);
        }
        // `support[starts[l]..starts[l + 1]]`: the nonzero columns of row
        // `l` of `B`.
        let mut starts = Vec::with_capacity(other.rows + 1);
        let mut support = Vec::new();
        starts.push(0);
        for l in 0..other.rows {
            support.extend(
                other
                    .row(l)
                    .iter()
                    .enumerate()
                    .filter(|(_, y)| !field.is_zero(y))
                    .map(|(j, _)| j),
            );
            starts.push(support.len());
        }
        for i in 0..self.rows {
            for (l, x) in self.row(i).iter().enumerate() {
                if field.is_zero(x) {
                    continue;
                }
                let row = &other.entries[l * other.cols..(l + 1) * other.cols];
                let out_row = &mut out.entries[i * other.cols..(i + 1) * other.cols];
                for &j in &support[starts[l]..starts[l + 1]] {
                    let term = field.times(x, &row[j])?;
                    let at = &mut out_row[j];
                    *at = if field.is_zero(at) {
                        term
                    } else {
                        field.plus(at, &term)?
                    };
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
        let entries = try_map(self.entries.iter().zip(&other.entries), |(x, y)| {
            field.plus(x, y)
        })?;
        Ok(Self { entries, ..*self })
    }
    /// `c · A`.
    pub fn scale<K: Field<Element = E>>(&self, field: &K, c: &E) -> Result<Self> {
        let entries = try_map(self.entries.iter(), |x| field.times(c, x))?;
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
                        // `x · 0 = 0` is already there.
                        let y = other.entry(k, l);
                        if !field.is_zero(y) {
                            *out.entry_mut(i * other.rows + k, j * other.cols + l) =
                                field.times(x, y)?;
                        }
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
                    // `x − f · 0 = x`.
                    if field.is_zero(m.entry(r, j)) {
                        continue;
                    }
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
            entries: try_map(self.entries.iter(), map)?,
        })
    }
}
