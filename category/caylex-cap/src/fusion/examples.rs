//! Fusion categories with known data, over cyclotomic fields: the
//! Fibonacci and Ising categories, the pointed categories `Vec_{Z/n}^ω`,
//! the cyclic anyon theories `Z_n^{(p)}` (with the semion), and the toric
//! code. Every symbol is exact, and every example passes the checked
//! constructors (pentagon, hexagons, rigidity, a monoidal pivotal
//! structure); the values of the symbols are standard ones (from my
//! knowledge of the literature, e.g. Kitaev 2006, Appendix E, and
//! Bonderson's thesis), re-gauged where noted so that they lie in a
//! cyclotomic field; the constructors, not the references, certify them.
//! The reductions modulo primes ([`FusionCategory::reduce`]) give the same
//! structures over finite fields, where every hom-set can be listed.
use super::{FusionCategory, FusionRules};
use crate::error::{Error, Result};
use crate::field::{Cyclotomic, Field};
use crate::matrices::PrimeField;

/// The pivotal coefficients `t_a = 1 / e_{a*}` that make every dimension
/// `d^L_a = t_a e_{a*}` equal to `1` (for pointed categories).
fn unit_dimensions(c: &FusionCategory<Cyclotomic>) -> Result<Vec<<Cyclotomic as Field>::Element>> {
    let k = c.field();
    (0..c.rank())
        .map(|a| k.invert(c.evaluation_scalar(c.rules().dual(a))))
        .collect()
}

/// The fusion rules of `Z/n`, `a ⊗ b = a + b` ([`Error::OutOfRange`] for
/// `n = 0`), and `Q(ζ_m)` for the order `m = n · factor` of the roots of
/// unity the symbols need.
fn cyclic_group(n: usize, factor: usize) -> Result<(Cyclotomic, FusionRules)> {
    if n == 0 {
        return Err(Error::OutOfRange {
            what: "order of a cyclic group",
            index: 0,
        });
    }
    let order = n.checked_mul(factor).ok_or(Error::TooLarge)?;
    let field = Cyclotomic::new(u32::try_from(order).map_err(|_| Error::TooLarge)?)?;
    Ok((field, FusionRules::from_fn(n, |a, b| vec![(a + b) % n])?))
}

/// The pointed fusion category `Vec_{Z/n}^{ω_k}` over `Q(ζ_n)`: simples `a ∈
/// Z/n`, `a ⊗ b = a + b`, and `F^{abc} = ω_k(a, b, c) = ζ_n^{k a [b + c ≥
/// n]}` for representatives `0 ≤ a, b, c < n` (the standard 3-cocycles,
/// `exp(2πi k a (b + c − [b + c]) / n²)`), with the pivotal structure of
/// dimensions `1`. Not braided (see [`cyclic_anyons`]). Only `k mod n`
/// matters.
pub fn pointed(n: usize, k: i64) -> Result<FusionCategory<Cyclotomic>> {
    let (field, rules) = cyclic_group(n, 1)?;
    // Reduced first, so that `k a` cannot overflow.
    let k = k.rem_euclid(i64::from(field.order()));
    let c = FusionCategory::new(field.clone(), rules, |[a, b, c, ..]| {
        let carry = i64::from(b + c >= n);
        field.zeta(k * a as i64 * carry)
    })?;
    let t = unit_dimensions(&c)?;
    c.with_pivotal(t)
}

/// The cyclic anyon theory `Z_n^{(p)}` over `Q(ζ_{2n})`: the fusion rules of
/// `Z/n`, `F^{abc} = (−1)^{p a [b + c ≥ n]}` and `R^{ab} = ζ_{2n}^{p a b} =
/// e^{πi p a b / n}` for representatives `0 ≤ a, b < n`, with dimensions
/// `1`; the twists are `θ_a = e^{πi p a² / n}`. For `n = 2`, `p = 1` this is
/// the semion, `p = 3` the anti-semion. Only `p mod 2n` matters.
///
/// **Hexagons.** Write `F^{abc} = x^{a (b + c − [b + c])}` and `R^{ab} =
/// y^{ab}`, with `b + c − [b + c] = n [b + c ≥ n]`. On the representatives
/// the first hexagon reduces to `a n [b + c ≥ n] (log x − log y) = 0`, that
/// is `(x / y)^n = 1`, and the second to `c n [a + b ≥ n] (log x + log y) =
/// 0`, that is `(x y)^n = 1`; `x = y = e^{πi p / n}` satisfies both, as
/// `(xy)^n = e^{2πi p}`. The pentagon holds iff `x^{n²} = 1` (the exponents
/// `a (b + c − [b + c])` satisfy the cocycle identity modulo `n²`: `ω(a, b,
/// c) = e^{2πi a (b + c − [b + c]) / n²}` is the standard 3-cocycle), that is
/// iff `p n` is even: for odd `n`, odd `p` is rejected by the pentagon
/// ([`Error::AxiomFails`]), as in the literature. The constructors check
/// all three.
pub fn cyclic_anyons(n: usize, p: i64) -> Result<FusionCategory<Cyclotomic>> {
    let (field, rules) = cyclic_group(n, 2)?;
    // Reduced first, so that `p a b` cannot overflow (`2n` is even, so the
    // parity of `p` is kept).
    let p = p.rem_euclid(i64::from(field.order()));
    let c = FusionCategory::new(field.clone(), rules, |[a, b, c, ..]| {
        let carry = i64::from(b + c >= n);
        Ok(field.integer(if (p * a as i64 * carry).rem_euclid(2) == 1 {
            -1
        } else {
            1
        }))
    })?
    .with_braiding(|[a, b, _]| field.zeta(p * (a * b) as i64))?;
    let t = unit_dimensions(&c)?;
    c.with_pivotal(t)
}

/// The semion, `Z_2^{(1)}`: `F^{sss} = −1`, `R^{ss} = i`, `θ_s = i`.
pub fn semion() -> Result<FusionCategory<Cyclotomic>> {
    cyclic_anyons(2, 1)
}

/// The toric code `D(Z/2)` over `Q`: simples `a = 2 a_1 + a_2` for `(a_1,
/// a_2) ∈ (Z/2)²` (so `1 = 0`, `m = 1`, `e = 2`, `ε = 3`), trivial
/// F-symbols, and the bicharacter `R^{ab} = (−1)^{a_1 b_2}`; the twists are
/// `1, 1, 1, −1`.
pub fn toric_code() -> Result<FusionCategory<Cyclotomic>> {
    let field = Cyclotomic::new(1)?;
    let rules = FusionRules::from_fn(4, |a, b| vec![a ^ b])?;
    let one = field.one();
    FusionCategory::new(field.clone(), rules, |_| Ok(one.clone()))?
        .with_braiding(|[a, b, _]| Ok(field.integer(if (a >> 1) & b & 1 == 1 { -1 } else { 1 })))?
        .with_pivotal(vec![one.clone(); 4])
}

/// The Fibonacci category over `Q(ζ_5)`: simples `1 = 0`, `τ = 1`, `τ ⊗ τ =
/// 1 + τ`. The unitary F-matrix `F^{τττ}_τ = [[φ⁻¹, φ^{−1/2}], [φ^{−1/2},
/// −φ⁻¹]]` (`φ` the golden ratio) needs `√φ`, which is in no cyclotomic
/// field (`Q(√φ)` is not Galois over `Q`, while every subfield of `Q(ζ_n)`
/// is), and no other unitary gauge is cyclotomic either: `F_{11} = φ⁻¹` is
/// gauge invariant, so unitarity forces `F_{1τ} \bar F_{1τ} = 1 − φ⁻² =
/// φ⁻¹`, which in `Q(ζ_n)` would be totally positive (complex conjugation
/// commutes with every embedding of an abelian field), while its conjugate
/// `−φ` is negative. The gauge
/// `u^{ττ}_1 / (u^{ττ}_τ)² = √φ` turns it into `[[φ⁻¹, 1], [φ⁻¹, −φ⁻¹]]` with
/// entries in `Q(√5) ⊂ Q(ζ_5)`, `φ⁻¹ = ζ + ζ⁴`, and leaves `F^{τττ}_1 = 1`
/// and the symbols with a unit index. The R-symbols `R^{ττ}_1 = e^{−4πi/5}
/// = ζ³` and `R^{ττ}_τ = e^{3πi/5} = −ζ⁴` are gauge invariant (both indices
/// are `τ`). The pivotal structure `t_τ = 1` gives `d_τ = φ`, and `θ_τ =
/// e^{4πi/5}`.
pub fn fibonacci() -> Result<FusionCategory<Cyclotomic>> {
    let field = Cyclotomic::new(5)?;
    let rules = FusionRules::new(2, vec![vec![0], vec![1], vec![1], vec![0, 1]])?;
    // φ⁻¹ = ζ + ζ⁴.
    let inv_phi = field.from_powers(&[0, 1, 0, 0, 1], 1)?;
    let minus_inv_phi = field.negate(&inv_phi)?;
    let one = field.one();
    FusionCategory::new(field.clone(), rules, |[a, b, c, d, e, f]| {
        Ok(match ([a, b, c, d], e, f) {
            ([1, 1, 1, 1], 0, 0) => inv_phi.clone(),
            ([1, 1, 1, 1], 0, 1) => one.clone(),
            ([1, 1, 1, 1], 1, 0) => inv_phi.clone(),
            ([1, 1, 1, 1], 1, 1) => minus_inv_phi.clone(),
            _ => one.clone(),
        })
    })?
    .with_braiding(|[a, b, c]| match (a, b, c) {
        (1, 1, 0) => field.zeta(3),
        (1, 1, 1) => field.negate(&field.zeta(4)?),
        _ => Ok(field.one()),
    })?
    .with_pivotal(vec![field.one(), field.one()])
}

/// The Ising category over `Q(ζ_16)`: simples `1 = 0`, `σ = 1`, `ψ = 2`, with
/// `σ ⊗ σ = 1 + ψ`, `σ ⊗ ψ = ψ ⊗ σ = σ`, `ψ ⊗ ψ = 1`; `F^{σσσ}_σ =
/// (1/√2) [[1, 1], [1, −1]]` (rows and columns `1, ψ`, `√2 = ζ² + ζ¹⁴`),
/// `F^{σψσ}_ψ = F^{ψσψ}_σ = −1` and the other symbols `1`; `R^{σσ}_1 =
/// e^{−πi/8}`, `R^{σσ}_ψ = e^{3πi/8}`, `R^{σψ}_σ = R^{ψσ}_σ = −i`, `R^{ψψ}_1 =
/// −1`; pivotal `t = 1`, so `d_σ = √2`, `d_ψ = 1`, `θ_σ = e^{πi/8}`, `θ_ψ =
/// −1`. Its F-symbols are unitary, so it is a dagger braided fusion
/// category with the conjugate transpose.
pub fn ising() -> Result<FusionCategory<Cyclotomic>> {
    let field = Cyclotomic::new(16)?;
    let rules = FusionRules::from_fn(3, |a, b| match (a, b) {
        (0, x) | (x, 0) => vec![x],
        (1, 1) => vec![0, 2],
        (1, 2) | (2, 1) => vec![1],
        _ => vec![0],
    })?;
    // 1/√2 = (ζ² + ζ¹⁴) / 2.
    let mut powers = [0i64; 15];
    powers[2] = 1;
    powers[14] = 1;
    let half_sqrt2 = field.from_powers(&powers, 2)?;
    let minus = field.negate(&half_sqrt2)?;
    let (one, minus_one) = (field.one(), field.integer(-1));
    FusionCategory::new(field.clone(), rules, |[a, b, c, d, e, f]| {
        Ok(match ([a, b, c, d], e, f) {
            ([1, 1, 1, 1], 2, 2) => minus.clone(),
            ([1, 1, 1, 1], _, _) => half_sqrt2.clone(),
            ([1, 2, 1, 2], _, _) | ([2, 1, 2, 1], _, _) => minus_one.clone(),
            _ => one.clone(),
        })
    })?
    .with_braiding(|[a, b, c]| match (a, b, c) {
        (1, 1, 0) => field.zeta(-1),
        (1, 1, 2) => field.zeta(3),
        (1, 2, _) | (2, 1, _) => field.zeta(12),
        (2, 2, _) => Ok(field.integer(-1)),
        _ => Ok(field.one()),
    })?
    .with_pivotal(vec![field.one(), field.one(), field.one()])
}

impl FusionCategory<Cyclotomic> {
    /// The same structure over `F_p`, by the reduction `ζ ↦ root`
    /// ([`Cyclotomic::reduction`], [`FusionCategory::map_field`]):
    /// [`Error::NotWellDefined`] unless `root` is a primitive `n`-th root of
    /// unity mod `p`, [`Error::NotInvertible`] if a symbol is not
    /// `p`-integral, and the errors of the constructors if a matrix becomes
    /// singular.
    pub fn reduce(&self, p: u32, root: u32) -> Result<FusionCategory<PrimeField>> {
        let field = PrimeField::new(p)?;
        let reduction = self.field().reduction(field, root)?;
        self.map_field(field, |x| reduction.apply(x))
    }
    /// The same structure over `Q(ζ_m)` for a multiple `m` of `n`
    /// ([`Cyclotomic::embed`]), to form Deligne products of categories over
    /// different cyclotomic fields.
    pub fn embed(&self, target: &Cyclotomic) -> Result<FusionCategory<Cyclotomic>> {
        let source = self.field().clone();
        self.map_field(target.clone(), |x| source.embed(x, target))
    }
}
