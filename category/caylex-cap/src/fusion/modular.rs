//! Modular data of a braided pivotal fusion category, computed from the
//! categorical definitions of [`crate::duality`] on the simple objects:
//!
//! - the dimensions `d_a = tr(id_a)` (left traces; equal to the right ones
//!   when spherical), and the global dimension `dim C = Σ_a |a|²`, where
//!   `|a|² = d^L_a d^R_a = e_a e_{a*}` does not depend on the pivotal
//!   structure (`t_a` cancels) and is `d_a²` when spherical;
//! - the twists `θ_a` ([`crate::duality::twist`]) and `T = diag(θ_a)`;
//! - the unnormalized `S`-matrix `s_{ab} = tr(σ_{a,b} ; σ_{b,a})`, the trace
//!   of the double braiding on `a ⊗ b`;
//! - modularity: `S` is invertible;
//! - the Gauss sums `p_± = Σ_a θ_a^{±1} d_a²`, and over `Q(ζ_n)` the central
//!   charge modulo 4 from `p_+ / p_- = e^{2πi c / 4}`;
//! - the Frobenius–Schur indicators by Bantay's formula.
//!
//! [`FusionCategory::check_modular_relations`] verifies relations that hold
//! in every modular category, with this `S` (the trace of `σ_{a,b} ;
//! σ_{b,a}`) and `E` the charge conjugation `E_{ab} = δ_{a b*}`:
//!
//! 1. `s_{ab} = θ_a⁻¹ θ_b⁻¹ Σ_c N_{ab}^c θ_c d_c` (the balancing `θ_{a⊗b} =
//!    σ ; σ ; (θ_a ⊗ θ_b)` traced over `a ⊗ b = Σ_c N_{ab}^c c`);
//! 2. `S` is symmetric, and `s_{0a} = d_a`;
//! 3. `S² = dim C · E`;
//! 4. `p_+ p_- = dim C`;
//! 5. `(ST)³ = p_+ E S² = p_+ dim C · I`, and `(S T⁻¹)³ = p_- S²`;
//! 6. the Verlinde formula `N_{ab}^c = (1 / dim C) Σ_x s_{ax} s_{bx} s_{x c*}
//!    / s_{0x}`.
//!
//! 1 to 4 are standard (EGNO, *Tensor categories*, §8.13–8.15, from my
//! knowledge of the book, not checked here against it). 5 and 6 are
//! derived from them and from the character property `Σ_c N_{ab}^c s_{cx} =
//! s_{ax} s_{bx} / d_x` (`[Y] ↦ s_{Yx} / d_x` is a character of the fusion
//! ring). For 5: with 1, `θ_x s_{ax} = θ_a⁻¹ Σ_c N_{ax}^c θ_c d_c`, and
//! `N_{ax}^c = N_{a* c}^x` (Frobenius reciprocity), so `Σ_x θ_x s_{ax} s_{bx}
//! = θ_a⁻¹ (s_{b a*} / d_b) Σ_c θ_c d_c s_{bc}`; and `Σ_c θ_c d_c s_{bc} =
//! θ_b⁻¹ Σ_y θ_y d_y Σ_c N_{bc}^y d_c = θ_b⁻¹ d_b p_+` (`N_{bc}^y = N_{b*
//! y}^c` and `Σ_c N_{b* y}^c d_c = d_{b*} d_y = d_b d_y`). Hence `S T S = p_+
//! T⁻¹ E S T⁻¹`; `E` commutes with `S` (by 3, `E = S² / dim C`) and with `T`
//! (`θ_{a*} = θ_a`), so `(ST)³ = (STS) T S T = p_+ E T⁻¹ S² T = p_+ E S²`.
//! Inverting `S T S` with `S⁻¹ = E S / dim C` and `p_+ p_- = dim C` gives `S
//! T⁻¹ S = p_- T S T`, so `(S T⁻¹)³ = p_- T S² T⁻¹ = p_- S²`. For 6:
//! multiply the character property by `s_{x e}`, sum over `x`, and use 3.
//!
//! Besides 1 to 4 the derivation uses `d_{a*} = d_a` (sphericality), `θ_{a*}
//! = θ_a` (the twist of a spherical braided fusion category is a ribbon
//! structure, from my knowledge; [`crate::check::ribbon_coherence`] checks
//! it on instances, and a pivotal structure that is not spherical fails
//! it), `d_x ≠ 0` (for the character property) and `p_+ ≠ 0`; a modular
//! category in the sense of [`FusionCategory::is_modular`] (spherical,
//! `S` invertible) over a field of characteristic zero has all of them.
//! Over `F_p` a dimension can vanish, and the check then fails with the
//! error of the division.
//!
//! **A correction (investigation record).** The first version checked
//! `(ST)³ = p_+ S²`, as I remembered it. It held for the semion, the toric
//! code, Fibonacci and Ising, and failed for `Z_3^{(2)}`, `Z_4^{(1)}` and
//! `Z_5^{(2)}`, whose charge conjugation is not the identity; a numerical
//! test outside the crate showed `(ST)³ = p_+ S²` failing exactly there and
//! `(S T⁻¹)³ = p_- S²` holding everywhere, and the derivation above gives
//! the form with `E`. The remembered form belongs to the convention with
//! `s_{a* b}` in place of `s_{ab}` (with `S' = E S`: `(S'T)³ = (ST)³ E = p_+
//! S² = p_+ S'²`, as `E` commutes with `S` and `T` and `E² = I`); with `E =
//! I` the two agree.
use super::FusionCategory;
use crate::duality;
use crate::error::{Error, Result};
use crate::field::{Cyclotomic, DenseMatrix, Field};

/// The modular data of a braided spherical fusion category.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct ModularData<E> {
    pub dimensions: Vec<E>,
    pub global_dimension: E,
    pub twists: Vec<E>,
    /// The unnormalized `S`-matrix.
    pub s: DenseMatrix<E>,
    /// `T = diag(θ_a)`.
    pub t: DenseMatrix<E>,
    /// `(p_+, p_-)`.
    pub gauss_sums: (E, E),
    /// Whether `S` is invertible.
    pub modular: bool,
}

impl<K: Field> FusionCategory<K> {
    /// The left dimensions `d^L_a = tr_L(id_a)` of the simples
    /// ([`Error::DoesNotExist`] without a pivotal structure).
    pub fn dimensions(&self) -> Result<Vec<K::Element>> {
        (0..self.rank())
            .map(|a| self.scalar(&duality::left_dimension(self, &self.simple(a))?))
            .collect()
    }
    /// The right dimensions `d^R_a = tr_R(id_a)`.
    pub fn right_dimensions(&self) -> Result<Vec<K::Element>> {
        (0..self.rank())
            .map(|a| self.scalar(&duality::right_dimension(self, &self.simple(a))?))
            .collect()
    }
    /// `dim C = Σ_a e_a e_{a*}` (see the module documentation); needs no
    /// pivotal structure.
    pub fn global_dimension(&self) -> Result<K::Element> {
        let k = self.field();
        let mut sum = k.zero();
        for a in 0..self.rank() {
            let norm = k.times(
                self.evaluation_scalar(a),
                self.evaluation_scalar(self.rules().dual(a)),
            )?;
            sum = k.plus(&sum, &norm)?;
        }
        Ok(sum)
    }
    /// The twists `θ_a`, the scalars of [`duality::twist`] on the simples
    /// ([`Error::DoesNotExist`] without a braiding or a pivotal
    /// structure).
    pub fn twists(&self) -> Result<Vec<K::Element>> {
        (0..self.rank())
            .map(|a| self.scalar_of_endomorphism(a, &duality::twist(self, &self.simple(a))?))
            .collect()
    }
    /// The unnormalized `S`-matrix, `s_{ab} = tr_L(σ_{a,b} ; σ_{b,a})`.
    pub fn s_matrix(&self) -> Result<DenseMatrix<K::Element>> {
        let r = self.rank();
        let mut entries = Vec::with_capacity(r * r);
        for a in 0..r {
            for b in 0..r {
                let double = duality::double_braiding(self, &self.simple(a), &self.simple(b))?;
                entries.push(self.scalar(&duality::left_trace(self, &double)?)?);
            }
        }
        DenseMatrix::new(r, r, entries)
    }
    /// `T = diag(θ_a)`.
    pub fn t_matrix(&self) -> Result<DenseMatrix<K::Element>> {
        DenseMatrix::diagonal(self.field(), &self.twists()?)
    }
    /// Whether an `S`-matrix of this category is invertible.
    fn is_invertible_s(&self, s: &DenseMatrix<K::Element>) -> Result<bool> {
        Ok(s.rank(self.field())? == self.rank())
    }
    /// The charge conjugation `E_{ab} = δ_{a b*}`.
    pub fn charge_conjugation(&self) -> Result<DenseMatrix<K::Element>> {
        let k = self.field();
        let r = self.rank();
        let mut m = DenseMatrix::zero(k, r, r)?;
        for a in 0..r {
            *m.entry_mut(a, self.rules().dual(a)) = k.one();
        }
        Ok(m)
    }
    /// The Gauss sums `(p_+, p_-) = (Σ_a θ_a d_a², Σ_a θ_a⁻¹ d_a²)`.
    pub fn gauss_sums(&self) -> Result<(K::Element, K::Element)> {
        gauss_sums(self.field(), &self.dimensions()?, &self.twists()?)
    }
    /// Whether the category is modular: braided, spherical, and with an
    /// invertible `S`-matrix. [`Error::DoesNotExist`] without a pivotal
    /// structure; without a braiding, `false` if the pivotal structure is
    /// not spherical and [`Error::DoesNotExist`] otherwise.
    pub fn is_modular(&self) -> Result<bool> {
        if !self.is_spherical()? {
            return Ok(false);
        }
        self.is_invertible_s(&self.s_matrix()?)
    }
    /// The Frobenius–Schur indicators `ν_2(c) = (1 / dim C) Σ_{a,b} N_{ab}^c
    /// d_a d_b (θ_a / θ_b)²`, Bantay's formula, valid for modular
    /// categories ([`Error::NotWellDefined`] if this one is not). For a
    /// self-dual simple `c`, `ν_2(c) = ±1` tells whether it is real or
    /// pseudo-real; for the others it is `0`.
    pub fn frobenius_schur_indicators(&self) -> Result<Vec<K::Element>> {
        if !self.is_modular()? {
            return Err(Error::NotWellDefined(
                "Frobenius–Schur indicator by Bantay's formula (not a modular category)",
            ));
        }
        let k = self.field();
        let (d, theta, dim) = (self.dimensions()?, self.twists()?, self.global_dimension()?);
        let r = self.rank();
        (0..r)
            .map(|c| {
                let mut sum = k.zero();
                for a in 0..r {
                    for b in 0..r {
                        if self.rules().multiplicity(a, b, c) == 0 {
                            continue;
                        }
                        let ratio = k.divide(&theta[a], &theta[b])?;
                        let term = k.times(&k.times(&d[a], &d[b])?, &k.times(&ratio, &ratio)?)?;
                        sum = k.plus(&sum, &term)?;
                    }
                }
                k.divide(&sum, &dim)
            })
            .collect()
    }
    /// Everything above at once (each computed once).
    pub fn modular_data(&self) -> Result<ModularData<K::Element>> {
        let k = self.field();
        let s = self.s_matrix()?;
        let modular = self.is_spherical()? && self.is_invertible_s(&s)?;
        let (dimensions, twists) = (self.dimensions()?, self.twists()?);
        Ok(ModularData {
            global_dimension: self.global_dimension()?,
            t: DenseMatrix::diagonal(k, &twists)?,
            gauss_sums: gauss_sums(k, &dimensions, &twists)?,
            dimensions,
            twists,
            s,
            modular,
        })
    }

    /// The relations of a modular category (see the module documentation),
    /// each an [`Error::AxiomFails`] naming it if it fails; also
    /// [`Error::NotWellDefined`] if the category is not modular.
    ///
    /// Each of `S`, the twists and the dimensions is computed once (in the
    /// order of the first failure of [`FusionCategory::is_modular`], then
    /// `T`, the dimensions and `dim C`), and the inverses of `s_{0x}` and
    /// `dim C` in the Verlinde formula once each, when first needed.
    pub fn check_modular_relations(&self) -> Result<()> {
        let fail = Error::AxiomFails;
        let k = self.field();
        let r = self.rank();
        let not_modular = Error::NotWellDefined("modular relations (not a modular category)");
        if !self.is_spherical()? {
            return Err(not_modular);
        }
        let s = self.s_matrix()?;
        if !self.is_invertible_s(&s)? {
            return Err(not_modular);
        }
        let theta = self.twists()?;
        let t = DenseMatrix::diagonal(k, &theta)?;
        let d = self.dimensions()?;
        let dim = self.global_dimension()?;
        if s.transpose() != s {
            return Err(fail("the S-matrix is not symmetric"));
        }
        if (0..r).any(|a| *s.entry(0, a) != d[a]) {
            return Err(fail("s_{0a} ≠ d_a"));
        }
        let s2 = s.product(k, &s)?;
        let e = self.charge_conjugation()?;
        if s2 != e.scale(k, &dim)? {
            return Err(fail("S² ≠ dim C · E"));
        }
        let (plus, minus) = gauss_sums(k, &d, &theta)?;
        for a in 0..r {
            for b in 0..r {
                let mut sum = k.zero();
                for &c in self.rules().products(a, b) {
                    sum = k.plus(&sum, &k.times(&theta[c], &d[c])?)?;
                }
                let formula = k.divide(&sum, &k.times(&theta[a], &theta[b])?)?;
                if *s.entry(a, b) != formula {
                    return Err(fail("s_{ab} ≠ θ_a⁻¹ θ_b⁻¹ Σ_c N_{ab}^c θ_c d_c"));
                }
            }
        }
        let cube = |m: &DenseMatrix<K::Element>| m.product(k, m)?.product(k, m);
        let st = s.product(k, &t)?;
        if cube(&st)? != e.product(k, &s2)?.scale(k, &plus)? {
            return Err(fail("(ST)³ ≠ p_+ E S²"));
        }
        let t_inverse = DenseMatrix::diagonal(
            k,
            &theta
                .iter()
                .map(|x| k.invert(x))
                .collect::<Result<Vec<_>>>()?,
        )?;
        if cube(&s.product(k, &t_inverse)?)? != s2.scale(k, &minus)? {
            return Err(fail("(ST⁻¹)³ ≠ p_- S²"));
        }
        if k.times(&plus, &minus)? != dim {
            return Err(fail("p_+ p_- ≠ dim C"));
        }
        // `u / v = u · v⁻¹` (`Field::divide`), with each `v⁻¹` computed
        // the first time it is needed.
        let mut inverses: Vec<Option<K::Element>> = vec![None; r + 1];
        let mut divide = |u: &K::Element, at: usize, v: &K::Element| -> Result<K::Element> {
            if inverses[at].is_none() {
                inverses[at] = Some(k.invert(v)?);
            }
            k.times(u, inverses[at].as_ref().unwrap_or(v))
        };
        for a in 0..r {
            for b in 0..r {
                for c in 0..r {
                    let cd = self.rules().dual(c);
                    let mut sum = k.zero();
                    for x in 0..r {
                        let num =
                            k.times(&k.times(s.entry(a, x), s.entry(b, x))?, s.entry(x, cd))?;
                        sum = k.plus(&sum, &divide(&num, x, s.entry(0, x))?)?;
                    }
                    let n = k.integer(self.rules().multiplicity(a, b, c) as i64);
                    if divide(&sum, r, &dim)? != n {
                        return Err(fail("the Verlinde formula fails"));
                    }
                }
            }
        }
        Ok(())
    }
}

impl FusionCategory<Cyclotomic> {
    /// The central charge modulo 4 of a modular category, as a fraction
    /// `(num, den)` in lowest terms with `0 ≤ num / den < 4`: `p_+ / p_- =
    /// e^{2πi c / 4}` under the embedding `ζ_n ↦ e^{2πi/n}` (a Galois
    /// conjugate embedding gives a conjugate `c`) is a root of unity of the
    /// field, recognized exactly ([`Cyclotomic::as_root_of_unity`]). Its
    /// value modulo 8 would need `√dim C`, which need not lie in the field.
    /// [`Error::NotWellDefined`] if the category is not modular (a
    /// degenerate one can have a root of unity for `p_+ / p_-`: `Z_4^{(2)}`
    /// has `i`, with `p_+ p_- = 8 ≠ dim C = 4`), or if the ratio is not a
    /// root of unity.
    pub fn central_charge_mod_4(&self) -> Result<(u64, u64)> {
        if !self.is_modular()? {
            return Err(Error::NotWellDefined(
                "central charge (not a modular category)",
            ));
        }
        let k = self.field();
        let (plus, minus) = self.gauss_sums()?;
        let ratio = k.divide(&plus, &minus)?;
        let (num, den) = k.as_root_of_unity(&ratio).ok_or(Error::NotWellDefined(
            "central charge (p_+ / p_- is not a root of unity)",
        ))?;
        // `e^{2πi num/den} = e^{2πi c/4}`: `c ≡ 4 num / den (mod 4)`.
        let (n, d) = (4 * num, den);
        let g = gcd(n, d);
        Ok((n / g, d / g))
    }
}

/// `(Σ_a θ_a d_a², Σ_a θ_a⁻¹ d_a²)`.
fn gauss_sums<K: Field>(
    k: &K,
    dimensions: &[K::Element],
    twists: &[K::Element],
) -> Result<(K::Element, K::Element)> {
    let (mut plus, mut minus) = (k.zero(), k.zero());
    for (d, t) in dimensions.iter().zip(twists) {
        let square = k.times(d, d)?;
        plus = k.plus(&plus, &k.times(t, &square)?)?;
        minus = k.plus(&minus, &k.divide(&square, t)?)?;
    }
    Ok((plus, minus))
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
