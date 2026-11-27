//! Functors and natural transformations between the categories of this
//! crate.
//!
//! | functor | from | to | preserves (by adjointness) |
//! |---|---|---|---|
//! | [`Evaluation`] `X ↦ X(c)` | `C`-sets | finite sets | limits and colimits (they are pointwise) |
//! | [`Restriction`] `X ↦ X ∘ F` | `D`-sets | `C`-sets | limits and colimits (Kan extensions on both sides) |
//! | [`Representable`] `Hom(a, −)` | any `C` with finite hom-sets | finite sets | limits |
//! | [`Linearization`] `n ↦ F_p^n` | finite sets | matrices | colimits (left adjoint of the next) |
//! | [`UnderlyingSet`] `V ↦ V` as a set | matrices | finite sets | limits |
//! | [`ProductWith`] `X ↦ X × A` | any `C` with products | `C` | colimits if `C` is cartesian closed (left adjoint of the next) |
//! | [`ExponentialWith`] `B ↦ B^A` | cartesian closed `C` | `C` | limits |
//!
//! The natural transformations: [`EvaluationAlong`] `X(f): X(a) → X(b)`
//! between evaluations, [`RepresentableTransformation`] `Hom(a, −) ⇒
//! Hom(a', −)` given by `h: a' → a`, and the unit [`LinearizationUnit`] and
//! counit [`LinearizationCounit`] of the adjunction `Linearization ⊣
//! UnderlyingSet`.
//!
//! **Costs.** The underlying set of `A: F_p^n → F_p^m` is computed in
//! blocks of vectors that share their first digits, `O(1)` per vector for
//! `p = 2` and otherwise a few vectorized operations per non-zero digit of
//! the block's first part ([`UnderlyingSet`]'s `apply_morphism`).
//! `Hom(a, g)` and `Hom(h, b)` list each hom-set once (once for both when
//! they are the same) and find the position of each composite by
//! comparisons, since morphisms can only be compared: first among the
//! `⌊√N⌋` places on either side of the previous composite's position (`N`
//! the size of the listed hom-set), nearest first, then among the others
//! from the start. Listings name each morphism once, so the position found
//! is the same wherever the search starts. A search costs at most
//! `2⌊√N⌋ + 1` comparisons more than one from the start, and far fewer
//! when successive composites lie close together, as for maps of finite
//! sets in lexicographic order (`Hom(a, b)` with `a ≥ 2`, where a change of
//! the last image moves `h ; g` by fewer than `|c| ≤ ⌊√N⌋` places); when
//! the composites jump about (as for matrices), the windows are given up
//! after a few misses, and the searches start from the start.
use super::{Composite, Functor, IdentityFunctor, NaturalTransformation};
use crate::category::{Category, FiniteHomSets};
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::{Cone, ConeOf, HasDirectProducts};
use crate::matrices::{Matrix, MatrixCategory, PrimeField};
use crate::structure::{CartesianClosed, product_of_morphisms};
use caylex_fincat::FinFunctor;
use std::sync::Arc;

/// `X ↦ X(c)` and `α ↦ α_c`, from the `C`-sets to the finite sets.
#[derive(Clone, Debug, PartialEq)]
pub struct Evaluation {
    csets: Copresheaves,
    at: u32,
}

impl Evaluation {
    /// [`Error::OutOfRange`] unless `at` is an object of the base category.
    pub fn new(csets: Copresheaves, at: u32) -> Result<Self> {
        if at as usize >= csets.category().object_count() {
            return Err(Error::OutOfRange {
                what: "object of the base category",
                index: at as usize,
            });
        }
        Ok(Self { csets, at })
    }
}

impl Functor for Evaluation {
    type Source = Copresheaves;
    type Range = FinSets;
    fn source_category(&self) -> &Copresheaves {
        &self.csets
    }
    fn range_category(&self) -> &FinSets {
        &FinSets
    }
    fn apply_object(&self, x: &CSet) -> Result<usize> {
        self.csets.check(x)?;
        Ok(x.size(self.at))
    }
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<FinMap> {
        self.csets.check(&self.csets.source(alpha))?;
        Ok(alpha.component(self.at))
    }
}

/// `X(f): X(a) → X(b)`, the components of a natural transformation from
/// the evaluation at `a` to the evaluation at `b`, for a morphism `f: a →
/// b` of the base category. It is natural because every natural map `α:
/// X → Y` has `X(f) ; α_b = α_a ; Y(f)`.
#[derive(Clone, Debug, PartialEq)]
pub struct EvaluationAlong {
    morphism: u32,
    source: Evaluation,
    range: Evaluation,
}

impl EvaluationAlong {
    /// [`Error::OutOfRange`] unless `morphism` is a morphism of the base
    /// category.
    pub fn new(csets: Copresheaves, morphism: u32) -> Result<Self> {
        let base = Arc::clone(csets.category());
        if morphism as usize >= base.morphism_count() {
            return Err(Error::OutOfRange {
                what: "morphism of the base category",
                index: morphism as usize,
            });
        }
        Ok(Self {
            morphism,
            source: Evaluation::new(csets.clone(), base.dom(morphism))?,
            range: Evaluation::new(csets, base.cod(morphism))?,
        })
    }
}

impl NaturalTransformation for EvaluationAlong {
    type SourceFunctor = Evaluation;
    type RangeFunctor = Evaluation;
    fn source_functor(&self) -> &Evaluation {
        &self.source
    }
    fn range_functor(&self) -> &Evaluation {
        &self.range
    }
    fn component(&self, x: &CSet) -> Result<FinMap> {
        self.source.csets.check(x)?;
        Ok(FinMap::raw(
            x.size(self.source.at),
            x.size(self.range.at),
            x.map(self.morphism).to_vec(),
        ))
    }
}

/// `Δ_F: X ↦ X ∘ F`, from the `D`-sets to the `C`-sets for a functor `F:
/// C → D`, with `(Δ_F α)_c = α_{F c}`. That is natural: for `g: c → c'`,
/// `(Δ_F X)(g) ; α_{F c'} = X(F g) ; α_{F c'} = α_{F c} ; Y(F g)`.
#[derive(Clone, Debug)]
pub struct Restriction {
    along: FinFunctor,
    source: Copresheaves,
    range: Copresheaves,
}

impl Restriction {
    /// `Δ_F` for `F = along`.
    pub fn new(along: FinFunctor) -> Self {
        let source = Copresheaves::new(Arc::clone(along.target()));
        let range = Copresheaves::new(Arc::clone(along.source()));
        Self {
            along,
            source,
            range,
        }
    }
}

impl Functor for Restriction {
    type Source = Copresheaves;
    type Range = Copresheaves;
    fn source_category(&self) -> &Copresheaves {
        &self.source
    }
    fn range_category(&self) -> &Copresheaves {
        &self.range
    }
    fn apply_object(&self, x: &CSet) -> Result<CSet> {
        self.source.check(x)?;
        Ok(Arc::new(x.pullback(&self.along)?))
    }
    /// The source and the range are pulled back once each, or once for both
    /// when they are the same `C`-set (an `Arc` shared, as by an identity).
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let (x, y) = (self.source.source(alpha), self.source.range(alpha));
        let source = self.apply_object(&x)?;
        let range = if Arc::ptr_eq(&x, &y) {
            Arc::clone(&source)
        } else {
            self.apply_object(&y)?
        };
        let components = self
            .along
            .object_map()
            .iter()
            .map(|&d| alpha.components()[d as usize].clone())
            .collect();
        // Natural by the computation in the type's documentation.
        Ok(NaturalMap::proven(source, range, components))
    }
}

/// `Hom(a, −)`, from a category with finite hom-sets to the finite sets:
/// `b` goes to the number of morphisms `a → b`, and `g: b → c` to the map
/// taking (the position of) `h: a → b` to (the position of) `h ; g` in the
/// listed hom-sets. Hom-sets with more than `limit` morphisms are an
/// error ([`Error::LimitExceeded`]), and so is a composite missing from a
/// listing ([`Error::NotWellDefined`]).
///
/// A listing names each morphism once, so the position of `h ; g` is that
/// of the only listed morphism equal to it; it is looked for first near
/// the position of the previous composite (see the module documentation).
#[derive(Clone, Debug)]
pub struct Representable<C: Category> {
    category: C,
    object: C::Object,
    limit: usize,
}

impl<C: FiniteHomSets> Representable<C> {
    /// `Hom(object, −)`, refusing hom-sets of more than `limit` morphisms.
    pub fn new(category: C, object: C::Object, limit: usize) -> Self {
        Self {
            category,
            object,
            limit,
        }
    }
}

/// The position of `y` in `listed`: first among the places within `r` of
/// `near` (the window), nearest first, and then among the others from the
/// start. Each place is compared at most once, and the places before the
/// window only if `y` is not in it, so this costs at most `2r + 1`
/// comparisons more than a search from the start.
fn find_near<C: Category>(
    c: &C,
    listed: &[C::Morphism],
    y: &C::Morphism,
    near: usize,
    r: usize,
) -> Option<usize> {
    let equal = |i: usize| c.is_equal_for_morphisms(&listed[i], y);
    let len = listed.len();
    if near >= len {
        return (0..len).find(|&i| equal(i));
    }
    if equal(near) {
        return Some(near);
    }
    for d in 1..=r {
        if near + d < len && equal(near + d) {
            return Some(near + d);
        }
        if d <= near && equal(near - d) {
            return Some(near - d);
        }
    }
    let (low, high) = (near.saturating_sub(r), (near + r + 1).min(len));
    (0..low).chain(high..len).find(|&i| equal(i))
}

/// The map taking (the position of) each morphism `x` of `from` to (the
/// position of) `image(x)` in `to`, a listing of a hom-set of `N`
/// morphisms ([`Error::NotWellDefined`] if an image is missing there).
///
/// A listing names each morphism once, so the position of `image(x)` is
/// that of the only listed morphism equal to it, wherever the search for
/// it starts. Each search starts in the window of `r = ⌊√N⌋` places on
/// either side of the previous position ([`find_near`]), which pays when
/// the images move little from one morphism to the next: for `h ↦ h ; g`
/// on `Hom(a, b)` with `g: b → c` in finite sets (maps listed in
/// lexicographic order, the last image fastest), a change of the last
/// image of `h` moves `h ; g` by less than `c = N^{1/a} ≤ r` places for
/// `a ≥ 2`. When the images jump about instead, a window costs up to `2r +
/// 1` comparisons for nothing; so the windows are given up, for the rest of
/// the call, once they have missed more than `16 (hits + 1)` times, and the
/// searches start from the start.
fn by_positions<C: Category>(
    c: &C,
    from: &[C::Morphism],
    to: &[C::Morphism],
    image: impl Fn(&C::Morphism) -> Result<C::Morphism>,
) -> Result<FinMap> {
    let r = to.len().isqrt();
    let (mut near, mut hits, mut misses) = (0usize, 0usize, 0usize);
    let images = from
        .iter()
        .map(|x| {
            let y = image(x)?;
            let found = if misses <= 16 * (hits + 1) {
                let found = find_near(c, to, &y, near, r);
                match found {
                    Some(i) if i.abs_diff(near) <= r => hits += 1,
                    _ => misses += 1,
                }
                found
            } else {
                to.iter().position(|z| c.is_equal_for_morphisms(z, &y))
            };
            near = found.ok_or(Error::NotWellDefined(
                "hom-set listing (a composite is missing)",
            ))?;
            Ok(near as u32)
        })
        .collect::<Result<_>>()?;
    Ok(FinMap::raw(from.len(), to.len(), images))
}

impl<C: FiniteHomSets> Functor for Representable<C> {
    type Source = C;
    type Range = FinSets;
    fn source_category(&self) -> &C {
        &self.category
    }
    fn range_category(&self) -> &FinSets {
        &FinSets
    }
    fn apply_object(&self, b: &C::Object) -> Result<usize> {
        Ok(self.category.morphisms(&self.object, b, self.limit)?.len())
    }
    /// `Hom(a, b)` and `Hom(a, c)` are listed once each, or once for both
    /// when `b = c` (the listing is in a fixed order).
    fn apply_morphism(&self, g: &C::Morphism) -> Result<FinMap> {
        let c = &self.category;
        let (b, d) = (c.source(g), c.range(g));
        let from = c.morphisms(&self.object, &b, self.limit)?;
        let listed;
        let to = if b == d {
            &from
        } else {
            listed = c.morphisms(&self.object, &d, self.limit)?;
            &listed
        };
        by_positions(c, &from, to, |h| c.pre_compose(h, g))
    }
}

/// `g ↦ h ; g`, the natural transformation `Hom(a, −) ⇒ Hom(a', −)` given
/// by `h: a' → a` (the Yoneda embedding on morphisms). It is natural by
/// associativity: `(h ; g) ; k = h ; (g ; k)`.
#[derive(Clone, Debug)]
pub struct RepresentableTransformation<C: Category> {
    morphism: C::Morphism,
    source: Representable<C>,
    range: Representable<C>,
}

impl<C: FiniteHomSets + Clone> RepresentableTransformation<C> {
    /// The transformation given by `morphism: a' → a`, between
    /// representables that refuse hom-sets of more than `limit` morphisms.
    pub fn new(category: C, morphism: C::Morphism, limit: usize) -> Self {
        let (a, a_prime) = (category.range(&morphism), category.source(&morphism));
        let source = Representable::new(category.clone(), a, limit);
        let range = Representable::new(category, a_prime, limit);
        Self {
            morphism,
            source,
            range,
        }
    }
    /// `h: a' → a`.
    pub fn morphism(&self) -> &C::Morphism {
        &self.morphism
    }
}

impl<C: FiniteHomSets> NaturalTransformation for RepresentableTransformation<C> {
    type SourceFunctor = Representable<C>;
    type RangeFunctor = Representable<C>;
    fn source_functor(&self) -> &Representable<C> {
        &self.source
    }
    fn range_functor(&self) -> &Representable<C> {
        &self.range
    }
    /// `Hom(a, b)` and `Hom(a', b)` are listed once each, or once for both
    /// when `a = a'` (the two representables have the same limit, and the
    /// listing is in a fixed order).
    fn component(&self, b: &C::Object) -> Result<FinMap> {
        let c = &self.source.category;
        let from = c.morphisms(&self.source.object, b, self.source.limit)?;
        let listed;
        let to = if self.source.object == self.range.object {
            &from
        } else {
            listed = c.morphisms(&self.range.object, b, self.range.limit)?;
            &listed
        };
        by_positions(c, &from, to, |g| c.pre_compose(&self.morphism, g))
    }
}

/// `n ↦ F_p^n`, a map `f` to the matrix with a `1` at `(x, f(x))` and `0`
/// elsewhere: the free vector space on a finite set. Functorial because
/// `(M_f · M_g)[x][z] = Σ_y [f(x) = y][g(y) = z] = [g(f(x)) = z]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Linearization {
    matrices: MatrixCategory,
}

impl Linearization {
    pub fn new(matrices: MatrixCategory) -> Self {
        Self { matrices }
    }
}

impl Functor for Linearization {
    type Source = FinSets;
    type Range = MatrixCategory;
    fn source_category(&self) -> &FinSets {
        &FinSets
    }
    fn range_category(&self) -> &MatrixCategory {
        &self.matrices
    }
    fn apply_object(&self, &n: &usize) -> Result<usize> {
        Ok(n)
    }
    fn apply_morphism(&self, f: &FinMap) -> Result<Matrix> {
        let (n, m) = (f.source(), f.range());
        let mut entries = vec![0u32; n.checked_mul(m).ok_or(Error::TooLarge)?];
        for (x, &y) in f.images().iter().enumerate() {
            entries[x * m + y as usize] = 1;
        }
        self.matrices.matrix(n, m, entries)
    }
}

/// `F_p^n ↦ the set of its p^n vectors`, numbered as `n`-tuples of `0..p`
/// (the first coordinate most significant, as products of finite sets
/// number tuples), and `A ↦ (x ↦ x · A)`. [`Error::TooLarge`] when `p^n`
/// exceeds a finite set's size.
#[derive(Clone, Debug, PartialEq)]
pub struct UnderlyingSet {
    matrices: MatrixCategory,
}

impl UnderlyingSet {
    pub fn new(matrices: MatrixCategory) -> Self {
        Self { matrices }
    }
}

/// The number of the vector `x` over `F_p`: `Σ_i x_i · p^{n−1−i}`.
fn code(p: u32, x: &[u32]) -> u32 {
    x.iter().fold(0, |code, &d| code * p + d)
}

/// `p^n`, if it is the size of a finite set.
fn power(p: u32, n: usize) -> Result<usize> {
    u32::try_from(n)
        .ok()
        .and_then(|n| (p as usize).checked_pow(n))
        .filter(|&size| size <= u32::MAX as usize)
        .ok_or(Error::TooLarge)
}

/// A block of [`UnderlyingSet::apply_morphism`] has at most this many
/// vectors (unless `p` alone is more), so that its codes and digits stay
/// in the cache.
const BLOCK: usize = 2048;

/// `x · B` for `x` running over `F_p^k` in order, where `B` is the `k`
/// rows `first..first + k` of a matrix: an odometer on the digits of `x`
/// (the last fastest), keeping `y = x · B`. Raising digit `i` by one
/// modulo `p` (from `d` to `d + 1`, or from `p − 1` to `0`) adds row `B_i`
/// to `y` in both cases, as `−(p − 1) ≡ 1`; so a step costs the rows it
/// changes, `p / (p − 1)` on average.
struct Odometer<'a> {
    field: PrimeField,
    matrix: &'a Matrix,
    first: usize,
    x: Vec<u32>,
    y: Vec<u32>,
}

impl<'a> Odometer<'a> {
    fn new(field: PrimeField, matrix: &'a Matrix, first: usize, k: usize) -> Self {
        Self {
            field,
            matrix,
            first,
            x: vec![0; k],
            y: vec![0; matrix.cols()],
        }
    }
    /// Moves to the next `x`; `false` after the last one (and then `x = y =
    /// 0` again).
    fn advance(&mut self) -> bool {
        let p = self.field.characteristic();
        for (i, digit) in self.x.iter_mut().enumerate().rev() {
            for (s, &r) in self.y.iter_mut().zip(self.matrix.row(self.first + i)) {
                *s = self.field.add(*s, r);
            }
            *digit += 1;
            if *digit < p {
                return true;
            }
            *digit = 0;
        }
        false
    }
}

impl Functor for UnderlyingSet {
    type Source = MatrixCategory;
    type Range = FinSets;
    fn source_category(&self) -> &MatrixCategory {
        &self.matrices
    }
    fn range_category(&self) -> &FinSets {
        &FinSets
    }
    fn apply_object(&self, &n: &usize) -> Result<usize> {
        power(self.matrices.field().characteristic(), n)
    }
    /// The vectors `x = (x_hi, x_lo)` in blocks of `P = p^k`, `x_lo` the
    /// last `k` digits (`k ≤ n` as large as keeps `P` within 2048, and `k ≥
    /// 1` if `n ≥ 1`), so that `x` is number `x_hi · P + x_lo`. The `P`
    /// vectors `v = x_lo · A_lo` (`A_lo` the last `k` rows) are computed
    /// once, with their codes and digits, by an odometer on the digits of
    /// `x_lo` that keeps `v` (raising digit `i` by one modulo `p` adds row
    /// `i` in both cases, from `d` to `d + 1` or from `p − 1` to `0`, as
    /// `−(p − 1) ≡ 1`); then each `u = x_hi · A_hi`, from an odometer on the
    /// other rows, gives a block: the codes of the digitwise sums `u + v`
    /// modulo `p`.
    /// - For `p = 2`, `code(u + v) = code(u) XOR code(v)`.
    /// - Otherwise digit `j` of `u + v` is `u_j + v_j − p` exactly when
    ///   `v_j ≥ p − u_j` (never when `u_j = 0`), and `p · p^{m−1−j} =
    ///   p^{m−j}`, so `code(u + v) = code(u) + code(v) − Σ_j [v_j ≥ p − u_j]
    ///   · p^{m−j}`: one pass over the block for each digit `u_j ≠ 0`. The
    ///   value is below `p^m < 2^32`, so the partial sums may wrap around
    ///   in `u32`.
    ///
    /// So a vector costs `O(1)` for `p = 2`, and otherwise a comparison and
    /// a subtraction per non-zero digit of `u`, in passes that vectorize;
    /// an odometer over all of `x` would add `p / (p − 1)` rows and compute
    /// a code of `m` digits for each.
    fn apply_morphism(&self, a: &Matrix) -> Result<FinMap> {
        let field = self.matrices.field();
        let p = field.characteristic();
        let (n, m) = (a.rows(), a.cols());
        let (from, to) = (power(p, n)?, power(p, m)?);
        // `block = p^k ≤ from`, which fits.
        let (mut k, mut block) = (n.min(1), if n == 0 { 1 } else { p as usize });
        while k < n && block.saturating_mul(p as usize) <= BLOCK {
            k += 1;
            block *= p as usize;
        }
        let binary = p == 2;
        // `codes[l]` and `digits[j * block + l]` (digit `j`) of the vector
        // `v` number `l`; the digits only for blocks to come with `p > 2`.
        let with_digits = !binary && k < n;
        let mut codes = Vec::with_capacity(block);
        let mut digits = vec![0u32; if with_digits { m * block } else { 0 }];
        let mut low = Odometer::new(field, a, n - k, k);
        loop {
            let l = codes.len();
            codes.push(code(p, &low.y));
            if with_digits {
                for (column, &d) in digits.chunks_exact_mut(block).zip(&low.y) {
                    column[l] = d;
                }
            }
            if !low.advance() {
                break;
            }
        }
        if k == n {
            return Ok(FinMap::raw(from, to, codes));
        }
        let mut images = Vec::with_capacity(from);
        let mut high = Odometer::new(field, a, 0, n - k);
        loop {
            let u = &high.y;
            let cu = code(p, u);
            if binary {
                images.extend(codes.iter().map(|&cv| cu ^ cv));
            } else {
                let start = images.len();
                images.extend(codes.iter().map(|&cv| cu.wrapping_add(cv)));
                let out = &mut images[start..];
                // `p^{m−j}`, from `p^m = to < 2^32`.
                let mut carry = to as u32;
                for (&uj, column) in u.iter().zip(digits.chunks_exact(block)) {
                    if uj != 0 {
                        let threshold = p - uj;
                        for (o, &v) in out.iter_mut().zip(column) {
                            *o = o.wrapping_sub(if v >= threshold { carry } else { 0 });
                        }
                    }
                    carry /= p;
                }
            }
            if !high.advance() {
                break;
            }
        }
        Ok(FinMap::raw(from, to, images))
    }
}

/// `η_n: n → U(L n)`, `x ↦ e_x` (the basis vector, number `p^{n−1−x}`): the
/// unit of `Linearization ⊣ UnderlyingSet`, natural because `e_x · M_f =
/// e_{f(x)}`.
#[derive(Clone, Debug)]
pub struct LinearizationUnit {
    source: IdentityFunctor<FinSets>,
    range: Composite<Linearization, UnderlyingSet>,
}

impl LinearizationUnit {
    pub fn new(matrices: MatrixCategory) -> Self {
        Self {
            source: IdentityFunctor(FinSets),
            range: Composite {
                first: Linearization::new(matrices),
                second: UnderlyingSet::new(matrices),
            },
        }
    }
}

impl NaturalTransformation for LinearizationUnit {
    type SourceFunctor = IdentityFunctor<FinSets>;
    type RangeFunctor = Composite<Linearization, UnderlyingSet>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.source
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.range
    }
    fn component(&self, &n: &usize) -> Result<FinMap> {
        let p = self.range.first.matrices.field().characteristic();
        let size = power(p, n)?;
        // `e_x` has its `1` at digit `x`, of weight `p^{n−1−x}`; the last
        // product is `p^n`, which fits as `size` does.
        let mut images = vec![0u32; n];
        let mut weight = 1u32;
        for image in images.iter_mut().rev() {
            *image = weight;
            weight = weight.wrapping_mul(p);
        }
        Ok(FinMap::raw(n, size, images))
    }
}

/// `ε_V: L(U V) → V`, the `p^n × n` matrix whose row number `v` is the
/// vector `v`: the counit of `Linearization ⊣ UnderlyingSet` (a formal
/// combination of vectors goes to its value), natural because row `v` of
/// `L(U A) · ε_W` is row `v · A` of `ε_W`, that is `v · A`, as is row `v`
/// of `ε_V · A`.
#[derive(Clone, Debug)]
pub struct LinearizationCounit {
    source: Composite<UnderlyingSet, Linearization>,
    range: IdentityFunctor<MatrixCategory>,
}

impl LinearizationCounit {
    pub fn new(matrices: MatrixCategory) -> Self {
        Self {
            source: Composite {
                first: UnderlyingSet::new(matrices),
                second: Linearization::new(matrices),
            },
            range: IdentityFunctor(matrices),
        }
    }
}

impl NaturalTransformation for LinearizationCounit {
    type SourceFunctor = Composite<UnderlyingSet, Linearization>;
    type RangeFunctor = IdentityFunctor<MatrixCategory>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.source
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.range
    }
    fn component(&self, &n: &usize) -> Result<Matrix> {
        let matrices = &self.range.0;
        let p = matrices.field().characteristic();
        let size = power(p, n)?;
        let mut entries = Vec::with_capacity(size.checked_mul(n).ok_or(Error::TooLarge)?);
        let mut v = vec![0u32; n];
        for _ in 0..size {
            entries.extend_from_slice(&v);
            for d in v.iter_mut().rev() {
                *d += 1;
                if *d < p {
                    break;
                }
                *d = 0;
            }
        }
        matrices.matrix(size, n, entries)
    }
}

/// `X ↦ X × A` and `f ↦ f × id_A`, on a category with products.
#[derive(Clone, Debug)]
pub struct ProductWith<C: Category> {
    category: C,
    factor: C::Object,
}

impl<C: HasDirectProducts> ProductWith<C> {
    /// `− × factor`.
    pub fn new(category: C, factor: C::Object) -> Self {
        Self { category, factor }
    }
    /// `f × id_A` by [`product_of_morphisms`], for product cones that do
    /// not have two legs (which a category with products does not give),
    /// as that function takes them.
    fn by_identity(
        &self,
        sources: &ConeOf<C>,
        ranges: &ConeOf<C>,
        f: &C::Morphism,
    ) -> Result<C::Morphism> {
        let c = &self.category;
        let morphisms = [f.clone(), c.identity_morphism(&self.factor)];
        product_of_morphisms(c, sources, ranges, &morphisms)
    }
}

impl<C: HasDirectProducts> Functor for ProductWith<C> {
    type Source = C;
    type Range = C;
    fn source_category(&self) -> &C {
        &self.category
    }
    fn range_category(&self) -> &C {
        &self.category
    }
    fn apply_object(&self, x: &C::Object) -> Result<C::Object> {
        Ok(self
            .category
            .direct_product(&[x.clone(), self.factor.clone()])?
            .vertex)
    }
    /// `f × id_A = ⟨π_X ; f, π_A⟩: X × A → Y × A` for `f: X → Y`, as `π_A ;
    /// id_A = π_A`. When `X = Y` the product `X × A` is computed once and
    /// serves as both (it is computed from the factors alone); otherwise
    /// the projection `π_A` is moved out of its cone rather than copied.
    fn apply_morphism(&self, f: &C::Morphism) -> Result<C::Morphism> {
        let c = &self.category;
        let (x, y) = (c.source(f), c.range(f));
        if x == y {
            let product = c.direct_product(&[x, self.factor.clone()])?;
            let [p, q] = product.legs.as_slice() else {
                return self.by_identity(&product, &product, f);
            };
            let tau = [c.pre_compose(p, f)?, q.clone()];
            return c.universal_morphism_into_direct_product(&product, &product.vertex, &tau);
        }
        let sources = c.direct_product(&[x, self.factor.clone()])?;
        let ranges = c.direct_product(&[y, self.factor.clone()])?;
        match <[C::Morphism; 2]>::try_from(sources.legs) {
            Ok([p, q]) => {
                let tau = [c.pre_compose(&p, f)?, q];
                c.universal_morphism_into_direct_product(&ranges, &sources.vertex, &tau)
            }
            Err(legs) => {
                let sources = Cone {
                    vertex: sources.vertex,
                    legs,
                };
                self.by_identity(&sources, &ranges, f)
            }
        }
    }
}

/// `B ↦ B^A` and `g ↦ λ(ev ; g)`, on a cartesian closed category: `g^A:
/// B^A → C^A` is the transpose of `B^A × A --ev--> B --g--> C`.
#[derive(Clone, Debug)]
pub struct ExponentialWith<C: Category> {
    category: C,
    exponent: C::Object,
}

impl<C: CartesianClosed> ExponentialWith<C> {
    pub fn new(category: C, exponent: C::Object) -> Self {
        Self { category, exponent }
    }
}

impl<C: CartesianClosed> Functor for ExponentialWith<C> {
    type Source = C;
    type Range = C;
    fn source_category(&self) -> &C {
        &self.category
    }
    fn range_category(&self) -> &C {
        &self.category
    }
    fn apply_object(&self, b: &C::Object) -> Result<C::Object> {
        self.category.exponential(&self.exponent, b)
    }
    fn apply_morphism(&self, g: &C::Morphism) -> Result<C::Morphism> {
        let c = &self.category;
        let a = &self.exponent;
        let b = c.source(g);
        let product = c.direct_product(&[c.exponential(a, &b)?, a.clone()])?;
        let f = c.pre_compose(&c.evaluation(a, &b)?, g)?;
        c.cartesian_lambda(&product, &c.range(g), &f)
    }
}
