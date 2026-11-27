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
//! | [`ProductWith`] `X ↦ X × A` | cartesian closed `C` | `C` | colimits (left adjoint of the next) |
//! | [`ExponentialWith`] `B ↦ B^A` | cartesian closed `C` | `C` | limits |
//!
//! The natural transformations: [`EvaluationAlong`] `X(f): X(a) → X(b)`
//! between evaluations, [`RepresentableTransformation`] `Hom(a, −) ⇒
//! Hom(a', −)` given by `h: a' → a`, and the unit [`LinearizationUnit`] and
//! counit [`LinearizationCounit`] of the adjunction `Linearization ⊣
//! UnderlyingSet`.
use super::{Composite, Functor, IdentityFunctor, NaturalTransformation};
use crate::category::{Category, FiniteHomSets};
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::HasDirectProducts;
use crate::matrices::{Matrix, MatrixCategory};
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
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let source = self.apply_object(&self.source.source(alpha))?;
        let range = self.apply_object(&self.source.range(alpha))?;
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
/// error.
#[derive(Clone, Debug)]
pub struct Representable<C: Category> {
    category: C,
    object: C::Object,
    limit: usize,
}

impl<C: FiniteHomSets> Representable<C> {
    pub fn new(category: C, object: C::Object, limit: usize) -> Self {
        Self {
            category,
            object,
            limit,
        }
    }
    /// The position of `h` in `listed`, which must contain it.
    fn position(&self, listed: &[C::Morphism], h: &C::Morphism) -> Result<u32> {
        listed
            .iter()
            .position(|x| self.category.is_equal_for_morphisms(x, h))
            .map(|i| i as u32)
            .ok_or(Error::NotWellDefined(
                "hom-set listing (a composite is missing)",
            ))
    }
    /// `h ↦ h ; g` from `Hom(a, b)` to `Hom(a, c)` for `g: b → c`, by
    /// positions.
    fn post_composition(&self, a: &C::Object, g: &C::Morphism) -> Result<FinMap> {
        let c = &self.category;
        let from = c.morphisms(a, &c.source(g), self.limit)?;
        let to = c.morphisms(a, &c.range(g), self.limit)?;
        let images = from
            .iter()
            .map(|h| self.position(&to, &c.pre_compose(h, g)?))
            .collect::<Result<_>>()?;
        Ok(FinMap::raw(from.len(), to.len(), images))
    }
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
    fn apply_morphism(&self, g: &C::Morphism) -> Result<FinMap> {
        self.post_composition(&self.object, g)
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
    pub fn new(category: C, morphism: C::Morphism, limit: usize) -> Self {
        let source = Representable::new(category.clone(), category.range(&morphism), limit);
        let range = Representable::new(category.clone(), category.source(&morphism), limit);
        Self {
            morphism,
            source,
            range,
        }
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
    fn component(&self, b: &C::Object) -> Result<FinMap> {
        let c = &self.source.category;
        let from = c.morphisms(&self.source.object, b, self.source.limit)?;
        let to = c.morphisms(&self.range.object, b, self.range.limit)?;
        let images = from
            .iter()
            .map(|g| self.range.position(&to, &c.pre_compose(&self.morphism, g)?))
            .collect::<Result<_>>()?;
        Ok(FinMap::raw(from.len(), to.len(), images))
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
    /// The number of the vector `x`: `Σ_i x_i · p^{n−1−i}`.
    fn code(&self, x: &[u32]) -> u32 {
        let p = self.matrices.field().characteristic();
        x.iter().fold(0, |code, &d| code * p + d)
    }
}

/// `p^n`, if it is the size of a finite set.
fn power(p: u32, n: usize) -> Result<usize> {
    u32::try_from(n)
        .ok()
        .and_then(|n| (p as usize).checked_pow(n))
        .filter(|&size| size <= u32::MAX as usize)
        .ok_or(Error::TooLarge)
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
    /// The vectors `x` in order, by an odometer on their digits, keeping `y
    /// = x · A`: raising digit `i` by one modulo `p` (from `d` to `d + 1`,
    /// or from `p − 1` to `0`) adds row `A_i` to `y` in both cases, as
    /// `−(p − 1) ≡ 1`. So each vector costs the rows its step changes, `p /
    /// (p − 1)` on average, and the number of `y`.
    fn apply_morphism(&self, a: &Matrix) -> Result<FinMap> {
        let field = self.matrices.field();
        let p = field.characteristic();
        let (n, m) = (a.rows(), a.cols());
        let (from, to) = (power(p, n)?, power(p, m)?);
        let mut images = Vec::with_capacity(from);
        let mut x = vec![0u32; n];
        let mut y = vec![0u32; m];
        loop {
            images.push(self.code(&y));
            let mut i = n;
            loop {
                if i == 0 {
                    return Ok(FinMap::raw(from, to, images));
                }
                i -= 1;
                for (s, &r) in y.iter_mut().zip(a.row(i)) {
                    *s = field.add(*s, r);
                }
                x[i] += 1;
                if x[i] < p {
                    break;
                }
                x[i] = 0;
            }
        }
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
    pub fn new(category: C, factor: C::Object) -> Self {
        Self { category, factor }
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
    fn apply_morphism(&self, f: &C::Morphism) -> Result<C::Morphism> {
        let c = &self.category;
        let sources = c.direct_product(&[c.source(f), self.factor.clone()])?;
        let ranges = c.direct_product(&[c.range(f), self.factor.clone()])?;
        product_of_morphisms(
            c,
            &sources,
            &ranges,
            &[f.clone(), c.identity_morphism(&self.factor)],
        )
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
