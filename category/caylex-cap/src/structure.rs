//! Further structure of a category, as capabilities: image factorizations,
//! lifts and colifts, cartesian closure (exponentials), and a subobject
//! classifier (CAP's `ImageObject`/`ImageEmbedding`/`CoastrictionToImage`,
//! `Lift`/`Colift`, `ExponentialOnObjects`/`CartesianEvaluationMorphism`/
//! `CartesianLambdaIntroduction`, `SubobjectClassifier`/`TruthMorphismOfTrue`/
//! `ClassifyingMorphismOfSubobject`/`SubobjectOfClassifyingMorphism`).
use crate::category::Category;
use crate::error::Result;
use crate::limits::{ConeOf, HasDirectProducts, HasTerminalObject};

/// The factorization `f = coastriction ; embedding` through the image of
/// `f`, with `embedding` a monomorphism.
#[derive(Clone, Debug, PartialEq)]
pub struct ImageFactorization<O, M> {
    pub image: O,
    pub coastriction: M,
    pub embedding: M,
}

pub trait HasImages: Category {
    fn image_factorization(
        &self,
        f: &Self::Morphism,
    ) -> Result<ImageFactorization<Self::Object, Self::Morphism>>;
}

pub trait HasLifts: Category {
    /// A morphism `l: A → B` with `l ; beta = alpha`, for `alpha: A → C`
    /// and `beta: B → C`, or `None` if there is none.
    fn lift(&self, alpha: &Self::Morphism, beta: &Self::Morphism)
    -> Result<Option<Self::Morphism>>;
    /// A morphism `l: B → C` with `beta ; l = alpha`, for `alpha: A → C`
    /// and `beta: A → B`, or `None` if there is none.
    fn colift(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<Option<Self::Morphism>>;
}

/// A cartesian closed category: `Hom(X × A, B) ≅ Hom(X, B^A)`, naturally
/// in `X`, by `f ↦ λf` with inverse `g ↦ (g × id_A) ; ev`.
pub trait CartesianClosed: HasDirectProducts {
    /// The exponential `B^A` (internal hom).
    fn exponential(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Object>;
    /// `ev: B^A × A → B`, its source the product cone of `[B^A, A]`.
    fn evaluation(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism>;
    /// `λf: X → B^A` for `f: X × A → B` (`product` the cone of `[X, A]`):
    /// the unique morphism with `(λf × id_A) ; ev = f`.
    fn cartesian_lambda(
        &self,
        product: &ConeOf<Self>,
        b: &Self::Object,
        f: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The inverse of λ (CAP's `CartesianLambdaElimination`): for `g: X →
    /// B^A`, the morphism `(g × id_A) ; ev: X × A → B`, its source the
    /// product of `[X, A]`. The default derives it from products and the
    /// evaluation ([`cartesian_uncurry`]); a category may compute it
    /// directly.
    fn cartesian_lambda_elimination(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism>
    where
        Self: Sized,
    {
        cartesian_uncurry(self, a, b, g)
    }
}

/// A subobject classifier `true: 1 → Ω`: every monomorphism `m: S → A` is
/// the pullback of `true` along a unique `χ_m: A → Ω`.
pub trait HasSubobjectClassifier: HasTerminalObject {
    fn subobject_classifier(&self) -> Result<Self::Object>;
    /// `true: 1 → Ω`.
    fn truth_morphism(&self) -> Result<Self::Morphism>;
    /// `χ_m: A → Ω` for a monomorphism `m: S → A`.
    fn classifying_morphism(&self, m: &Self::Morphism) -> Result<Self::Morphism>;
    /// The monomorphism into `A` classified by `chi: A → Ω` (the pullback
    /// of `true` along `chi`).
    fn subobject(&self, chi: &Self::Morphism) -> Result<Self::Morphism>;
}

/// The morphism `f × g: A × B → C × D` of two morphisms, given the product
/// cones of their sources and ranges.
pub fn product_of_morphisms<C: HasDirectProducts>(
    c: &C,
    sources: &ConeOf<C>,
    ranges: &ConeOf<C>,
    morphisms: &[C::Morphism],
) -> Result<C::Morphism> {
    let tau = sources
        .legs
        .iter()
        .zip(morphisms)
        .map(|(p, f)| c.pre_compose(p, f))
        .collect::<Result<Vec<_>>>()?;
    c.universal_morphism_into_direct_product(ranges, &sources.vertex, &tau)
}

/// The inverse of λ: `g ↦ (g × id_A) ; ev` for `g: X → B^A` (CAP's
/// `CartesianLambdaElimination`), derived from products and evaluation.
pub fn cartesian_uncurry<C: CartesianClosed>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
    g: &C::Morphism,
) -> Result<C::Morphism> {
    let x = c.source(g);
    let exp = c.exponential(a, b)?;
    let sources = c.direct_product(&[x, a.clone()])?;
    let ranges = c.direct_product(&[exp, a.clone()])?;
    let identity = c.identity_morphism(a);
    let g_times_a = product_of_morphisms(c, &sources, &ranges, &[g.clone(), identity])?;
    c.pre_compose(&g_times_a, &c.evaluation(a, b)?)
}
