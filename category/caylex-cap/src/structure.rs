//! Further structure of a category, as capabilities: image factorizations,
//! lifts and colifts, cartesian closure (exponentials), and a subobject
//! classifier (CAP's `ImageObject`/`ImageEmbedding`/`CoastrictionToImage`,
//! `Lift`/`Colift`, `ExponentialOnObjects`/`CartesianEvaluationMorphism`/
//! `CartesianLambdaIntroduction`, `SubobjectClassifier`/`TruthMorphismOfTrue`/
//! `ClassifyingMorphismOfSubobject`/`SubobjectOfClassifyingMorphism`).
use crate::category::Category;
use crate::error::Result;
use crate::limits::{ConeOf, HasDirectProducts, HasTerminalObject, defined};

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
    /// the unique morphism with `(λf × id_A) ; ev = f`, where `λf × id_A`
    /// is taken from `product` to the product of `[B^A, A]`. Unlike the
    /// universal morphisms of [`crate::limits`], this does not require the
    /// computed cone: `product` may be any product cone of `[X, A]` (the
    /// implementations of the crate read the element over `(ξ, a)` off its
    /// legs), and a cone that is not a product gives
    /// [`crate::Error::NotWellDefined`].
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
    /// `beta^alpha: B^A → B'^{A'}` for `alpha: A' → A` and `beta: B → B'`,
    /// `φ ↦ alpha ; φ ; beta` (CAP's `ExponentialOnMorphisms`; contravariant
    /// in the exponent): the transpose of `B^A × A' --id × alpha--> B^A × A
    /// --ev--> B --beta--> B'`. [`crate::Error::NotWellDefined`] unless `alpha`
    /// and `beta` are well defined; otherwise any two morphisms have one
    /// (the errors are those of the exponentials, products and λ, such as
    /// [`crate::Error::TooLarge`]). The default derives it so; a category may
    /// compute it directly.
    fn exponential_on_morphisms(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        defined(self, [alpha, beta])?;
        let (a_prime, a) = (self.source(alpha), self.range(alpha));
        let (b, b_prime) = (self.source(beta), self.range(beta));
        let exp = self.exponential(&a, &b)?;
        let sources = self.direct_product(&[exp.clone(), a_prime])?;
        let ranges = self.direct_product(&[exp.clone(), a.clone()])?;
        let shift = self.direct_product_on_morphisms(
            &sources,
            &[self.identity_morphism(&exp), alpha.clone()],
            &ranges,
        )?;
        let f = self.pre_compose_list(&[shift, self.evaluation(&a, &b)?, beta.clone()])?;
        self.cartesian_lambda(&sources, &b_prime, &f)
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
    c.direct_product_on_morphisms(sources, morphisms, ranges)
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
