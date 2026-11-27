//! Functors and natural transformations between computable categories
//! (CAP's `CapFunctor` with `ApplyFunctor`, `IdentityFunctor`, `PreCompose`
//! of functors and `Opposite` of a functor; `CapNaturalTransformation`
//! with `ApplyNaturalTransformation`, `IdentityNaturalTransformation`,
//! `VerticalPreCompose` and the whiskerings), and instances relating the
//! categories of this crate ([`instances`]).
//!
//! A functor gives its action on objects and on morphisms; that these
//! preserve ends, identities and composites is checked by
//! [`crate::check::functor_axioms`], naturality by
//! [`crate::check::naturality`], and whether a limit is preserved by
//! [`crate::check::preserves_limit`]. Composition is diagrammatic, as for
//! morphisms: `F ; G` is first `F`, then `G` (the functor `G ∘ F`).
use crate::category::{Category, Opposite};
use crate::error::{Error, Result};

pub mod instances;

/// The objects of a category.
pub type ObjectOf<C> = <C as Category>::Object;
/// The morphisms of a category.
pub type MorphismOf<C> = <C as Category>::Morphism;

/// A functor `Source → Range`: it must take `f: a → b` to `F f: F a → F
/// b`, identities to identities and `f ; g` to `F f ; F g`.
pub trait Functor {
    type Source: Category;
    type Range: Category;
    fn source_category(&self) -> &Self::Source;
    fn range_category(&self) -> &Self::Range;
    fn apply_object(&self, a: &ObjectOf<Self::Source>) -> Result<ObjectOf<Self::Range>>;
    fn apply_morphism(&self, f: &MorphismOf<Self::Source>) -> Result<MorphismOf<Self::Range>>;
}

/// A reference to a functor is the same functor (so that
/// [`OppositeFunctor`] and [`Composite`] can borrow one).
impl<F: Functor + ?Sized> Functor for &F {
    type Source = F::Source;
    type Range = F::Range;
    fn source_category(&self) -> &F::Source {
        (**self).source_category()
    }
    fn range_category(&self) -> &F::Range {
        (**self).range_category()
    }
    fn apply_object(&self, a: &ObjectOf<F::Source>) -> Result<ObjectOf<F::Range>> {
        (**self).apply_object(a)
    }
    fn apply_morphism(&self, f: &MorphismOf<F::Source>) -> Result<MorphismOf<F::Range>> {
        (**self).apply_morphism(f)
    }
}

/// The source category of a functor.
pub type SourceOf<F> = <F as Functor>::Source;
/// The range category of a functor.
pub type RangeOf<F> = <F as Functor>::Range;

/// The identity functor of a category.
#[derive(Clone, Debug, PartialEq)]
pub struct IdentityFunctor<C>(pub C);

impl<C: Category> Functor for IdentityFunctor<C> {
    type Source = C;
    type Range = C;
    fn source_category(&self) -> &C {
        &self.0
    }
    fn range_category(&self) -> &C {
        &self.0
    }
    fn apply_object(&self, a: &C::Object) -> Result<C::Object> {
        Ok(a.clone())
    }
    fn apply_morphism(&self, f: &C::Morphism) -> Result<C::Morphism> {
        Ok(f.clone())
    }
}

/// `F ; G`, first `F` and then `G` (CAP's `PreCompose(F, G)`).
#[derive(Clone, Debug)]
pub struct Composite<F, G> {
    first: F,
    second: G,
}

impl<F: Functor, G: Functor<Source = F::Range>> Composite<F, G> {
    /// [`Error::CategoryMismatch`] unless the range category of `first` is
    /// the source category of `second`.
    pub fn new(first: F, second: G) -> Result<Self>
    where
        F::Range: PartialEq,
    {
        if first.range_category() != second.source_category() {
            return Err(Error::CategoryMismatch);
        }
        Ok(Self { first, second })
    }
    pub fn first(&self) -> &F {
        &self.first
    }
    pub fn second(&self) -> &G {
        &self.second
    }
}

impl<F: Functor, G: Functor<Source = F::Range>> Functor for Composite<F, G> {
    type Source = F::Source;
    type Range = G::Range;
    fn source_category(&self) -> &F::Source {
        self.first.source_category()
    }
    fn range_category(&self) -> &G::Range {
        self.second.range_category()
    }
    fn apply_object(&self, a: &ObjectOf<F::Source>) -> Result<ObjectOf<G::Range>> {
        self.second.apply_object(&self.first.apply_object(a)?)
    }
    fn apply_morphism(&self, f: &MorphismOf<F::Source>) -> Result<MorphismOf<G::Range>> {
        self.second.apply_morphism(&self.first.apply_morphism(f)?)
    }
}

/// `F^op: C^op → D^op`, the same action on objects and morphisms. A
/// functor preserves a colimit iff its opposite preserves the
/// corresponding limit, which is how [`crate::check::preserves_colimit`]
/// is checked.
pub struct OppositeFunctor<F: Functor> {
    functor: F,
    source: Opposite<F::Source>,
    range: Opposite<F::Range>,
}

impl<F: Functor> OppositeFunctor<F>
where
    F::Source: Clone,
    F::Range: Clone,
{
    pub fn new(functor: F) -> Self {
        let source = Opposite(functor.source_category().clone());
        let range = Opposite(functor.range_category().clone());
        Self {
            functor,
            source,
            range,
        }
    }
}

impl<F: Functor + Clone> Clone for OppositeFunctor<F>
where
    F::Source: Clone,
    F::Range: Clone,
{
    fn clone(&self) -> Self {
        Self {
            functor: self.functor.clone(),
            source: self.source.clone(),
            range: self.range.clone(),
        }
    }
}

impl<F: Functor> Functor for OppositeFunctor<F> {
    type Source = Opposite<F::Source>;
    type Range = Opposite<F::Range>;
    fn source_category(&self) -> &Self::Source {
        &self.source
    }
    fn range_category(&self) -> &Self::Range {
        &self.range
    }
    fn apply_object(&self, a: &ObjectOf<F::Source>) -> Result<ObjectOf<F::Range>> {
        self.functor.apply_object(a)
    }
    fn apply_morphism(&self, f: &MorphismOf<F::Source>) -> Result<MorphismOf<F::Range>> {
        self.functor.apply_morphism(f)
    }
}

/// A natural transformation `η: F ⇒ G` between functors `C → D`: a
/// component `η_a: F a → G a` for each object `a`, with `F f ; η_b = η_a ;
/// G f` for every `f: a → b`.
pub trait NaturalTransformation {
    type SourceFunctor: Functor;
    type RangeFunctor: Functor<Source = SourceOf<Self::SourceFunctor>, Range = RangeOf<Self::SourceFunctor>>;
    fn source_functor(&self) -> &Self::SourceFunctor;
    fn range_functor(&self) -> &Self::RangeFunctor;
    /// `η_a` (CAP's `ApplyNaturalTransformation`).
    fn component(
        &self,
        a: &ObjectOf<SourceOf<Self::SourceFunctor>>,
    ) -> Result<MorphismOf<RangeOf<Self::SourceFunctor>>>;
}

/// The source category of a natural transformation's functors.
pub type DomainOf<N> = SourceOf<<N as NaturalTransformation>::SourceFunctor>;
/// The range category of a natural transformation's functors.
pub type CodomainOf<N> = RangeOf<<N as NaturalTransformation>::SourceFunctor>;

/// `id_F: F ⇒ F`, with identity components.
#[derive(Clone, Debug)]
pub struct IdentityTransformation<F>(pub F);

impl<F: Functor> NaturalTransformation for IdentityTransformation<F> {
    type SourceFunctor = F;
    type RangeFunctor = F;
    fn source_functor(&self) -> &F {
        &self.0
    }
    fn range_functor(&self) -> &F {
        &self.0
    }
    fn component(&self, a: &ObjectOf<F::Source>) -> Result<MorphismOf<F::Range>> {
        let fa = self.0.apply_object(a)?;
        Ok(self.0.range_category().identity_morphism(&fa))
    }
}

/// `α ; β: F ⇒ H` for `α: F ⇒ G` and `β: G ⇒ H`, with components `α_a ;
/// β_a` (CAP's `VerticalPreCompose`). The types say that `α` ends at a
/// functor of the type where `β` starts; that it is the same functor is
/// the caller's to ensure, as functors cannot be compared in general. With
/// different functors the components may not compose (an error) or the
/// composite may not be natural, which [`crate::check::naturality`]
/// reports, but neither is certain.
#[derive(Clone, Debug)]
pub struct VerticalComposite<A, B> {
    first: A,
    second: B,
}

impl<A, B> VerticalComposite<A, B>
where
    A: NaturalTransformation,
    B: NaturalTransformation<SourceFunctor = A::RangeFunctor>,
{
    pub fn new(first: A, second: B) -> Self {
        Self { first, second }
    }
}

impl<A, B> NaturalTransformation for VerticalComposite<A, B>
where
    A: NaturalTransformation,
    B: NaturalTransformation<SourceFunctor = A::RangeFunctor>,
    B::RangeFunctor: Functor<Source = DomainOf<A>, Range = CodomainOf<A>>,
{
    type SourceFunctor = A::SourceFunctor;
    type RangeFunctor = B::RangeFunctor;
    fn source_functor(&self) -> &A::SourceFunctor {
        self.first.source_functor()
    }
    fn range_functor(&self) -> &B::RangeFunctor {
        self.second.range_functor()
    }
    fn component(&self, a: &ObjectOf<DomainOf<A>>) -> Result<MorphismOf<CodomainOf<A>>> {
        let d = self.first.source_functor().range_category();
        d.pre_compose(&self.first.component(a)?, &self.second.component(a)?)
    }
}

/// `η ; H: F ; H ⇒ G ; H` for `η: F ⇒ G` (between functors `C → D`) and
/// `H: D → E`, with components `H(η_a)` (CAP's
/// `PostWhiskering`/`WhiskerRight`). It is natural: `H(F f) ; H(η_b) =
/// H(F f ; η_b) = H(η_a ; G f) = H(η_a) ; H(G f)`.
pub struct PostWhiskering<N: NaturalTransformation, H> {
    transformation: N,
    source: Composite<N::SourceFunctor, H>,
    range: Composite<N::RangeFunctor, H>,
}

impl<N, H> PostWhiskering<N, H>
where
    N: NaturalTransformation,
    N::SourceFunctor: Clone,
    N::RangeFunctor: Clone,
    H: Functor<Source = CodomainOf<N>> + Clone,
    CodomainOf<N>: PartialEq,
{
    pub fn new(transformation: N, functor: H) -> Result<Self> {
        let source = Composite::new(transformation.source_functor().clone(), functor.clone())?;
        let range = Composite::new(transformation.range_functor().clone(), functor)?;
        Ok(Self {
            transformation,
            source,
            range,
        })
    }
}

impl<N, H> NaturalTransformation for PostWhiskering<N, H>
where
    N: NaturalTransformation,
    H: Functor<Source = CodomainOf<N>>,
{
    type SourceFunctor = Composite<N::SourceFunctor, H>;
    type RangeFunctor = Composite<N::RangeFunctor, H>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.source
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.range
    }
    fn component(&self, a: &ObjectOf<DomainOf<N>>) -> Result<MorphismOf<H::Range>> {
        self.source
            .second()
            .apply_morphism(&self.transformation.component(a)?)
    }
}

/// `K ; η: K ; F ⇒ K ; G` for `K: B → C` and `η: F ⇒ G` (between
/// functors `C → D`), with components `η_{K a}` (CAP's
/// `PreWhiskering`/`WhiskerLeft`); natural as an instance of the
/// naturality of `η` at `K f`. With [`PostWhiskering`] and
/// [`VerticalComposite`] it gives the horizontal composite: `α * β = (α ;
/// H) ; (G ; β)` for `α: F ⇒ G` and `β: H ⇒ K`.
pub struct PreWhiskering<K, N: NaturalTransformation> {
    transformation: N,
    source: Composite<K, N::SourceFunctor>,
    range: Composite<K, N::RangeFunctor>,
}

impl<K, N> PreWhiskering<K, N>
where
    N: NaturalTransformation,
    N::SourceFunctor: Clone,
    N::RangeFunctor: Clone,
    K: Functor<Range = DomainOf<N>> + Clone,
    DomainOf<N>: PartialEq,
{
    pub fn new(functor: K, transformation: N) -> Result<Self> {
        let source = Composite::new(functor.clone(), transformation.source_functor().clone())?;
        let range = Composite::new(functor, transformation.range_functor().clone())?;
        Ok(Self {
            transformation,
            source,
            range,
        })
    }
}

impl<K, N> NaturalTransformation for PreWhiskering<K, N>
where
    N: NaturalTransformation,
    K: Functor<Range = DomainOf<N>>,
{
    type SourceFunctor = Composite<K, N::SourceFunctor>;
    type RangeFunctor = Composite<K, N::RangeFunctor>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.source
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.range
    }
    fn component(&self, a: &ObjectOf<K::Source>) -> Result<MorphismOf<CodomainOf<N>>> {
        let ka = self.source.first().apply_object(a)?;
        self.transformation.component(&ka)
    }
}
