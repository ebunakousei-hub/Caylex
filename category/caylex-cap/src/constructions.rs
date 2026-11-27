//! Categories built from categories (CAP's category constructors): the
//! product category `C × D` (CAP's `ProductCategory`) and the slice
//! category `C/X` (CAP's `SliceCategory`, Catlab's `SliceCat`), with the
//! coslice `X/C` as the opposite of the slice of the opposite. Their
//! universal constructions are computed from those of the categories they
//! are built from, and the projections, the diagonal and the forgetful
//! functors relate them.
//!
//! **Product category.** Objects and morphisms are pairs, everything
//! componentwise: a cone of `C × D` is a limit iff both components are
//! (`Hom((a, b), (a', b')) = Hom(a, a') × Hom(b, b')`, so `Φ_T` is the
//! product of the two `Φ`), and colimits likewise.
//!
//! **Slice category.** An object is a morphism `a: A → X`, a morphism `a →
//! b` is a morphism `m: A → B` of `C` with `m ; b = a`. Its terminal
//! object is `id_X`, its products are the wide pullbacks over `X` (`a_1 ×_X
//! … ×_X a_k`), and its equalizers and fiber products are those of `C`
//! (the legs of a cone over a diagram of `C/X` commute over `X` as soon as
//! one of them does). Colimits are those of `C`, with the morphism to `X`
//! induced by the cocone of the objects: the forgetful functor `C/X → C`
//! creates colimits. Objects are compared with `==` of the morphisms of
//! `C`, which must agree with [`Category::is_equal_for_morphisms`] (it does
//! for every category of this crate).
use crate::category::{Category, FiniteHomSets, FiniteObjects, Opposite};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};

/// The product category `C × D`.
#[derive(Clone, Debug, PartialEq)]
pub struct ProductCategory<C, D>(pub C, pub D);

/// Splits a cone of `C × D` into its two components.
fn split<O1: Clone, O2: Clone, M1: Clone, M2: Clone>(
    cone: &Cone<(O1, O2), (M1, M2)>,
) -> (Cone<O1, M1>, Cone<O2, M2>) {
    (
        Cone {
            vertex: cone.vertex.0.clone(),
            legs: cone.legs.iter().map(|l| l.0.clone()).collect(),
        },
        Cone {
            vertex: cone.vertex.1.clone(),
            legs: cone.legs.iter().map(|l| l.1.clone()).collect(),
        },
    )
}

/// Joins two cones with as many legs into a cone of `C × D`.
fn join<O1, O2, M1, M2>(
    first: Cone<O1, M1>,
    second: Cone<O2, M2>,
) -> Result<Cone<(O1, O2), (M1, M2)>> {
    if first.legs.len() != second.legs.len() {
        return Err(Error::WrongLength {
            what: "legs of the second component",
            expected: first.legs.len(),
            actual: second.legs.len(),
        });
    }
    Ok(Cone {
        vertex: (first.vertex, second.vertex),
        legs: first.legs.into_iter().zip(second.legs).collect(),
    })
}

fn firsts<A: Clone, B>(pairs: &[(A, B)]) -> Vec<A> {
    pairs.iter().map(|p| p.0.clone()).collect()
}
fn seconds<A, B: Clone>(pairs: &[(A, B)]) -> Vec<B> {
    pairs.iter().map(|p| p.1.clone()).collect()
}

impl<C: Category, D: Category> Category for ProductCategory<C, D> {
    type Object = (C::Object, D::Object);
    type Morphism = (C::Morphism, D::Morphism);
    fn source(&self, f: &Self::Morphism) -> Self::Object {
        (self.0.source(&f.0), self.1.source(&f.1))
    }
    fn range(&self, f: &Self::Morphism) -> Self::Object {
        (self.0.range(&f.0), self.1.range(&f.1))
    }
    fn identity_morphism(&self, a: &Self::Object) -> Self::Morphism {
        (
            self.0.identity_morphism(&a.0),
            self.1.identity_morphism(&a.1),
        )
    }
    fn pre_compose(&self, f: &Self::Morphism, g: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.pre_compose(&f.0, &g.0)?,
            self.1.pre_compose(&f.1, &g.1)?,
        ))
    }
    fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
        self.0.is_equal_for_morphisms(&f.0, &g.0) && self.1.is_equal_for_morphisms(&f.1, &g.1)
    }
    fn is_well_defined_object(&self, a: &Self::Object) -> bool {
        self.0.is_well_defined_object(&a.0) && self.1.is_well_defined_object(&a.1)
    }
    fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool {
        self.0.is_well_defined_morphism(&f.0) && self.1.is_well_defined_morphism(&f.1)
    }
}

impl<C: FiniteHomSets, D: FiniteHomSets> FiniteHomSets for ProductCategory<C, D> {
    /// The pairs, the first component slowest; [`Error::LimitExceeded`] if
    /// there are more than `limit` (or either factor has more).
    fn morphisms(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        limit: usize,
    ) -> Result<Vec<Self::Morphism>> {
        let first = self.0.morphisms(&a.0, &b.0, limit)?;
        let second = self.1.morphisms(&a.1, &b.1, limit)?;
        if first
            .len()
            .checked_mul(second.len())
            .is_none_or(|n| n > limit)
        {
            return Err(Error::LimitExceeded { limit });
        }
        Ok(first
            .iter()
            .flat_map(|f| second.iter().map(move |g| (f.clone(), g.clone())))
            .collect())
    }
}

impl<C: FiniteObjects, D: FiniteObjects> FiniteObjects for ProductCategory<C, D> {
    fn objects(&self) -> Vec<Self::Object> {
        let second = self.1.objects();
        self.0
            .objects()
            .into_iter()
            .flat_map(|a| second.iter().map(move |b| (a.clone(), b.clone())))
            .collect()
    }
}

impl<C: HasTerminalObject, D: HasTerminalObject> HasTerminalObject for ProductCategory<C, D> {
    fn terminal_object(&self) -> Result<Self::Object> {
        Ok((self.0.terminal_object()?, self.1.terminal_object()?))
    }
    fn universal_morphism_into_terminal_object(
        &self,
        t: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.universal_morphism_into_terminal_object(&t.0, &a.0)?,
            self.1.universal_morphism_into_terminal_object(&t.1, &a.1)?,
        ))
    }
}

impl<C: HasInitialObject, D: HasInitialObject> HasInitialObject for ProductCategory<C, D> {
    fn initial_object(&self) -> Result<Self::Object> {
        Ok((self.0.initial_object()?, self.1.initial_object()?))
    }
    fn universal_morphism_from_initial_object(
        &self,
        i: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.universal_morphism_from_initial_object(&i.0, &a.0)?,
            self.1.universal_morphism_from_initial_object(&i.1, &a.1)?,
        ))
    }
}

/// The limit and colimit traits of `C × D`, componentwise: the cone of each
/// factor, joined, and the universal morphism of each component.
macro_rules! componentwise {
    ($trait:ident, $make:ident, $input:ty, $universal:ident, $tau:ty) => {
        impl<C: $trait, D: $trait> $trait for ProductCategory<C, D> {
            fn $make(&self, input: $input) -> Result<ConeOf<Self>> {
                join(self.0.$make(&firsts(input))?, self.1.$make(&seconds(input))?)
            }
            fn $universal(
                &self,
                input: $input,
                cone: &ConeOf<Self>,
                tau: $tau,
            ) -> Result<Self::Morphism> {
                let (first, second) = split(cone);
                Ok((
                    self.0.$universal(&firsts(input), &first, &componentwise!(@first tau))?,
                    self.1.$universal(&seconds(input), &second, &componentwise!(@second tau))?,
                ))
            }
        }
    };
    (@first $tau:ident) => { $tau.0 };
    (@second $tau:ident) => { $tau.1 };
}

impl<C: HasDirectProducts, D: HasDirectProducts> HasDirectProducts for ProductCategory<C, D> {
    fn direct_product(&self, factors: &[Self::Object]) -> Result<ConeOf<Self>> {
        join(
            self.0.direct_product(&firsts(factors))?,
            self.1.direct_product(&seconds(factors))?,
        )
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split(product);
        Ok((
            self.0
                .universal_morphism_into_direct_product(&first, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_into_direct_product(&second, &test.1, &seconds(tau))?,
        ))
    }
}

impl<C: HasCoproducts, D: HasCoproducts> HasCoproducts for ProductCategory<C, D> {
    fn coproduct(&self, cofactors: &[Self::Object]) -> Result<ConeOf<Self>> {
        join(
            self.0.coproduct(&firsts(cofactors))?,
            self.1.coproduct(&seconds(cofactors))?,
        )
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split(coproduct);
        Ok((
            self.0
                .universal_morphism_from_coproduct(&first, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_from_coproduct(&second, &test.1, &seconds(tau))?,
        ))
    }
}

componentwise!(
    HasEqualizers,
    equalizer,
    &[Self::Morphism],
    universal_morphism_into_equalizer,
    &Self::Morphism
);
componentwise!(
    HasCoequalizers,
    coequalizer,
    &[Self::Morphism],
    universal_morphism_from_coequalizer,
    &Self::Morphism
);

impl<C: HasFiberProducts, D: HasFiberProducts> HasFiberProducts for ProductCategory<C, D> {
    fn fiber_product(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        join(
            self.0.fiber_product(&firsts(diagram))?,
            self.1.fiber_product(&seconds(diagram))?,
        )
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Self::Morphism],
        fiber_product: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split(fiber_product);
        Ok((
            self.0
                .universal_morphism_into_fiber_product(&firsts(diagram), &first, &firsts(tau))?,
            self.1.universal_morphism_into_fiber_product(
                &seconds(diagram),
                &second,
                &seconds(tau),
            )?,
        ))
    }
}

impl<C: HasPushouts, D: HasPushouts> HasPushouts for ProductCategory<C, D> {
    fn pushout(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        join(
            self.0.pushout(&firsts(diagram))?,
            self.1.pushout(&seconds(diagram))?,
        )
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Self::Morphism],
        pushout: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split(pushout);
        Ok((
            self.0
                .universal_morphism_from_pushout(&firsts(diagram), &first, &firsts(tau))?,
            self.1
                .universal_morphism_from_pushout(&seconds(diagram), &second, &seconds(tau))?,
        ))
    }
}

impl<C: IsomorphismTests, D: IsomorphismTests> IsomorphismTests for ProductCategory<C, D> {
    fn is_monomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        Ok(self.0.is_monomorphism(&f.0)? && self.1.is_monomorphism(&f.1)?)
    }
    fn is_epimorphism(&self, f: &Self::Morphism) -> Result<bool> {
        Ok(self.0.is_epimorphism(&f.0)? && self.1.is_epimorphism(&f.1)?)
    }
    fn is_isomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        Ok(self.0.is_isomorphism(&f.0)? && self.1.is_isomorphism(&f.1)?)
    }
    fn inverse(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((self.0.inverse(&f.0)?, self.1.inverse(&f.1)?))
    }
}

/// The projection `C × D → C`.
#[derive(Clone, Debug, PartialEq)]
pub struct FirstProjection<C, D>(pub ProductCategory<C, D>);

impl<C: Category, D: Category> Functor for FirstProjection<C, D> {
    type Source = ProductCategory<C, D>;
    type Range = C;
    fn source_category(&self) -> &ProductCategory<C, D> {
        &self.0
    }
    fn range_category(&self) -> &C {
        &self.0.0
    }
    fn apply_object(&self, a: &(C::Object, D::Object)) -> Result<C::Object> {
        Ok(a.0.clone())
    }
    fn apply_morphism(&self, f: &(C::Morphism, D::Morphism)) -> Result<C::Morphism> {
        Ok(f.0.clone())
    }
}

/// The projection `C × D → D`.
#[derive(Clone, Debug, PartialEq)]
pub struct SecondProjection<C, D>(pub ProductCategory<C, D>);

impl<C: Category, D: Category> Functor for SecondProjection<C, D> {
    type Source = ProductCategory<C, D>;
    type Range = D;
    fn source_category(&self) -> &ProductCategory<C, D> {
        &self.0
    }
    fn range_category(&self) -> &D {
        &self.0.1
    }
    fn apply_object(&self, a: &(C::Object, D::Object)) -> Result<D::Object> {
        Ok(a.1.clone())
    }
    fn apply_morphism(&self, f: &(C::Morphism, D::Morphism)) -> Result<D::Morphism> {
        Ok(f.1.clone())
    }
}

/// The diagonal `C → C × C`, `a ↦ (a, a)`.
#[derive(Clone, Debug, PartialEq)]
pub struct DiagonalFunctor<C> {
    source: C,
    range: ProductCategory<C, C>,
}

impl<C: Category + Clone> DiagonalFunctor<C> {
    pub fn new(category: C) -> Self {
        Self {
            range: ProductCategory(category.clone(), category.clone()),
            source: category,
        }
    }
}

impl<C: Category> Functor for DiagonalFunctor<C> {
    type Source = C;
    type Range = ProductCategory<C, C>;
    fn source_category(&self) -> &C {
        &self.source
    }
    fn range_category(&self) -> &ProductCategory<C, C> {
        &self.range
    }
    fn apply_object(&self, a: &C::Object) -> Result<(C::Object, C::Object)> {
        Ok((a.clone(), a.clone()))
    }
    fn apply_morphism(&self, f: &C::Morphism) -> Result<(C::Morphism, C::Morphism)> {
        Ok((f.clone(), f.clone()))
    }
}

/// The slice category `C/X` (see the module documentation).
#[derive(Clone, Debug, PartialEq)]
pub struct SliceCategory<C: Category> {
    category: C,
    base: C::Object,
}

/// A morphism `m: a → b` of a slice category: `m: A → B` with `m ; b = a`,
/// for objects `a: A → X` and `b: B → X`.
#[derive(Clone, Debug, PartialEq)]
pub struct SliceMorphism<M> {
    source: M,
    morphism: M,
    range: M,
}

impl<M> SliceMorphism<M> {
    /// The object it starts at, `a: A → X`.
    pub fn source_object(&self) -> &M {
        &self.source
    }
    /// The morphism `m: A → B` of the underlying category.
    pub fn morphism(&self) -> &M {
        &self.morphism
    }
    /// The object it ends at, `b: B → X`.
    pub fn range_object(&self) -> &M {
        &self.range
    }
}

/// The coslice category `X/C`: objects the morphisms `X → A`, the opposite
/// of the slice of `C^op` over `X`.
pub type CosliceCategory<C> = Opposite<SliceCategory<Opposite<C>>>;

impl<C: Category> SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    pub fn new(category: C, base: C::Object) -> Self {
        Self { category, base }
    }
    /// `X/C`, as the opposite of `C^op/X`.
    pub fn coslice(category: C, base: C::Object) -> CosliceCategory<C> {
        Opposite(SliceCategory::new(Opposite(category), base))
    }
    pub fn category(&self) -> &C {
        &self.category
    }
    pub fn base(&self) -> &C::Object {
        &self.base
    }
    /// The morphism `m: a → b` ([`Error::NotADiagram`] unless `a` and `b`
    /// are objects and `m ; b = a`).
    pub fn morphism(
        &self,
        a: &C::Morphism,
        m: &C::Morphism,
        b: &C::Morphism,
    ) -> Result<SliceMorphism<C::Morphism>> {
        let f = SliceMorphism {
            source: a.clone(),
            morphism: m.clone(),
            range: b.clone(),
        };
        if !self.is_well_defined_morphism(&f) {
            return Err(Error::NotADiagram);
        }
        Ok(f)
    }
    /// A morphism of the slice, unchecked: callers know that `m ; b = a`.
    fn over(&self, a: &C::Morphism, m: C::Morphism, b: &C::Morphism) -> SliceMorphism<C::Morphism> {
        debug_assert!(
            self.category
                .pre_compose(&m, b)
                .is_ok_and(|mb| self.category.is_equal_for_morphisms(&mb, a))
        );
        SliceMorphism {
            source: a.clone(),
            morphism: m,
            range: b.clone(),
        }
    }
    /// Whether every morphism goes into the base.
    fn check_objects(&self, objects: &[C::Morphism]) -> Result<()> {
        if objects.iter().any(|a| !self.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined("object of the slice category"));
        }
        Ok(())
    }
    /// The underlying morphisms of some morphisms of the slice.
    fn underlying(morphisms: &[SliceMorphism<C::Morphism>]) -> Vec<C::Morphism> {
        morphisms.iter().map(|f| f.morphism.clone()).collect()
    }
}

impl<C: Category> Category for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    type Object = C::Morphism;
    type Morphism = SliceMorphism<C::Morphism>;
    fn source(&self, f: &Self::Morphism) -> C::Morphism {
        f.source.clone()
    }
    fn range(&self, f: &Self::Morphism) -> C::Morphism {
        f.range.clone()
    }
    fn identity_morphism(&self, a: &C::Morphism) -> Self::Morphism {
        SliceMorphism {
            source: a.clone(),
            morphism: self.category.identity_morphism(&self.category.source(a)),
            range: a.clone(),
        }
    }
    fn pre_compose(&self, f: &Self::Morphism, g: &Self::Morphism) -> Result<Self::Morphism> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        Ok(SliceMorphism {
            source: f.source.clone(),
            morphism: self.category.pre_compose(&f.morphism, &g.morphism)?,
            range: g.range.clone(),
        })
    }
    fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
        f.source == g.source
            && f.range == g.range
            && self
                .category
                .is_equal_for_morphisms(&f.morphism, &g.morphism)
    }
    /// A well-defined morphism of `C` into the base.
    fn is_well_defined_object(&self, a: &C::Morphism) -> bool {
        self.category.is_well_defined_morphism(a) && self.category.range(a) == self.base
    }
    /// Its objects are, `m: A → B`, and `m ; b = a`.
    fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool {
        let c = &self.category;
        self.is_well_defined_object(&f.source)
            && self.is_well_defined_object(&f.range)
            && c.is_well_defined_morphism(&f.morphism)
            && c.source(&f.morphism) == c.source(&f.source)
            && c.range(&f.morphism) == c.source(&f.range)
            && c.pre_compose(&f.morphism, &f.range)
                .is_ok_and(|mb| c.is_equal_for_morphisms(&mb, &f.source))
    }
}

impl<C: FiniteHomSets> FiniteHomSets for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The listed `m: A → B` of `C` with `m ; b = a`, in their order; the
    /// limit applies to the listing of `C`.
    fn morphisms(
        &self,
        a: &C::Morphism,
        b: &C::Morphism,
        limit: usize,
    ) -> Result<Vec<Self::Morphism>> {
        self.check_objects(&[a.clone(), b.clone()])?;
        let c = &self.category;
        let mut out = Vec::new();
        for m in c.morphisms(&c.source(a), &c.source(b), limit)? {
            if c.is_equal_for_morphisms(&c.pre_compose(&m, b)?, a) {
                out.push(self.over(a, m, b));
            }
        }
        Ok(out)
    }
}

impl<C: Category> HasTerminalObject for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// `id_X`.
    fn terminal_object(&self) -> Result<C::Morphism> {
        Ok(self.category.identity_morphism(&self.base))
    }
    /// `a` itself, as `a ; id_X = a`.
    fn universal_morphism_into_terminal_object(
        &self,
        t: &C::Morphism,
        a: &C::Morphism,
    ) -> Result<Self::Morphism> {
        if *t != self.terminal_object()? {
            return Err(Error::NotWellDefined("terminal object"));
        }
        self.check_objects(std::slice::from_ref(a))?;
        Ok(self.over(a, a.clone(), t))
    }
}

impl<C: HasFiberProducts> HasDirectProducts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The wide pullback `a_1 ×_X … ×_X a_k` with `p_1 ; a_1` to `X`, its
    /// projections the legs; `id_X` for no factors.
    fn direct_product(&self, factors: &[C::Morphism]) -> Result<ConeOf<Self>> {
        self.check_objects(factors)?;
        if factors.is_empty() {
            return Ok(Cone {
                vertex: self.terminal_object()?,
                legs: Vec::new(),
            });
        }
        let pullback = self.category.fiber_product(factors)?;
        let vertex = self.category.pre_compose(&pullback.legs[0], &factors[0])?;
        let legs = pullback
            .legs
            .into_iter()
            .zip(factors)
            .map(|(p, a)| self.over(&vertex, p, a))
            .collect();
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &C::Morphism,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.check_objects(std::slice::from_ref(test))?;
        if tau.len() != product.legs.len()
            || tau
                .iter()
                .zip(&product.legs)
                .any(|(t, l)| t.source != *test || t.range != l.range)
        {
            return Err(Error::NotACone);
        }
        if product.legs.is_empty() {
            return self.universal_morphism_into_terminal_object(&product.vertex, test);
        }
        let factors: Vec<C::Morphism> = product.legs.iter().map(|l| l.range.clone()).collect();
        let pullback = Cone {
            vertex: self.category.source(&product.vertex),
            legs: Self::underlying(&product.legs),
        };
        let u = self.category.universal_morphism_into_fiber_product(
            &factors,
            &pullback,
            &Self::underlying(tau),
        )?;
        Ok(self.over(test, u, &product.vertex))
    }
}

impl<C: HasEqualizers> HasEqualizers for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The equalizer `e: E → A` of `C`, over `X` by `e ; a`.
    fn equalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !self.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let equalizer = self.category.equalizer(&Self::underlying(morphisms))?;
        let e = &equalizer.legs[0];
        let vertex = self.category.pre_compose(e, &first.source)?;
        Ok(Cone {
            legs: vec![self.over(&vertex, e.clone(), &first.source)],
            vertex,
        })
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Self::Morphism],
        equalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let leg = equalizer.legs.first().ok_or(Error::NotACone)?;
        if morphisms.first().is_some_and(|f| tau.range != f.source) {
            return Err(Error::NotACone);
        }
        let underlying = Cone {
            vertex: self.category.source(&equalizer.vertex),
            legs: vec![leg.morphism.clone()],
        };
        let u = self.category.universal_morphism_into_equalizer(
            &Self::underlying(morphisms),
            &underlying,
            &tau.morphism,
        )?;
        Ok(self.over(&tau.source, u, &equalizer.vertex))
    }
}

impl<C: HasFiberProducts> HasFiberProducts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The fiber product `P` of the underlying cospan, over `X` by `p_1 ;
    /// a_1`.
    fn fiber_product(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| f.range != first.range) {
            return Err(Error::NotADiagram);
        }
        let pullback = self.category.fiber_product(&Self::underlying(diagram))?;
        let vertex = self
            .category
            .pre_compose(&pullback.legs[0], &first.source)?;
        let legs = pullback
            .legs
            .into_iter()
            .zip(diagram)
            .map(|(p, f)| self.over(&vertex, p, &f.source))
            .collect();
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Self::Morphism],
        fiber_product: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let test = tau
            .first()
            .map(|t| t.source.clone())
            .ok_or(Error::NotACone)?;
        if tau.len() != diagram.len()
            || tau
                .iter()
                .zip(diagram)
                .any(|(t, f)| t.source != test || t.range != f.source)
        {
            return Err(Error::NotACone);
        }
        let underlying = Cone {
            vertex: self.category.source(&fiber_product.vertex),
            legs: Self::underlying(&fiber_product.legs),
        };
        let u = self.category.universal_morphism_into_fiber_product(
            &Self::underlying(diagram),
            &underlying,
            &Self::underlying(tau),
        )?;
        Ok(self.over(&test, u, &fiber_product.vertex))
    }
}

impl<C: HasInitialObject> HasInitialObject for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// `0 → X`.
    fn initial_object(&self) -> Result<C::Morphism> {
        let c = &self.category;
        c.universal_morphism_from_initial_object(&c.initial_object()?, &self.base)
    }
    /// `!: 0 → A`, over `X` as `! ; a = !` by initiality.
    fn universal_morphism_from_initial_object(
        &self,
        i: &C::Morphism,
        a: &C::Morphism,
    ) -> Result<Self::Morphism> {
        if *i != self.initial_object()? {
            return Err(Error::NotWellDefined("initial object"));
        }
        self.check_objects(std::slice::from_ref(a))?;
        let c = &self.category;
        let m = c.universal_morphism_from_initial_object(&c.source(i), &c.source(a))?;
        Ok(self.over(i, m, a))
    }
}

impl<C: HasCoproducts> HasCoproducts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// `∐ A_i` with `[a_i]` to `X` (for no cofactors, `0 → X`), the
    /// injections the legs.
    fn coproduct(&self, cofactors: &[C::Morphism]) -> Result<ConeOf<Self>> {
        self.check_objects(cofactors)?;
        let c = &self.category;
        let sum = c.coproduct(&cofactors.iter().map(|a| c.source(a)).collect::<Vec<_>>())?;
        let vertex = c.universal_morphism_from_coproduct(&sum, &self.base, cofactors)?;
        let legs = sum
            .legs
            .into_iter()
            .zip(cofactors)
            .map(|(i, a)| self.over(a, i, &vertex))
            .collect();
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &C::Morphism,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.check_objects(std::slice::from_ref(test))?;
        if tau.len() != coproduct.legs.len()
            || tau
                .iter()
                .zip(&coproduct.legs)
                .any(|(t, l)| t.range != *test || t.source != l.source)
        {
            return Err(Error::NotACone);
        }
        let c = &self.category;
        let sum = Cone {
            vertex: c.source(&coproduct.vertex),
            legs: Self::underlying(&coproduct.legs),
        };
        let u =
            c.universal_morphism_from_coproduct(&sum, &c.source(test), &Self::underlying(tau))?;
        Ok(self.over(&coproduct.vertex, u, test))
    }
}

impl<C: HasCoequalizers> HasCoequalizers for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The coequalizer `q: B → Q` of `C`, over `X` by the morphism `Q → X`
    /// that `b` induces (`m_i ; b = a` for every `m_i`).
    fn coequalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !self.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let c = &self.category;
        let underlying = Self::underlying(morphisms);
        let coequalizer = c.coequalizer(&underlying)?;
        let vertex =
            c.universal_morphism_from_coequalizer(&underlying, &coequalizer, &first.range)?;
        let q = coequalizer.legs.into_iter().next().ok_or(Error::NotACone)?;
        Ok(Cone {
            legs: vec![self.over(&first.range, q, &vertex)],
            vertex,
        })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Self::Morphism],
        coequalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let leg = coequalizer.legs.first().ok_or(Error::NotACone)?;
        if morphisms.first().is_some_and(|f| tau.source != f.range) {
            return Err(Error::NotACone);
        }
        let c = &self.category;
        let underlying = Cone {
            vertex: c.source(&coequalizer.vertex),
            legs: vec![leg.morphism.clone()],
        };
        let u = c.universal_morphism_from_coequalizer(
            &Self::underlying(morphisms),
            &underlying,
            &tau.morphism,
        )?;
        Ok(self.over(&coequalizer.vertex, u, &tau.range))
    }
}

impl<C: HasPushouts> HasPushouts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The pushout `Q` of the underlying span, over `X` by the morphism that
    /// the cocone of the `b_i` induces (`m_i ; b_i = a` for every `i`).
    fn pushout(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| f.source != first.source) {
            return Err(Error::NotADiagram);
        }
        let c = &self.category;
        let underlying = Self::underlying(diagram);
        let pushout = c.pushout(&underlying)?;
        let ranges: Vec<C::Morphism> = diagram.iter().map(|f| f.range.clone()).collect();
        let vertex = c.universal_morphism_from_pushout(&underlying, &pushout, &ranges)?;
        let legs = pushout
            .legs
            .into_iter()
            .zip(&ranges)
            .map(|(i, b)| self.over(b, i, &vertex))
            .collect();
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Self::Morphism],
        pushout: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let test = tau
            .first()
            .map(|t| t.range.clone())
            .ok_or(Error::NotACone)?;
        if tau.len() != diagram.len()
            || tau
                .iter()
                .zip(diagram)
                .any(|(t, f)| t.range != test || t.source != f.range)
        {
            return Err(Error::NotACone);
        }
        let c = &self.category;
        let underlying = Cone {
            vertex: c.source(&pushout.vertex),
            legs: Self::underlying(&pushout.legs),
        };
        let u = c.universal_morphism_from_pushout(
            &Self::underlying(diagram),
            &underlying,
            &Self::underlying(tau),
        )?;
        Ok(self.over(&pushout.vertex, u, &test))
    }
}

impl<C: IsomorphismTests> IsomorphismTests for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// Monomorphisms of `C/X` are those of `C`: the forgetful functor
    /// preserves and reflects kernel pairs (fiber products are computed in
    /// `C`).
    fn is_monomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.category.is_monomorphism(&f.morphism)
    }
    /// Epimorphisms likewise, by cokernel pairs (pushouts are computed in
    /// `C`).
    fn is_epimorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.category.is_epimorphism(&f.morphism)
    }
    fn is_isomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.category.is_isomorphism(&f.morphism)
    }
    /// `m⁻¹: b → a`, over `X` as `m⁻¹ ; a = m⁻¹ ; m ; b = b`.
    fn inverse(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        let m = self.category.inverse(&f.morphism)?;
        Ok(self.over(&f.range, m, &f.source))
    }
}

/// The forgetful functor `C/X → C`, `(a: A → X) ↦ A`. It creates colimits
/// and connected limits, and takes the terminal object `id_X` to `X`.
#[derive(Clone, Debug, PartialEq)]
pub struct SliceForgetful<C: Category>(pub SliceCategory<C>);

impl<C: Category> Functor for SliceForgetful<C>
where
    C::Morphism: PartialEq,
{
    type Source = SliceCategory<C>;
    type Range = C;
    fn source_category(&self) -> &SliceCategory<C> {
        &self.0
    }
    fn range_category(&self) -> &C {
        &self.0.category
    }
    fn apply_object(&self, a: &C::Morphism) -> Result<C::Object> {
        self.0.check_objects(std::slice::from_ref(a))?;
        Ok(self.0.category.source(a))
    }
    fn apply_morphism(&self, f: &SliceMorphism<C::Morphism>) -> Result<C::Morphism> {
        Ok(f.morphism.clone())
    }
}
