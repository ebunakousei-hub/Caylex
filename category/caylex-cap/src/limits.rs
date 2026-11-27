//! Universal constructions as capabilities of a category, with their
//! universal morphisms, the duality given by [`Opposite`], and derivations
//! of constructions from others (as CAP derives operations from the ones
//! a category implements).
//!
//! A limit is returned as a [`Cone`]: its vertex and its legs (the
//! projections, or the embedding of an equalizer). The universal morphism
//! takes the computed cone back, as CAP's `…WithGiven…` operations do, so
//! nothing is recomputed, and it checks that the test morphisms form a cone
//! ([`Error::NotACone`] otherwise). Colimits are cones with the legs
//! pointing into the vertex (cocones).
//!
//! **Functoriality.** The `…_on_morphisms` and `…_functorial` operations
//! (CAP's `…WithGiven…` forms) take the computed cones of their source and
//! range too, and check what they read of them: one leg where one is due,
//! one morphism per leg, and the ends of the morphisms. They take the
//! morphisms and legs to be well defined, as `source`, `range` and
//! `pre_compose` do: checking that would read each of them in full
//! ([`Category::is_well_defined_morphism`] reads every image of a finite
//! map, and the naturality squares of a natural map), which made them up
//! to 4.5 times as slow when measured (finite sets; 2.4 times for
//! `C`-sets, 1.6 to 1.9 times for direct sums of matrices).
//!
//! **Duality.** A limit in `C^op` is a colimit in `C`: a terminal object of
//! `C^op` is an initial object of `C`, a product a coproduct, an equalizer a
//! coequalizer, a fiber product a pushout (and conversely). So each
//! capability of `C` implements its dual for `Opposite<C>` below, with the
//! same objects, the same morphisms, and the same universal morphisms.
use crate::category::{Category, Opposite};
use crate::error::{Error, Result};

/// A cone over a diagram (legs out of `vertex`) or a cocone under it (legs
/// into `vertex`).
#[derive(Clone, Debug, PartialEq)]
pub struct Cone<O, M> {
    pub vertex: O,
    pub legs: Vec<M>,
}

/// The cone type of a category.
pub type ConeOf<C> = Cone<<C as Category>::Object, <C as Category>::Morphism>;

/// CAP's `TerminalObject` and `UniversalMorphismIntoTerminalObject`.
pub trait HasTerminalObject: Category {
    fn terminal_object(&self) -> Result<Self::Object>;
    /// The unique morphism `a → 1`.
    fn universal_morphism_into_terminal_object(
        &self,
        terminal: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism>;
}

/// CAP's `InitialObject` and `UniversalMorphismFromInitialObject`.
pub trait HasInitialObject: Category {
    fn initial_object(&self) -> Result<Self::Object>;
    /// The unique morphism `0 → a`.
    fn universal_morphism_from_initial_object(
        &self,
        initial: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism>;
}

/// CAP's `DirectProduct`, `ProjectionInFactorOfDirectProduct` and
/// `UniversalMorphismIntoDirectProduct`, for finite lists of factors (the
/// empty product is a terminal object).
pub trait HasDirectProducts: Category {
    /// The product `Π factors` with its projections.
    fn direct_product(&self, factors: &[Self::Object]) -> Result<ConeOf<Self>>;
    /// For `tau[i]: T → factors[i]`, the unique `u: T → Π factors` with
    /// `u ; π_i = tau[i]` for every `i`. `test` is `T` (needed when there
    /// are no factors).
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// `f_1 × … × f_k: Π A_i → Π B_i` for `f_i: A_i → B_i` (CAP's
    /// `DirectProductOnMorphismsWithGivenDirectProducts`), `source` and
    /// `range` the product cones of the `A_i` and of the `B_i`: the
    /// universal morphism of `(π_i ; f_i)` into `range`, so that `(f_i) ;
    /// π'_i = π_i ; f_i`. [`Error::WrongLength`] unless there is one
    /// morphism per leg of each cone, [`Error::NotADiagram`] unless `f_i`
    /// goes from the `i`-th factor of `source` to that of `range`; then the
    /// errors of the universal morphism, which checks `range`. The
    /// morphisms and the legs are taken to be well defined, as `source`,
    /// `range` and `pre_compose` take them (see the module documentation).
    /// The default derives it so; a category may compute it directly.
    fn direct_product_on_morphisms(
        &self,
        source: &ConeOf<Self>,
        morphisms: &[Self::Morphism],
        range: &ConeOf<Self>,
    ) -> Result<Self::Morphism> {
        check_on_morphisms(self, &source.legs, morphisms, &range.legs, Side::Out)?;
        let tau = source
            .legs
            .iter()
            .zip(morphisms)
            .map(|(p, f)| self.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        self.universal_morphism_into_direct_product(range, &source.vertex, &tau)
    }
}

/// CAP's `Coproduct`, `InjectionOfCofactorOfCoproduct` and
/// `UniversalMorphismFromCoproduct`.
pub trait HasCoproducts: Category {
    /// The coproduct `∐ cofactors` with its injections.
    fn coproduct(&self, cofactors: &[Self::Object]) -> Result<ConeOf<Self>>;
    /// For `tau[i]: cofactors[i] → T`, the unique `u: ∐ cofactors → T`
    /// with `ι_i ; u = tau[i]`.
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// `f_1 + … + f_k: ∐ A_i → ∐ B_i` for `f_i: A_i → B_i` (CAP's
    /// `CoproductOnMorphismsWithGivenCoproducts`), the universal morphism
    /// of `(f_i ; ι'_i)` out of `source`, so that `ι_i ; (f_i) = f_i ;
    /// ι'_i`; errors as for [`HasDirectProducts::direct_product_on_morphisms`]
    /// (`f_i` from the `i`-th cofactor of `source` to that of `range`).
    fn coproduct_on_morphisms(
        &self,
        source: &ConeOf<Self>,
        morphisms: &[Self::Morphism],
        range: &ConeOf<Self>,
    ) -> Result<Self::Morphism> {
        check_on_morphisms(self, &source.legs, morphisms, &range.legs, Side::In)?;
        let tau = morphisms
            .iter()
            .zip(&range.legs)
            .map(|(f, i)| self.pre_compose(f, i))
            .collect::<Result<Vec<_>>>()?;
        self.universal_morphism_from_coproduct(source, &range.vertex, &tau)
    }
}

/// CAP's `Equalizer`, `EmbeddingOfEqualizer` and
/// `UniversalMorphismIntoEqualizer`, of a non-empty family of parallel
/// morphisms `A → B`. The cone has one leg, the embedding `E → A`.
pub trait HasEqualizers: Category {
    fn equalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>>;
    /// For `tau: T → A` with `tau ; f` the same for every `f` in
    /// `morphisms`, the unique `u: T → E` with `u ; e = tau`.
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Self::Morphism],
        equalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The morphism `E → E'` between the equalizers of `f_i: A → B` and
    /// `f'_i: A' → B'` induced by `mu: A → A'` (CAP's
    /// `EqualizerFunctorialWithGivenEqualizers`): the universal morphism of
    /// `e ; mu` into `E'`, so that `u ; e' = e ; mu`. It exists when `e ;
    /// mu` equalizes the `f'_i`, as when `f_i ; nu = mu ; f'_i` for some
    /// `nu: B → B'`; otherwise [`Error::NotACone`]. [`Error::WrongLength`]
    /// unless each cone has one leg, [`Error::NotADiagram`] unless `mu`
    /// goes from `A = range(e)` to `A' = range(e')`. Of the families, only
    /// the `f'_i` are read, by the universal morphism (which checks them
    /// against `e'`); the equalizer of the `f_i` is given.
    fn equalizer_functorial(
        &self,
        source: (&[Self::Morphism], &ConeOf<Self>),
        mu: &Self::Morphism,
        range: (&[Self::Morphism], &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        let (e, e2) = (single_leg(source.1)?, single_leg(range.1)?);
        if self.source(mu) != self.range(e) || self.range(mu) != self.range(e2) {
            return Err(Error::NotADiagram);
        }
        self.universal_morphism_into_equalizer(range.0, range.1, &self.pre_compose(e, mu)?)
    }
}

/// CAP's `Coequalizer`, `ProjectionOntoCoequalizer` and
/// `UniversalMorphismFromCoequalizer`, of a non-empty family of parallel
/// morphisms `A → B`. The cocone has one leg, the projection `B → Q`.
pub trait HasCoequalizers: Category {
    fn coequalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>>;
    /// For `tau: B → T` with `f ; tau` the same for every `f`, the unique
    /// `u: Q → T` with `q ; u = tau`.
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Self::Morphism],
        coequalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The morphism `Q → Q'` between the coequalizers of `f_i: A → B` and
    /// `f'_i: A' → B'` induced by `nu: B → B'` (CAP's
    /// `CoequalizerFunctorialWithGivenCoequalizers`): the universal
    /// morphism of `nu ; q'` out of `Q`, so that `q ; u = nu ; q'`; the dual
    /// of [`HasEqualizers::equalizer_functorial`], with its errors
    /// ([`Error::NotADiagram`] unless `nu` goes from `B = source(q)` to `B'
    /// = source(q')`).
    fn coequalizer_functorial(
        &self,
        source: (&[Self::Morphism], &ConeOf<Self>),
        nu: &Self::Morphism,
        range: (&[Self::Morphism], &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        let (q, q2) = (single_leg(source.1)?, single_leg(range.1)?);
        if self.source(nu) != self.source(q) || self.range(nu) != self.source(q2) {
            return Err(Error::NotADiagram);
        }
        self.universal_morphism_from_coequalizer(source.0, source.1, &self.pre_compose(nu, q2)?)
    }
}

/// CAP's `FiberProduct`, `ProjectionInFactorOfFiberProduct` and
/// `UniversalMorphismIntoFiberProduct`, of a non-empty family `f_i: A_i →
/// B` with a common range.
pub trait HasFiberProducts: Category {
    fn fiber_product(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>>;
    /// For `tau[i]: T → A_i` with `tau[i] ; f_i` the same for every `i`, the
    /// unique `u: T → P` with `u ; p_i = tau[i]`.
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Self::Morphism],
        fiber_product: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// The morphism `P → P'` between the fiber products of `f_i: A_i → B`
    /// and `f'_i: A'_i → B'` induced by `mu_i: A_i → A'_i` (CAP's
    /// `FiberProductFunctorialWithGivenFiberProducts`): the universal
    /// morphism of `(p_i ; mu_i)` into `P'`, so that `u ; p'_i = p_i ;
    /// mu_i`. It exists when the `p_i ; mu_i ; f'_i` agree, as when `f_i ;
    /// nu = mu_i ; f'_i` for some `nu: B → B'`; otherwise
    /// [`Error::NotACone`]. The other errors are those of
    /// [`HasDirectProducts::direct_product_on_morphisms`] (`mu_i` from the
    /// range of `p_i` to that of `p'_i`), then those of the universal
    /// morphism (which checks the cospan `f'_i` against `range.1`).
    fn fiber_product_functorial(
        &self,
        source: (&[Self::Morphism], &ConeOf<Self>),
        mu: &[Self::Morphism],
        range: (&[Self::Morphism], &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        check_on_morphisms(self, &source.1.legs, mu, &range.1.legs, Side::Out)?;
        let tau = source
            .1
            .legs
            .iter()
            .zip(mu)
            .map(|(p, m)| self.pre_compose(p, m))
            .collect::<Result<Vec<_>>>()?;
        self.universal_morphism_into_fiber_product(range.0, range.1, &tau)
    }
}

/// CAP's `Pushout`, `InjectionOfCofactorOfPushout` and
/// `UniversalMorphismFromPushout`, of a non-empty family `f_i: A → B_i`
/// with a common source.
pub trait HasPushouts: Category {
    fn pushout(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>>;
    /// For `tau[i]: B_i → T` with `f_i ; tau[i]` the same for every `i`, the
    /// unique `u: Q → T` with `ι_i ; u = tau[i]`.
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Self::Morphism],
        pushout: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// The morphism `Q → Q'` between the pushouts of `f_i: A → B_i` and
    /// `f'_i: A' → B'_i` induced by `nu_i: B_i → B'_i` (CAP's
    /// `PushoutFunctorialWithGivenPushouts`): the universal morphism of
    /// `(nu_i ; ι'_i)` out of `Q`; the dual of
    /// [`HasFiberProducts::fiber_product_functorial`], with its errors
    /// (`nu_i` from the source of `ι_i` to that of `ι'_i`).
    fn pushout_functorial(
        &self,
        source: (&[Self::Morphism], &ConeOf<Self>),
        nu: &[Self::Morphism],
        range: (&[Self::Morphism], &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        check_on_morphisms(self, &source.1.legs, nu, &range.1.legs, Side::In)?;
        let tau = nu
            .iter()
            .zip(&range.1.legs)
            .map(|(n, i)| self.pre_compose(n, i))
            .collect::<Result<Vec<_>>>()?;
        self.universal_morphism_from_pushout(source.0, source.1, &tau)
    }
}

/// Monomorphisms, epimorphisms, isomorphisms and inverses.
pub trait IsomorphismTests: Category {
    fn is_monomorphism(&self, f: &Self::Morphism) -> Result<bool>;
    fn is_epimorphism(&self, f: &Self::Morphism) -> Result<bool>;
    fn is_isomorphism(&self, f: &Self::Morphism) -> Result<bool>;
    /// The inverse of an isomorphism ([`Error::NotInvertible`] otherwise).
    fn inverse(&self, f: &Self::Morphism) -> Result<Self::Morphism>;
}

/// Whether legs point out of the vertex (limits) or into it (colimits).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Out,
    In,
}

/// [`Error::NotWellDefined`] unless every morphism is well defined: the
/// first check of an operation that calls `source`, `range` and
/// `pre_compose` on what it is given (those of [`crate::FiniteCategory`]
/// index its tables), where the check is cheap next to the operation (not
/// in the `…_on_morphisms` and `…_functorial` operations, see the module
/// documentation).
pub(crate) fn defined<'a, C, I>(c: &C, morphisms: I) -> Result<()>
where
    C: Category + ?Sized,
    C::Morphism: 'a,
    I: IntoIterator<Item = &'a C::Morphism>,
{
    if morphisms.into_iter().all(|f| c.is_well_defined_morphism(f)) {
        Ok(())
    } else {
        Err(Error::NotWellDefined("morphism"))
    }
}

/// The checks of the `…_on_morphisms` and `…_functorial` operations of
/// families: one morphism per leg of each cone ([`Error::WrongLength`]),
/// the `i`-th going from the `i`-th end of the source cone to that of the
/// range cone ([`Error::NotADiagram`]); the ends are the ranges of the legs
/// for limits, their sources for colimits. The morphisms are taken to be
/// well defined, as by `source` and `range` (see [`defined`]).
pub(crate) fn check_on_morphisms<C: Category + ?Sized>(
    c: &C,
    source: &[C::Morphism],
    morphisms: &[C::Morphism],
    range: &[C::Morphism],
    side: Side,
) -> Result<()> {
    if source.len() != morphisms.len() {
        return Err(Error::WrongLength {
            what: "morphisms (one per leg of the source cone)",
            expected: source.len(),
            actual: morphisms.len(),
        });
    }
    if range.len() != morphisms.len() {
        return Err(Error::WrongLength {
            what: "legs of the range cone (one per morphism)",
            expected: morphisms.len(),
            actual: range.len(),
        });
    }
    let end = |l: &C::Morphism| match side {
        Side::Out => c.range(l),
        Side::In => c.source(l),
    };
    if source
        .iter()
        .zip(morphisms)
        .zip(range)
        .any(|((s, f), r)| c.source(f) != end(s) || c.range(f) != end(r))
    {
        return Err(Error::NotADiagram);
    }
    Ok(())
}

/// The two legs of a kernel pair or a cokernel pair
/// ([`Error::WrongLength`] for any other number of legs).
pub(crate) fn two_legs<O, M>(cone: &Cone<O, M>) -> Result<(&M, &M)> {
    match cone.legs.as_slice() {
        [p, q] => Ok((p, q)),
        legs => Err(Error::WrongLength {
            what: "legs of a cone with two legs",
            expected: 2,
            actual: legs.len(),
        }),
    }
}

/// The only leg of an (co)equalizer or (co)kernel cone
/// ([`Error::WrongLength`] for any other number of legs).
pub(crate) fn single_leg<O, M>(cone: &Cone<O, M>) -> Result<&M> {
    match cone.legs.as_slice() {
        [leg] => Ok(leg),
        legs => Err(Error::WrongLength {
            what: "legs of a cone with one leg",
            expected: 1,
            actual: legs.len(),
        }),
    }
}

// Duality: each construction of `C` is the dual construction of `C^op`.

impl<C: HasInitialObject> HasTerminalObject for Opposite<C> {
    fn terminal_object(&self) -> Result<Self::Object> {
        self.0.initial_object()
    }
    fn universal_morphism_into_terminal_object(
        &self,
        terminal: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism> {
        self.0.universal_morphism_from_initial_object(terminal, a)
    }
}
impl<C: HasTerminalObject> HasInitialObject for Opposite<C> {
    fn initial_object(&self) -> Result<Self::Object> {
        self.0.terminal_object()
    }
    fn universal_morphism_from_initial_object(
        &self,
        initial: &Self::Object,
        a: &Self::Object,
    ) -> Result<Self::Morphism> {
        self.0.universal_morphism_into_terminal_object(initial, a)
    }
}
impl<C: HasCoproducts> HasDirectProducts for Opposite<C> {
    fn direct_product(&self, factors: &[Self::Object]) -> Result<ConeOf<Self>> {
        self.0.coproduct(factors)
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0.universal_morphism_from_coproduct(product, test, tau)
    }
}
impl<C: HasDirectProducts> HasCoproducts for Opposite<C> {
    fn coproduct(&self, cofactors: &[Self::Object]) -> Result<ConeOf<Self>> {
        self.0.direct_product(cofactors)
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_into_direct_product(coproduct, test, tau)
    }
}
impl<C: HasCoequalizers> HasEqualizers for Opposite<C> {
    fn equalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        self.0.coequalizer(morphisms)
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Self::Morphism],
        equalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_from_coequalizer(morphisms, equalizer, tau)
    }
}
impl<C: HasEqualizers> HasCoequalizers for Opposite<C> {
    fn coequalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        self.0.equalizer(morphisms)
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Self::Morphism],
        coequalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_into_equalizer(morphisms, coequalizer, tau)
    }
}
impl<C: HasPushouts> HasFiberProducts for Opposite<C> {
    fn fiber_product(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        self.0.pushout(diagram)
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Self::Morphism],
        fiber_product: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_from_pushout(diagram, fiber_product, tau)
    }
}
impl<C: HasFiberProducts> HasPushouts for Opposite<C> {
    fn pushout(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        self.0.fiber_product(diagram)
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Self::Morphism],
        pushout: &ConeOf<Self>,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_into_fiber_product(diagram, pushout, tau)
    }
}
impl<C: IsomorphismTests> IsomorphismTests for Opposite<C> {
    fn is_monomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.0.is_epimorphism(f)
    }
    fn is_epimorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.0.is_monomorphism(f)
    }
    fn is_isomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.0.is_isomorphism(f)
    }
    fn inverse(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        self.0.inverse(f)
    }
}

/// Derivations: constructions obtained from others, for any category that
/// has the ingredients (CAP's derived methods). A category may implement a
/// construction directly (usually faster); the tests check that both
/// agree.
pub mod derived {
    use super::*;

    /// A fiber product built as the equalizer of the composites `π_i ; f_i`
    /// out of the product `Π A_i`, with the data its universal morphism
    /// needs.
    #[derive(Clone, Debug)]
    pub struct FiberProductFromProduct<O, M> {
        /// The fiber product: the equalizer's object, legs `e ; π_i`.
        pub cone: Cone<O, M>,
        pub product: Cone<O, M>,
        /// The morphisms `π_i ; f_i: Π A_i → B` that are equalized.
        pub composites: Vec<M>,
        pub equalizer: Cone<O, M>,
    }

    /// `A_1 ×_B … ×_B A_k = Eq(π_1 ; f_1, …, π_k ; f_k) ⊆ Π A_i`. Proof: a
    /// cone `(tau_i: T → A_i)` over the cospan is exactly a morphism `T → Π
    /// A_i` (by the product) that equalizes the composites, hence exactly a
    /// morphism `T → Eq` (by the equalizer); so the equalizer, with legs
    /// `e ; π_i`, is the fiber product.
    pub fn fiber_product_from_product_and_equalizer<C>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<FiberProductFromProduct<C::Object, C::Morphism>>
    where
        C: HasDirectProducts + HasEqualizers,
    {
        cospan_range(c, diagram)?;
        let factors: Vec<C::Object> = diagram.iter().map(|f| c.source(f)).collect();
        let product = c.direct_product(&factors)?;
        let composites = product
            .legs
            .iter()
            .zip(diagram)
            .map(|(p, f)| c.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        let equalizer = c.equalizer(&composites)?;
        let e = single_leg(&equalizer)?;
        let legs = product
            .legs
            .iter()
            .map(|p| c.pre_compose(e, p))
            .collect::<Result<Vec<_>>>()?;
        Ok(FiberProductFromProduct {
            cone: Cone {
                vertex: equalizer.vertex.clone(),
                legs,
            },
            product,
            composites,
            equalizer,
        })
    }

    /// The universal morphism into the derived fiber product: into the
    /// product, then into the equalizer.
    pub fn universal_morphism_into_derived_fiber_product<C>(
        c: &C,
        derived: &FiberProductFromProduct<C::Object, C::Morphism>,
        test: &C::Object,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism>
    where
        C: HasDirectProducts + HasEqualizers,
    {
        let into_product = c.universal_morphism_into_direct_product(&derived.product, test, tau)?;
        c.universal_morphism_into_equalizer(&derived.composites, &derived.equalizer, &into_product)
    }

    /// The dual: a pushout as the coequalizer of `f_i ; ι_i` out of the
    /// coproduct, obtained by running the fiber-product derivation in the
    /// opposite category (so `product` holds the coproduct, `composites`
    /// the morphisms `f_i ; ι_i`, and `equalizer` their coequalizer).
    pub fn pushout_from_coproduct_and_coequalizer<C>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<FiberProductFromProduct<C::Object, C::Morphism>>
    where
        C: HasCoproducts + HasCoequalizers + Clone,
    {
        fiber_product_from_product_and_equalizer(&Opposite(c.clone()), diagram)
    }

    /// The universal morphism out of the derived pushout: out of the
    /// coequalizer, then out of the coproduct (the fiber-product one in the
    /// opposite category). For `tau[i]: B_i → T` with `f_i ; tau[i]` the
    /// same for every `i`, the unique `u: Q → T` with `ι_i ; u = tau[i]`.
    pub fn universal_morphism_from_derived_pushout<C>(
        c: &C,
        derived: &FiberProductFromProduct<C::Object, C::Morphism>,
        test: &C::Object,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism>
    where
        C: HasCoproducts + HasCoequalizers + Clone,
    {
        universal_morphism_into_derived_fiber_product(&Opposite(c.clone()), derived, test, tau)
    }

    /// `f: A → B` is a monomorphism iff the two projections of its kernel
    /// pair `A ×_B A` are equal. Proof: if `f` is mono, `p_1 ; f = p_2 ; f`
    /// gives `p_1 = p_2`; conversely, for `g ; f = h ; f` with `g, h: T →
    /// A`, the universal `u: T → A ×_B A` has `g = u ; p_1 = u ; p_2 = h`.
    pub fn is_monomorphism_by_kernel_pair<C: HasFiberProducts>(
        c: &C,
        f: &C::Morphism,
    ) -> Result<bool> {
        let pair = c.fiber_product(&[f.clone(), f.clone()])?;
        let (p, q) = two_legs(&pair)?;
        Ok(c.is_equal_for_morphisms(p, q))
    }

    /// `f` is an epimorphism iff the two injections of its cokernel pair
    /// `B ⊔_A B` are equal (the dual of the kernel pair).
    pub fn is_epimorphism_by_cokernel_pair<C: HasPushouts>(c: &C, f: &C::Morphism) -> Result<bool> {
        let pair = c.pushout(&[f.clone(), f.clone()])?;
        let (p, q) = two_legs(&pair)?;
        Ok(c.is_equal_for_morphisms(p, q))
    }

    /// The common range of a cospan.
    fn cospan_range<C: Category>(c: &C, diagram: &[C::Morphism]) -> Result<C::Object> {
        let first = diagram.first().ok_or(Error::WrongLength {
            what: "diagram",
            expected: 1,
            actual: 0,
        })?;
        let b = c.range(first);
        if diagram.iter().any(|f| c.range(f) != b) {
            return Err(Error::NotADiagram);
        }
        Ok(b)
    }
}
