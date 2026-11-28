//! Additive and abelian structure (CAP's `IsAdditiveCategory`,
//! `IsAbelianCategory`): hom-sets that are abelian groups with bilinear
//! composition, a zero object, direct sums (biproducts), kernels and
//! cokernels; and derivations of the finite limits and colimits, images
//! and homology from them.
//!
//! **Derivations.** In a preadditive category with direct sums and
//! kernels:
//! - the equalizer of `f_1, …, f_k: A → B` is the kernel of `d: A → B^{k−1}`,
//!   `d = ⟨f_1 − f_i⟩_{i≥2}`: `τ ; d = 0` iff `τ ; f_1 = τ ; f_i` for every
//!   `i`, so the cones over the parallel family are the morphisms killed
//!   by `d`, which are exactly those through its kernel;
//! - the fiber product of `f_i: A_i → B` is the kernel of `d: ⊕A_i →
//!   B^{k−1}`, `d = ⟨π_1 ; f_1 − π_i ; f_i⟩_{i≥2}`, with legs `ι ; π_i`: a
//!   cone `(τ_i)` is a morphism `⟨τ_i⟩: T → ⊕A_i` killed by `d`;
//! - dually, coequalizers and pushouts are cokernels;
//! - the image of `f` is the kernel of its cokernel projection `q`, `f`
//!   factoring through it by the kernel lift (as `f ; q = 0`): the image
//!   in an abelian category, and in any case the smallest kernel through
//!   which `f` factors (if `f` factors through `ker g`, then `f ; g = 0`,
//!   so `g = q ; h` and `ker q ⊆ ker g`);
//! - the homology of `A --α--> B --β--> C` with `α ; β = 0` is the
//!   cokernel of the kernel lift `A → ker β` of `α`.
//!
//! The derived universal morphisms take the computed cone back, as every
//! universal morphism here does, and recompute from the diagram what they
//! need (the direct sums and the morphism `d`): the cone alone does not
//! hold them, and recomputing them with the same operations on the same
//! arguments gives the same values.
use crate::category::{Category, Opposite};
use crate::error::{Error, Result};
use crate::limits::{Cone, ConeOf, Side, check_on_morphisms, single_leg};
use crate::structure::ImageFactorization;

/// Hom-sets that are abelian groups, with composition bilinear.
pub trait PreAdditive: Category {
    fn zero_morphism(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism>;
    /// `f + g` for parallel `f`, `g` ([`Error::NotParallel`] otherwise).
    fn addition_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    fn additive_inverse_for_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism>;
    /// `f − g`.
    fn subtraction_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let minus_g = self.additive_inverse_for_morphisms(g)?;
        self.addition_for_morphisms(f, &minus_g)
    }
    fn is_zero_for_morphisms(&self, f: &Self::Morphism) -> Result<bool> {
        let zero = self.zero_morphism(&self.source(f), &self.range(f))?;
        Ok(self.is_equal_for_morphisms(f, &zero))
    }
}

/// An object that is both initial and terminal.
pub trait HasZeroObject: Category {
    fn zero_object(&self) -> Result<Self::Object>;
    fn universal_morphism_into_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism>;
    fn universal_morphism_from_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism>;
}

/// A direct sum (biproduct): an object with projections `π_i` and
/// injections `ι_i`, `ι_i ; π_j = δ_ij` and `Σ_i π_i ; ι_i = id`.
#[derive(Clone, Debug, PartialEq)]
pub struct Biproduct<O, M> {
    pub vertex: O,
    pub projections: Vec<M>,
    pub injections: Vec<M>,
}

/// The biproduct type of a category.
pub type BiproductOf<C> = Biproduct<<C as Category>::Object, <C as Category>::Morphism>;

/// CAP's `DirectSum`, `ProjectionInFactorOfDirectSum`,
/// `InjectionOfCofactorOfDirectSum`, `UniversalMorphismIntoDirectSum` and
/// `UniversalMorphismFromDirectSum`.
pub trait HasDirectSums: PreAdditive {
    fn direct_sum(&self, summands: &[Self::Object]) -> Result<BiproductOf<Self>>;
    /// `⟨tau_i⟩: T → ⊕` for `tau_i: T → summand i`.
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// `[tau_i]: ⊕ → T` for `tau_i: summand i → T`.
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism>;
    /// `f_1 ⊕ … ⊕ f_k: ⊕ A_i → ⊕ B_i` for `f_i: A_i → B_i` (CAP's
    /// `DirectSumFunctorialWithGivenDirectSums`): the universal morphism of
    /// `(π_i ; f_i)` into `range`, so that `(f_i) ; π'_i = π_i ; f_i` (and
    /// `ι_i ; (f_i) = f_i ; ι'_i`). [`Error::WrongLength`] unless there is
    /// one morphism per projection of each sum, [`Error::NotADiagram`]
    /// unless `f_i` goes from summand `i` of `source` to that of `range`;
    /// then the errors of the universal morphism (which checks `range`).
    /// The injections are not read; the morphisms and projections are taken
    /// to be well defined (see [`crate::limits`]).
    fn direct_sum_functorial(
        &self,
        source: &BiproductOf<Self>,
        morphisms: &[Self::Morphism],
        range: &BiproductOf<Self>,
    ) -> Result<Self::Morphism> {
        check_on_morphisms(
            self,
            &source.projections,
            morphisms,
            &range.projections,
            Side::Out,
        )?;
        let tau = source
            .projections
            .iter()
            .zip(morphisms)
            .map(|(p, f)| self.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        self.universal_morphism_into_direct_sum(range, &source.vertex, &tau)
    }
}

/// CAP's `KernelObject`, `KernelEmbedding` and `KernelLift`.
pub trait HasKernels: PreAdditive {
    /// The kernel of `f: A → B`, as a cone with one leg, the embedding
    /// `ι: K → A`.
    fn kernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>>;
    /// For `tau: T → A` with `tau ; f = 0`, the unique `u: T → K` with
    /// `u ; ι = tau` ([`Error::NotACone`] if `tau ; f ≠ 0`).
    fn kernel_lift(
        &self,
        f: &Self::Morphism,
        kernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The morphism `ker f → ker f'` induced by `mu: A → A'`, for `f: A →
    /// B` and `f': A' → B'` (CAP's `KernelObjectFunctorialWithGivenKernelObjects`):
    /// the kernel lift of `ι ; mu`, so that `u ; ι' = ι ; mu`. It exists
    /// when `ι ; mu ; f' = 0`, as when `f ; nu = mu ; f'` for some `nu`;
    /// otherwise [`Error::NotACone`]. [`Error::WrongLength`] unless each
    /// kernel cone has one leg, [`Error::NotADiagram`] unless `ι` goes into
    /// `A`, `ι'` into `A'`, and `mu` from `A` to `A'`. The morphisms and
    /// legs are taken to be well defined (see [`crate::limits`]).
    fn kernel_object_functorial(
        &self,
        source: (&Self::Morphism, &ConeOf<Self>),
        mu: &Self::Morphism,
        range: (&Self::Morphism, &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        let (f, f2) = (source.0, range.0);
        let (iota, iota2) = (single_leg(source.1)?, single_leg(range.1)?);
        let (a, a2) = (self.source(f), self.source(f2));
        if self.range(iota) != a
            || self.range(iota2) != a2
            || self.source(mu) != a
            || self.range(mu) != a2
        {
            return Err(Error::NotADiagram);
        }
        self.kernel_lift(f2, range.1, &self.pre_compose(iota, mu)?)
    }
}

/// CAP's `CokernelObject`, `CokernelProjection` and `CokernelColift`.
pub trait HasCokernels: PreAdditive {
    /// The cokernel of `f: A → B`, as a cocone with one leg, the projection
    /// `q: B → Q`.
    fn cokernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>>;
    /// For `tau: B → T` with `f ; tau = 0`, the unique `u: Q → T` with
    /// `q ; u = tau` ([`Error::NotACone`] if `f ; tau ≠ 0`).
    fn cokernel_colift(
        &self,
        f: &Self::Morphism,
        cokernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The morphism `coker f → coker f'` induced by `nu: B → B'`, for `f: A
    /// → B` and `f': A' → B'` (CAP's
    /// `CokernelObjectFunctorialWithGivenCokernelObjects`): the cokernel
    /// colift of `nu ; q'`, so that `q ; u = nu ; q'`; the dual of
    /// [`HasKernels::kernel_object_functorial`], with its errors
    /// ([`Error::NotADiagram`] unless `q` goes out of `B`, `q'` out of
    /// `B'`, and `nu` from `B` to `B'`).
    fn cokernel_object_functorial(
        &self,
        source: (&Self::Morphism, &ConeOf<Self>),
        nu: &Self::Morphism,
        range: (&Self::Morphism, &ConeOf<Self>),
    ) -> Result<Self::Morphism> {
        let (f, f2) = (source.0, range.0);
        let (q, q2) = (single_leg(source.1)?, single_leg(range.1)?);
        let (b, b2) = (self.range(f), self.range(f2));
        if self.source(q) != b
            || self.source(q2) != b2
            || self.source(nu) != b
            || self.range(nu) != b2
        {
            return Err(Error::NotADiagram);
        }
        self.cokernel_colift(f, source.1, &self.pre_compose(nu, q2)?)
    }
}

/// Derived constructions (see the module documentation).
pub mod derived {
    use super::*;

    /// `d = ⟨f_1 − f_i⟩_{i≥2}: A → B^{k−1}` for a non-empty parallel family.
    pub fn differences<C: HasDirectSums>(c: &C, morphisms: &[C::Morphism]) -> Result<C::Morphism> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !c.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let (a, b) = (c.source(first), c.range(first));
        let sum = c.direct_sum(&vec![b; morphisms.len() - 1])?;
        let tau = morphisms[1..]
            .iter()
            .map(|f| c.subtraction_for_morphisms(first, f))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_into_direct_sum(&sum, &a, &tau)
    }
    /// `[f_1 − f_i]_{i≥2}: A^{k−1} → B`, the dual of [`differences`].
    pub fn codifferences<C: HasDirectSums>(
        c: &C,
        morphisms: &[C::Morphism],
    ) -> Result<C::Morphism> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !c.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let (a, b) = (c.source(first), c.range(first));
        let sum = c.direct_sum(&vec![a; morphisms.len() - 1])?;
        let tau = morphisms[1..]
            .iter()
            .map(|f| c.subtraction_for_morphisms(first, f))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_from_direct_sum(&sum, &b, &tau)
    }

    /// The equalizer as the kernel of [`differences`].
    pub fn equalizer<C: HasDirectSums + HasKernels>(
        c: &C,
        morphisms: &[C::Morphism],
    ) -> Result<ConeOf<C>> {
        c.kernel(&differences(c, morphisms)?)
    }
    /// Its universal morphism: the kernel lift (`tau ; d = 0` iff `tau`
    /// equalizes).
    pub fn universal_morphism_into_equalizer<C: HasDirectSums + HasKernels>(
        c: &C,
        morphisms: &[C::Morphism],
        equalizer: &ConeOf<C>,
        tau: &C::Morphism,
    ) -> Result<C::Morphism> {
        c.kernel_lift(&differences(c, morphisms)?, equalizer, tau)
    }
    /// The coequalizer as the cokernel of [`codifferences`].
    pub fn coequalizer<C: HasDirectSums + HasCokernels>(
        c: &C,
        morphisms: &[C::Morphism],
    ) -> Result<ConeOf<C>> {
        c.cokernel(&codifferences(c, morphisms)?)
    }
    pub fn universal_morphism_from_coequalizer<C: HasDirectSums + HasCokernels>(
        c: &C,
        morphisms: &[C::Morphism],
        coequalizer: &ConeOf<C>,
        tau: &C::Morphism,
    ) -> Result<C::Morphism> {
        c.cokernel_colift(&codifferences(c, morphisms)?, coequalizer, tau)
    }

    /// The direct sum of the sources of a cospan and `d = ⟨π_1 ; f_1 − π_i
    /// ; f_i⟩_{i≥2}` out of it.
    fn cospan_difference<C: HasDirectSums>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<(BiproductOf<C>, C::Morphism)> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        let b = c.range(first);
        if diagram.iter().any(|f| c.range(f) != b) {
            return Err(Error::NotADiagram);
        }
        let sources: Vec<C::Object> = diagram.iter().map(|f| c.source(f)).collect();
        let sum = c.direct_sum(&sources)?;
        let composites = sum
            .projections
            .iter()
            .zip(diagram)
            .map(|(p, f)| c.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        let d = differences(c, &composites)?;
        Ok((sum, d))
    }
    /// The fiber product as a kernel (see the module documentation).
    pub fn fiber_product<C: HasDirectSums + HasKernels>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<ConeOf<C>> {
        let (sum, d) = cospan_difference(c, diagram)?;
        let kernel = c.kernel(&d)?;
        let iota = single_leg(&kernel)?;
        let legs = sum
            .projections
            .iter()
            .map(|p| c.pre_compose(iota, p))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: kernel.vertex,
            legs,
        })
    }
    /// Its universal morphism: the kernel lift of `⟨tau_i⟩`. The kernel
    /// embedding is recovered from the legs as `⟨legs⟩`.
    pub fn universal_morphism_into_fiber_product<C: HasDirectSums + HasKernels>(
        c: &C,
        diagram: &[C::Morphism],
        fiber_product: &ConeOf<C>,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism> {
        let (sum, d) = cospan_difference(c, diagram)?;
        let test = tau.first().map(|t| c.source(t)).ok_or(Error::NotACone)?;
        if tau.len() != diagram.len() || tau.iter().any(|t| c.source(t) != test) {
            return Err(Error::NotACone);
        }
        let iota =
            c.universal_morphism_into_direct_sum(&sum, &fiber_product.vertex, &fiber_product.legs)?;
        let kernel = Cone {
            vertex: fiber_product.vertex.clone(),
            legs: vec![iota],
        };
        let into_sum = c.universal_morphism_into_direct_sum(&sum, &test, tau)?;
        c.kernel_lift(&d, &kernel, &into_sum)
    }

    /// The direct sum of the ranges of a span and `[f_1 ; ι_1 − f_i ;
    /// ι_i]_{i≥2}` into it.
    fn span_difference<C: HasDirectSums>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<(BiproductOf<C>, C::Morphism)> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        let a = c.source(first);
        if diagram.iter().any(|f| c.source(f) != a) {
            return Err(Error::NotADiagram);
        }
        let ranges: Vec<C::Object> = diagram.iter().map(|f| c.range(f)).collect();
        let sum = c.direct_sum(&ranges)?;
        let composites = diagram
            .iter()
            .zip(&sum.injections)
            .map(|(f, i)| c.pre_compose(f, i))
            .collect::<Result<Vec<_>>>()?;
        let d = codifferences(c, &composites)?;
        Ok((sum, d))
    }
    /// The pushout as a cokernel, legs `ι_i ; q`.
    pub fn pushout<C: HasDirectSums + HasCokernels>(
        c: &C,
        diagram: &[C::Morphism],
    ) -> Result<ConeOf<C>> {
        let (sum, d) = span_difference(c, diagram)?;
        let cokernel = c.cokernel(&d)?;
        let q = single_leg(&cokernel)?;
        let legs = sum
            .injections
            .iter()
            .map(|i| c.pre_compose(i, q))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: cokernel.vertex,
            legs,
        })
    }
    /// Its universal morphism: the cokernel colift of `[tau_i]`, the
    /// projection recovered as `[legs]`.
    pub fn universal_morphism_from_pushout<C: HasDirectSums + HasCokernels>(
        c: &C,
        diagram: &[C::Morphism],
        pushout: &ConeOf<C>,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism> {
        let (sum, d) = span_difference(c, diagram)?;
        let test = tau.first().map(|t| c.range(t)).ok_or(Error::NotACone)?;
        if tau.len() != diagram.len() || tau.iter().any(|t| c.range(t) != test) {
            return Err(Error::NotACone);
        }
        let q = c.universal_morphism_from_direct_sum(&sum, &pushout.vertex, &pushout.legs)?;
        let cokernel = Cone {
            vertex: pushout.vertex.clone(),
            legs: vec![q],
        };
        let from_sum = c.universal_morphism_from_direct_sum(&sum, &test, tau)?;
        c.cokernel_colift(&d, &cokernel, &from_sum)
    }

    /// The image of `f` as the kernel of its cokernel projection.
    pub fn image<C: HasKernels + HasCokernels>(
        c: &C,
        f: &C::Morphism,
    ) -> Result<ImageFactorization<C::Object, C::Morphism>> {
        let cokernel = c.cokernel(f)?;
        let q = single_leg(&cokernel)?;
        let kernel = c.kernel(q)?;
        let coastriction = c.kernel_lift(q, &kernel, f)?;
        // The kernel's vertex and embedding, moved out rather than copied.
        let Cone { vertex, legs } = kernel;
        let [embedding]: [C::Morphism; 1] =
            legs.try_into().map_err(|legs: Vec<_>| Error::WrongLength {
                what: "legs of a cone with one leg",
                expected: 1,
                actual: legs.len(),
            })?;
        Ok(ImageFactorization {
            image: vertex,
            coastriction,
            embedding,
        })
    }

    /// The homology `ker β / im α` of `A --α--> B --β--> C` with `α ; β =
    /// 0`: the kernel `K` of `β`, the lift `a: A → K` of `α`, and the
    /// cokernel of `a` (its vertex is the homology).
    #[derive(Clone, Debug)]
    pub struct Homology<O, M> {
        pub kernel: Cone<O, M>,
        pub lift: M,
        pub cokernel: Cone<O, M>,
    }
    pub fn homology<C: HasKernels + HasCokernels>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Homology<C::Object, C::Morphism>> {
        if !is_complex(c, alpha, beta)? {
            return Err(Error::NotWellDefined("a complex (α ; β ≠ 0)"));
        }
        homology_of_complex(c, alpha, beta)
    }
    /// Whether `α ; β = 0`.
    fn is_complex<C: PreAdditive>(c: &C, alpha: &C::Morphism, beta: &C::Morphism) -> Result<bool> {
        c.is_zero_for_morphisms(&c.pre_compose(alpha, beta)?)
    }
    /// [`homology`] of a pair already known to be a complex (`α ; β = 0`,
    /// not tested again): the kernel of `β`, the kernel lift of `α`, and
    /// its cokernel. Shared with the homology of chain complexes
    /// ([`crate::complexes`]), whose pairs are complexes by proof.
    pub(crate) fn homology_of_complex<C: HasKernels + HasCokernels>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Homology<C::Object, C::Morphism>> {
        let kernel = c.kernel(beta)?;
        let lift = c.kernel_lift(beta, &kernel, alpha)?;
        let cokernel = c.cokernel(&lift)?;
        Ok(Homology {
            kernel,
            lift,
            cokernel,
        })
    }
    /// Whether an object is a zero object: its identity is zero.
    pub fn is_zero_object<C: PreAdditive>(c: &C, a: &C::Object) -> Result<bool> {
        c.is_zero_for_morphisms(&c.identity_morphism(a))
    }
    /// Whether `A --α--> B --β--> C` is exact at `B`: a complex with zero
    /// homology. The composite `α ; β` is formed and tested once: once it
    /// is zero, [`homology`] would form and test it again with the same
    /// result, so its homology is taken directly.
    pub fn is_exact<C: HasKernels + HasCokernels>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<bool> {
        if !is_complex(c, alpha, beta)? {
            return Ok(false);
        }
        let h = homology_of_complex(c, alpha, beta)?;
        is_zero_object(c, &h.cokernel.vertex)
    }
}

// Duality: a kernel of `C^op` is a cokernel of `C`, the projections of a
// direct sum of `C^op` are the injections of `C`, and the group structure
// of the hom-sets is the same.

impl<C: PreAdditive> PreAdditive for Opposite<C> {
    fn zero_morphism(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism> {
        self.0.zero_morphism(b, a)
    }
    fn addition_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0.addition_for_morphisms(f, g)
    }
    fn additive_inverse_for_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        self.0.additive_inverse_for_morphisms(f)
    }
    fn subtraction_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0.subtraction_for_morphisms(f, g)
    }
    fn is_zero_for_morphisms(&self, f: &Self::Morphism) -> Result<bool> {
        self.0.is_zero_for_morphisms(f)
    }
}

impl<C: HasZeroObject> HasZeroObject for Opposite<C> {
    fn zero_object(&self) -> Result<Self::Object> {
        self.0.zero_object()
    }
    fn universal_morphism_into_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism> {
        self.0.universal_morphism_from_zero_object(a)
    }
    fn universal_morphism_from_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism> {
        self.0.universal_morphism_into_zero_object(a)
    }
}

/// The same biproduct with projections and injections exchanged.
fn dual<O: Clone, M: Clone>(sum: &Biproduct<O, M>) -> Biproduct<O, M> {
    Biproduct {
        vertex: sum.vertex.clone(),
        projections: sum.injections.clone(),
        injections: sum.projections.clone(),
    }
}

impl<C: HasDirectSums> HasDirectSums for Opposite<C> {
    fn direct_sum(&self, summands: &[Self::Object]) -> Result<BiproductOf<Self>> {
        let sum = self.0.direct_sum(summands)?;
        Ok(Biproduct {
            vertex: sum.vertex,
            projections: sum.injections,
            injections: sum.projections,
        })
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_from_direct_sum(&dual(sum), test, tau)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        self.0
            .universal_morphism_into_direct_sum(&dual(sum), test, tau)
    }
}

impl<C: HasCokernels> HasKernels for Opposite<C> {
    fn kernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>> {
        self.0.cokernel(f)
    }
    fn kernel_lift(
        &self,
        f: &Self::Morphism,
        kernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0.cokernel_colift(f, kernel, tau)
    }
}

impl<C: HasKernels> HasCokernels for Opposite<C> {
    fn cokernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>> {
        self.0.kernel(f)
    }
    fn cokernel_colift(
        &self,
        f: &Self::Morphism,
        cokernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        self.0.kernel_lift(f, cokernel, tau)
    }
}
