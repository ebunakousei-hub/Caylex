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
//! product of the two `Φ`), and colimits likewise. So are the limits and
//! colimits of finite diagrams, kernels, cokernels and direct sums (with the
//! componentwise group structure on the hom-sets, composition is bilinear
//! as it is in each component), images (a monomorphism of `C × D` is a
//! pair of monomorphisms, so the subobjects of `(a, b)` are the pairs of
//! subobjects, ordered componentwise), lifts (a lift of a pair is a pair of
//! lifts), exponentials and the subobject classifier (the product of two
//! toposes is one) with the Heyting algebras of subobjects, and the
//! monoidal structures of two monoidal categories (the associators, unitors
//! and braidings are pairs, and every axiom is an equation of pairs).
//!
//! **Slice category.** An object is a morphism `a: A → X`, a morphism `a →
//! b` is a morphism `m: A → B` of `C` with `m ; b = a`. Its terminal
//! object is `id_X`, its products are the wide pullbacks over `X` (`a_1 ×_X
//! … ×_X a_k`), and its equalizers and fiber products are those of `C`
//! (the legs of a cone over a diagram of `C/X` commute over `X` as soon as
//! one of them does). The limit of a finite diagram is the limit in `C` of
//! the diagram with `X` added and an edge `a_v: A_v → X` from every object,
//! its leg to `X` the vertex (a cone over `D` from `t: T → X` is a cone
//! over that diagram from `T` with leg `t` to `X`, and conversely). Colimits
//! are those of `C`, with the morphism to `X` induced by the cocone of the
//! objects: the forgetful functor `C/X → C` creates colimits. Images are
//! those of `C` (the monomorphisms of `C/X` are those of `C`, and a
//! factorization `m = k ; n` in `C` is one over `X`, as `k ; n ; b = m ; b`),
//! and so is the Heyting algebra of the subobjects of `b: B → X`, which is
//! that of `B`.
//!
//! The slice has no [`crate::HasLifts`]: a lift in `C` is one over `X`, but
//! a colift `l: B → C` with `beta ; l = alpha` need not be (it is when
//! `beta` is an epimorphism). In `FinSets/2`, with `a = ∅`, `b = [1]: 1 → 2`,
//! `c = id_2` and the empty `alpha: a → c` and `beta: a → b`, the colift of
//! the finite sets sends the point of `B` to `0`, so it is no morphism `b →
//! c`, but the point sent to `1` is a colift over `2`. [`crate::ByListing`]
//! gives lifts and colifts of any slice whose hom-sets can be listed.
//!
//! **Checks.** Objects are compared with `==` of the morphisms of `C`,
//! which must agree with [`Category::is_equal_for_morphisms`] (it does for
//! every category of this crate). The ends of a morphism of a slice are
//! objects over one base, so one comparison of objects of `C` tells a
//! morphism of another slice: the constructions, the universal morphisms,
//! the isomorphism tests, images, subobjects and the forgetful functor
//! refuse one ([`Error::NotWellDefined`]); composition needs no such check,
//! as composable morphisms share an end. They also check that the
//! morphisms form the diagram they need, which `C` cannot see (morphisms
//! parallel in `C` need not be parallel in `C/X`; [`Error::NotParallel`],
//! [`Error::NotADiagram`]). The universal morphisms take the computed cone
//! back and check that the morphism of `C` they obtain is one of the slice
//! (`u ; b = a`, one composite in `C`): a cone that is not the computed one
//! gives [`Error::NotWellDefined`] rather than a morphism that is not over
//! `X`. A cone of `C` with a wrong number of legs is [`Error::WrongLength`].
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
};
use crate::category::{Category, FiniteHomSets, FiniteObjects, Opposite};
use crate::diagrams::{Diagram, DiagramOf, HasFiniteColimits, HasFiniteLimits};
use crate::duality::{
    DaggerCategory, DaggerMonoidalCategory, DaggerSymmetricMonoidalCategory, PivotalCategory,
    RigidMonoidalCategory, SphericalCategory,
};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
    single_leg,
};
use crate::monoidal::{
    BraidedMonoidalCategory, ClosedMonoidalCategory, MonoidalCategory, SymmetricMonoidalCategory,
};
use crate::structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};
use crate::subobjects::HasSubobjectLattice;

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

/// Splits a direct sum of `C × D` into its two components.
fn split_sum<O1: Clone, O2: Clone, M1: Clone, M2: Clone>(
    sum: &Biproduct<(O1, O2), (M1, M2)>,
) -> (Biproduct<O1, M1>, Biproduct<O2, M2>) {
    (
        Biproduct {
            vertex: sum.vertex.0.clone(),
            projections: firsts(&sum.projections),
            injections: firsts(&sum.injections),
        },
        Biproduct {
            vertex: sum.vertex.1.clone(),
            projections: seconds(&sum.projections),
            injections: seconds(&sum.injections),
        },
    )
}

/// Joins two direct sums with as many summands into one of `C × D`.
fn join_sums<O1, O2, M1, M2>(
    first: Biproduct<O1, M1>,
    second: Biproduct<O2, M2>,
) -> Result<Biproduct<(O1, O2), (M1, M2)>> {
    for (what, expected, actual) in [
        (
            "projections of the second component",
            first.projections.len(),
            second.projections.len(),
        ),
        (
            "injections of the second component",
            first.injections.len(),
            second.injections.len(),
        ),
    ] {
        if expected != actual {
            return Err(Error::WrongLength {
                what,
                expected,
                actual,
            });
        }
    }
    Ok(Biproduct {
        vertex: (first.vertex, second.vertex),
        projections: first
            .projections
            .into_iter()
            .zip(second.projections)
            .collect(),
        injections: first
            .injections
            .into_iter()
            .zip(second.injections)
            .collect(),
    })
}

fn firsts<A: Clone, B>(pairs: &[(A, B)]) -> Vec<A> {
    pairs.iter().map(|p| p.0.clone()).collect()
}
fn seconds<A, B: Clone>(pairs: &[(A, B)]) -> Vec<B> {
    pairs.iter().map(|p| p.1.clone()).collect()
}

impl<C: Category, D: Category> ProductCategory<C, D> {
    /// The two components of a diagram of `C × D`.
    fn split_diagram(&self, diagram: &DiagramOf<Self>) -> Result<(DiagramOf<C>, DiagramOf<D>)> {
        let edges = diagram.morphisms();
        let first = Diagram::new(
            &self.0,
            firsts(diagram.objects()),
            edges
                .iter()
                .map(|(s, f, t)| (*s, f.0.clone(), *t))
                .collect(),
        )?;
        let second = Diagram::new(
            &self.1,
            seconds(diagram.objects()),
            edges
                .iter()
                .map(|(s, f, t)| (*s, f.1.clone(), *t))
                .collect(),
        )?;
        Ok((first, second))
    }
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
        let count = first
            .len()
            .checked_mul(second.len())
            .filter(|&n| n <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        for f in &first {
            out.extend(second.iter().map(|g| (f.clone(), g.clone())));
        }
        Ok(out)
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

/// The limit of a finite diagram of `C × D` is the pair of the limits of
/// its components, and a family is a cone from `(T, T')` iff both of its
/// components are cones (from `T` and from `T'`).
impl<C: HasFiniteLimits, D: HasFiniteLimits> HasFiniteLimits for ProductCategory<C, D> {
    fn limit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        let (first, second) = self.split_diagram(diagram)?;
        join(self.0.limit(&first)?, self.1.limit(&second)?)
    }
    fn universal_morphism_into_limit(
        &self,
        diagram: &DiagramOf<Self>,
        limit: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = self.split_diagram(diagram)?;
        let (l1, l2) = split(limit);
        Ok((
            self.0
                .universal_morphism_into_limit(&first, &l1, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_into_limit(&second, &l2, &test.1, &seconds(tau))?,
        ))
    }
}

/// Componentwise, as for limits.
impl<C: HasFiniteColimits, D: HasFiniteColimits> HasFiniteColimits for ProductCategory<C, D> {
    fn colimit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        let (first, second) = self.split_diagram(diagram)?;
        join(self.0.colimit(&first)?, self.1.colimit(&second)?)
    }
    fn universal_morphism_from_colimit(
        &self,
        diagram: &DiagramOf<Self>,
        colimit: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = self.split_diagram(diagram)?;
        let (l1, l2) = split(colimit);
        Ok((
            self.0
                .universal_morphism_from_colimit(&first, &l1, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_from_colimit(&second, &l2, &test.1, &seconds(tau))?,
        ))
    }
}

/// `(f, g) + (f', g') = (f + f', g + g')`: the hom-sets are products of
/// abelian groups, and composition is bilinear in each component.
impl<C: PreAdditive, D: PreAdditive> PreAdditive for ProductCategory<C, D> {
    fn zero_morphism(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.zero_morphism(&a.0, &b.0)?,
            self.1.zero_morphism(&a.1, &b.1)?,
        ))
    }
    fn addition_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.addition_for_morphisms(&f.0, &g.0)?,
            self.1.addition_for_morphisms(&f.1, &g.1)?,
        ))
    }
    fn additive_inverse_for_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.additive_inverse_for_morphisms(&f.0)?,
            self.1.additive_inverse_for_morphisms(&f.1)?,
        ))
    }
    fn subtraction_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.subtraction_for_morphisms(&f.0, &g.0)?,
            self.1.subtraction_for_morphisms(&f.1, &g.1)?,
        ))
    }
    /// Both components are tested (so that an error in the second is
    /// reported even when the first is not zero).
    fn is_zero_for_morphisms(&self, f: &Self::Morphism) -> Result<bool> {
        let (first, second) = (
            self.0.is_zero_for_morphisms(&f.0)?,
            self.1.is_zero_for_morphisms(&f.1)?,
        );
        Ok(first && second)
    }
}

impl<C: HasZeroObject, D: HasZeroObject> HasZeroObject for ProductCategory<C, D> {
    fn zero_object(&self) -> Result<Self::Object> {
        Ok((self.0.zero_object()?, self.1.zero_object()?))
    }
    fn universal_morphism_into_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.universal_morphism_into_zero_object(&a.0)?,
            self.1.universal_morphism_into_zero_object(&a.1)?,
        ))
    }
    fn universal_morphism_from_zero_object(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.universal_morphism_from_zero_object(&a.0)?,
            self.1.universal_morphism_from_zero_object(&a.1)?,
        ))
    }
}

impl<C: HasDirectSums, D: HasDirectSums> HasDirectSums for ProductCategory<C, D> {
    fn direct_sum(&self, summands: &[Self::Object]) -> Result<BiproductOf<Self>> {
        join_sums(
            self.0.direct_sum(&firsts(summands))?,
            self.1.direct_sum(&seconds(summands))?,
        )
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split_sum(sum);
        Ok((
            self.0
                .universal_morphism_into_direct_sum(&first, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_into_direct_sum(&second, &test.1, &seconds(tau))?,
        ))
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let (first, second) = split_sum(sum);
        Ok((
            self.0
                .universal_morphism_from_direct_sum(&first, &test.0, &firsts(tau))?,
            self.1
                .universal_morphism_from_direct_sum(&second, &test.1, &seconds(tau))?,
        ))
    }
}

impl<C: HasKernels, D: HasKernels> HasKernels for ProductCategory<C, D> {
    fn kernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>> {
        join(self.0.kernel(&f.0)?, self.1.kernel(&f.1)?)
    }
    fn kernel_lift(
        &self,
        f: &Self::Morphism,
        kernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let (first, second) = split(kernel);
        Ok((
            self.0.kernel_lift(&f.0, &first, &tau.0)?,
            self.1.kernel_lift(&f.1, &second, &tau.1)?,
        ))
    }
}

impl<C: HasCokernels, D: HasCokernels> HasCokernels for ProductCategory<C, D> {
    fn cokernel(&self, f: &Self::Morphism) -> Result<ConeOf<Self>> {
        join(self.0.cokernel(&f.0)?, self.1.cokernel(&f.1)?)
    }
    fn cokernel_colift(
        &self,
        f: &Self::Morphism,
        cokernel: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let (first, second) = split(cokernel);
        Ok((
            self.0.cokernel_colift(&f.0, &first, &tau.0)?,
            self.1.cokernel_colift(&f.1, &second, &tau.1)?,
        ))
    }
}

impl<C: HasImages, D: HasImages> HasImages for ProductCategory<C, D> {
    fn image_factorization(
        &self,
        f: &Self::Morphism,
    ) -> Result<ImageFactorization<Self::Object, Self::Morphism>> {
        let first = self.0.image_factorization(&f.0)?;
        let second = self.1.image_factorization(&f.1)?;
        Ok(ImageFactorization {
            image: (first.image, second.image),
            coastriction: (first.coastriction, second.coastriction),
            embedding: (first.embedding, second.embedding),
        })
    }
}

/// A lift (colift) exists iff both components have one; both are computed,
/// so that an error in the second is reported even when the first has none.
impl<C: HasLifts, D: HasLifts> HasLifts for ProductCategory<C, D> {
    fn lift(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<Option<Self::Morphism>> {
        let first = self.0.lift(&alpha.0, &beta.0)?;
        let second = self.1.lift(&alpha.1, &beta.1)?;
        Ok(first.zip(second))
    }
    fn colift(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<Option<Self::Morphism>> {
        let first = self.0.colift(&alpha.0, &beta.0)?;
        let second = self.1.colift(&alpha.1, &beta.1)?;
        Ok(first.zip(second))
    }
}

/// `(B, B')^(A, A') = (B^A, B'^A')`, everything componentwise: the
/// product cone of `[X, A]` in `C × D` is the pair of those of the
/// components.
impl<C: CartesianClosed, D: CartesianClosed> CartesianClosed for ProductCategory<C, D> {
    fn exponential(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Object> {
        Ok((
            self.0.exponential(&a.0, &b.0)?,
            self.1.exponential(&a.1, &b.1)?,
        ))
    }
    fn evaluation(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.evaluation(&a.0, &b.0)?,
            self.1.evaluation(&a.1, &b.1)?,
        ))
    }
    fn cartesian_lambda(
        &self,
        product: &ConeOf<Self>,
        b: &Self::Object,
        f: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let (first, second) = split(product);
        Ok((
            self.0.cartesian_lambda(&first, &b.0, &f.0)?,
            self.1.cartesian_lambda(&second, &b.1, &f.1)?,
        ))
    }
    fn cartesian_lambda_elimination(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.cartesian_lambda_elimination(&a.0, &b.0, &g.0)?,
            self.1.cartesian_lambda_elimination(&a.1, &b.1, &g.1)?,
        ))
    }
    fn exponential_on_morphisms(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.exponential_on_morphisms(&alpha.0, &beta.0)?,
            self.1.exponential_on_morphisms(&alpha.1, &beta.1)?,
        ))
    }
}

/// `Ω = (Ω_C, Ω_D)` and `true = (true_C, true_D)`: pullbacks and
/// monomorphisms of `C × D` are pairs of those of the components.
impl<C: HasSubobjectClassifier, D: HasSubobjectClassifier> HasSubobjectClassifier
    for ProductCategory<C, D>
{
    fn subobject_classifier(&self) -> Result<Self::Object> {
        Ok((
            self.0.subobject_classifier()?,
            self.1.subobject_classifier()?,
        ))
    }
    fn truth_morphism(&self) -> Result<Self::Morphism> {
        Ok((self.0.truth_morphism()?, self.1.truth_morphism()?))
    }
    fn classifying_morphism(&self, m: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.classifying_morphism(&m.0)?,
            self.1.classifying_morphism(&m.1)?,
        ))
    }
    fn subobject(&self, chi: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((self.0.subobject(&chi.0)?, self.1.subobject(&chi.1)?))
    }
}

/// The subobjects of `(a, b)` are the pairs of subobjects, ordered
/// componentwise, so every operation is componentwise.
impl<C: HasSubobjectLattice, D: HasSubobjectLattice> HasSubobjectLattice for ProductCategory<C, D> {
    fn top_subobject(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((self.0.top_subobject(&a.0)?, self.1.top_subobject(&a.1)?))
    }
    fn bottom_subobject(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.bottom_subobject(&a.0)?,
            self.1.bottom_subobject(&a.1)?,
        ))
    }
    fn intersection_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.intersection_subobject(&m.0, &n.0)?,
            self.1.intersection_subobject(&m.1, &n.1)?,
        ))
    }
    fn union_subobject(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.union_subobject(&m.0, &n.0)?,
            self.1.union_subobject(&m.1, &n.1)?,
        ))
    }
    fn implication_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.implication_subobject(&m.0, &n.0)?,
            self.1.implication_subobject(&m.1, &n.1)?,
        ))
    }
    fn pseudo_complement_subobject(&self, m: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.pseudo_complement_subobject(&m.0)?,
            self.1.pseudo_complement_subobject(&m.1)?,
        ))
    }
    /// Both components are tested, as for [`PreAdditive::is_zero_for_morphisms`].
    fn is_subobject_contained(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<bool> {
        let (first, second) = (
            self.0.is_subobject_contained(&m.0, &n.0)?,
            self.1.is_subobject_contained(&m.1, &n.1)?,
        );
        Ok(first && second)
    }
}

/// `(a, b) ⊗ (a', b') = (a ⊗ a', b ⊗ b')`, with the unit, the associators
/// and the unitors pairs of those of the components.
impl<C: MonoidalCategory, D: MonoidalCategory> MonoidalCategory for ProductCategory<C, D> {
    fn tensor_unit(&self) -> Result<Self::Object> {
        Ok((self.0.tensor_unit()?, self.1.tensor_unit()?))
    }
    fn tensor_product_on_objects(
        &self,
        a: &Self::Object,
        b: &Self::Object,
    ) -> Result<Self::Object> {
        Ok((
            self.0.tensor_product_on_objects(&a.0, &b.0)?,
            self.1.tensor_product_on_objects(&a.1, &b.1)?,
        ))
    }
    fn tensor_product_on_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.tensor_product_on_morphisms(&f.0, &g.0)?,
            self.1.tensor_product_on_morphisms(&f.1, &g.1)?,
        ))
    }
    fn associator_left_to_right(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        c: &Self::Object,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.associator_left_to_right(&a.0, &b.0, &c.0)?,
            self.1.associator_left_to_right(&a.1, &b.1, &c.1)?,
        ))
    }
    fn associator_right_to_left(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        c: &Self::Object,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.associator_right_to_left(&a.0, &b.0, &c.0)?,
            self.1.associator_right_to_left(&a.1, &b.1, &c.1)?,
        ))
    }
    fn left_unitor(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((self.0.left_unitor(&a.0)?, self.1.left_unitor(&a.1)?))
    }
    fn left_unitor_inverse(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.left_unitor_inverse(&a.0)?,
            self.1.left_unitor_inverse(&a.1)?,
        ))
    }
    fn right_unitor(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((self.0.right_unitor(&a.0)?, self.1.right_unitor(&a.1)?))
    }
    fn right_unitor_inverse(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.right_unitor_inverse(&a.0)?,
            self.1.right_unitor_inverse(&a.1)?,
        ))
    }
}

impl<C: BraidedMonoidalCategory, D: BraidedMonoidalCategory> BraidedMonoidalCategory
    for ProductCategory<C, D>
{
    fn braiding(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism> {
        Ok((self.0.braiding(&a.0, &b.0)?, self.1.braiding(&a.1, &b.1)?))
    }
    fn braiding_inverse(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.braiding_inverse(&a.0, &b.0)?,
            self.1.braiding_inverse(&a.1, &b.1)?,
        ))
    }
}
impl<C: SymmetricMonoidalCategory, D: SymmetricMonoidalCategory> SymmetricMonoidalCategory
    for ProductCategory<C, D>
{
}

/// `[(a, b), (a', b')] = ([a, a'], [b, b'])`, the evaluation and both
/// directions of the adjunction componentwise.
impl<C: ClosedMonoidalCategory, D: ClosedMonoidalCategory> ClosedMonoidalCategory
    for ProductCategory<C, D>
{
    fn internal_hom_on_objects(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Object> {
        Ok((
            self.0.internal_hom_on_objects(&a.0, &b.0)?,
            self.1.internal_hom_on_objects(&a.1, &b.1)?,
        ))
    }
    fn closed_monoidal_evaluation(
        &self,
        a: &Self::Object,
        b: &Self::Object,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0.closed_monoidal_evaluation(&a.0, &b.0)?,
            self.1.closed_monoidal_evaluation(&a.1, &b.1)?,
        ))
    }
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &Self::Object,
        a: &Self::Object,
        b: &Self::Object,
        f: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0
                .tensor_product_to_internal_hom_adjunction(&x.0, &a.0, &b.0, &f.0)?,
            self.1
                .tensor_product_to_internal_hom_adjunction(&x.1, &a.1, &b.1, &f.1)?,
        ))
    }
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        Ok((
            self.0
                .internal_hom_to_tensor_product_adjunction(&a.0, &b.0, &g.0)?,
            self.1
                .internal_hom_to_tensor_product_adjunction(&a.1, &b.1, &g.1)?,
        ))
    }
}

/// The dagger, duals and right duals componentwise; every axiom is an
/// equation of pairs.
impl<C: DaggerCategory, D: DaggerCategory> DaggerCategory for ProductCategory<C, D> {
    fn dagger(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((self.0.dagger(&f.0)?, self.1.dagger(&f.1)?))
    }
}
impl<C: DaggerMonoidalCategory, D: DaggerMonoidalCategory> DaggerMonoidalCategory
    for ProductCategory<C, D>
{
}
impl<C: DaggerSymmetricMonoidalCategory, D: DaggerSymmetricMonoidalCategory>
    DaggerSymmetricMonoidalCategory for ProductCategory<C, D>
{
}
impl<C: RigidMonoidalCategory, D: RigidMonoidalCategory> RigidMonoidalCategory
    for ProductCategory<C, D>
{
    fn dual_on_objects(&self, a: &Self::Object) -> Result<Self::Object> {
        Ok((self.0.dual_on_objects(&a.0)?, self.1.dual_on_objects(&a.1)?))
    }
    fn evaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.evaluation_for_dual(&a.0)?,
            self.1.evaluation_for_dual(&a.1)?,
        ))
    }
    fn coevaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.coevaluation_for_dual(&a.0)?,
            self.1.coevaluation_for_dual(&a.1)?,
        ))
    }
    fn dual_on_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        Ok((
            self.0.dual_on_morphisms(&f.0)?,
            self.1.dual_on_morphisms(&f.1)?,
        ))
    }
}
impl<C: PivotalCategory, D: PivotalCategory> PivotalCategory for ProductCategory<C, D> {
    fn right_evaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.right_evaluation_for_dual(&a.0)?,
            self.1.right_evaluation_for_dual(&a.1)?,
        ))
    }
    fn right_coevaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism> {
        Ok((
            self.0.right_coevaluation_for_dual(&a.0)?,
            self.1.right_coevaluation_for_dual(&a.1)?,
        ))
    }
}
impl<C: SphericalCategory, D: SphericalCategory> SphericalCategory for ProductCategory<C, D> {}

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

/// The names of the cones that the universal morphisms of a slice take back
/// (see the module documentation, "Checks").
const PRODUCT_CONE: &str = "product cone of the slice category";
const EQUALIZER_CONE: &str = "equalizer cone of the slice category";
const FIBER_PRODUCT_CONE: &str = "fiber product cone of the slice category";
const COPRODUCT_CONE: &str = "coproduct cone of the slice category";
const COEQUALIZER_CONE: &str = "coequalizer cone of the slice category";
const PUSHOUT_CONE: &str = "pushout cone of the slice category";
const LIMIT_CONE: &str = "limit cone of the slice category";
const COLIMIT_CONE: &str = "colimit cone of the slice category";
const OBJECT: &str = "object of the slice category";

/// [`Error::WrongLength`] unless a cone computed by the underlying category
/// has `expected` legs.
fn check_legs<O, M>(cone: &Cone<O, M>, expected: usize, what: &'static str) -> Result<()> {
    if cone.legs.len() == expected {
        Ok(())
    } else {
        Err(Error::WrongLength {
            what,
            expected,
            actual: cone.legs.len(),
        })
    }
}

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
    /// A morphism of the slice, unchecked: callers know that `m ; b = a`
    /// from the inputs they have checked and the properties of the
    /// operations of `C` (debug builds check it).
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
    /// The morphism `m: a → b` computed by a universal morphism of `C` from
    /// a cone given back: `m ; b = a` holds when the cone is the computed
    /// one, and is checked, as it may not be ([`Error::NotWellDefined`]
    /// with the name of the cone).
    fn over_checked(
        &self,
        a: &C::Morphism,
        m: C::Morphism,
        b: &C::Morphism,
        cone: &'static str,
    ) -> Result<SliceMorphism<C::Morphism>> {
        let c = &self.category;
        if !c
            .pre_compose(&m, b)
            .is_ok_and(|mb| c.is_equal_for_morphisms(&mb, a))
        {
            return Err(Error::NotWellDefined(cone));
        }
        Ok(SliceMorphism {
            source: a.clone(),
            morphism: m,
            range: b.clone(),
        })
    }
    /// Whether every morphism goes into the base.
    fn check_objects(&self, objects: &[C::Morphism]) -> Result<()> {
        if objects.iter().any(|a| !self.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined(OBJECT));
        }
        Ok(())
    }
    /// Whether an end of a morphism of a slice goes into the base: the ends
    /// of a morphism of a slice are objects over one base, so this tells a
    /// morphism of another slice (a cheap check, one comparison of objects
    /// of `C`).
    fn check_base(&self, a: &C::Morphism) -> Result<()> {
        if self.category.range(a) != self.base {
            return Err(Error::NotWellDefined(OBJECT));
        }
        Ok(())
    }
    /// The first of a non-empty family of parallel morphisms of this slice
    /// ([`Error::NotParallel`] otherwise).
    fn parallel<'a>(
        &self,
        morphisms: &'a [SliceMorphism<C::Morphism>],
    ) -> Result<&'a SliceMorphism<C::Morphism>> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms
            .iter()
            .any(|f| f.source != first.source || f.range != first.range)
        {
            return Err(Error::NotParallel);
        }
        self.check_base(&first.source)?;
        Ok(first)
    }
    /// The first of a non-empty cospan of this slice, morphisms with one
    /// range ([`Error::NotADiagram`] otherwise).
    fn cospan<'a>(
        &self,
        diagram: &'a [SliceMorphism<C::Morphism>],
    ) -> Result<&'a SliceMorphism<C::Morphism>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| f.range != first.range) {
            return Err(Error::NotADiagram);
        }
        self.check_base(&first.range)?;
        Ok(first)
    }
    /// The first of a non-empty span of this slice, morphisms with one
    /// source ([`Error::NotADiagram`] otherwise).
    fn span<'a>(
        &self,
        diagram: &'a [SliceMorphism<C::Morphism>],
    ) -> Result<&'a SliceMorphism<C::Morphism>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| f.source != first.source) {
            return Err(Error::NotADiagram);
        }
        self.check_base(&first.source)?;
        Ok(first)
    }
    /// The underlying morphisms of some morphisms of the slice.
    fn underlying(morphisms: &[SliceMorphism<C::Morphism>]) -> Vec<C::Morphism> {
        morphisms.iter().map(|f| f.morphism.clone()).collect()
    }
    /// The underlying diagram of a diagram of the slice: the objects `A_v`
    /// and the morphisms `m_e`.
    fn underlying_diagram(&self, diagram: &DiagramOf<Self>) -> Result<DiagramOf<C>> {
        let c = &self.category;
        Diagram::new(
            c,
            diagram.objects().iter().map(|a| c.source(a)).collect(),
            diagram
                .morphisms()
                .iter()
                .map(|(s, f, t)| (*s, f.morphism.clone(), *t))
                .collect(),
        )
    }
    /// The diagram of `C` whose limit is that of `diagram`: its underlying
    /// diagram with `X` added and the edges `a_v: A_v → X` (for objects over
    /// `X`, which the callers check).
    fn extended(&self, diagram: &DiagramOf<Self>) -> Result<DiagramOf<C>> {
        let objects = diagram.objects();
        let c = &self.category;
        let n = objects.len();
        let mut vertices: Vec<C::Object> = objects.iter().map(|a| c.source(a)).collect();
        vertices.push(self.base.clone());
        let edges = diagram
            .morphisms()
            .iter()
            .map(|(s, f, t)| (*s, f.morphism.clone(), *t))
            .chain(objects.iter().enumerate().map(|(v, a)| (v, a.clone(), n)))
            .collect();
        Diagram::new(c, vertices, edges)
    }
    /// The subobject `k: K → B` of `C` as one of `b: B → X`, over `X` by `k
    /// ; b`.
    fn subobject_over(
        &self,
        k: C::Morphism,
        b: &C::Morphism,
    ) -> Result<SliceMorphism<C::Morphism>> {
        let vertex = self.category.pre_compose(&k, b)?;
        Ok(self.over(&vertex, k, b))
    }
    /// The common range of two subobjects of one object of this slice
    /// ([`Error::NotADiagram`] otherwise).
    fn common_range<'a>(
        &self,
        m: &'a SliceMorphism<C::Morphism>,
        n: &SliceMorphism<C::Morphism>,
    ) -> Result<&'a C::Morphism> {
        if m.range != n.range {
            return Err(Error::NotADiagram);
        }
        self.check_base(&m.range)?;
        Ok(&m.range)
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
    /// limit applies to the listing of `C`. [`Error::NotWellDefined`] unless
    /// `a` and `b` are objects of the slice.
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
            // `m ; b = a` is tested here, so it is not checked again (as
            // `over` would in debug builds).
            if c.is_equal_for_morphisms(&c.pre_compose(&m, b)?, a) {
                out.push(SliceMorphism {
                    source: a.clone(),
                    morphism: m,
                    range: b.clone(),
                });
            }
        }
        Ok(out)
    }
}

impl<C: Category> HasTerminalObject for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// `id_X` ([`Error::NotWellDefined`] if `X` is not an object of `C`).
    fn terminal_object(&self) -> Result<C::Morphism> {
        if !self.category.is_well_defined_object(&self.base) {
            return Err(Error::NotWellDefined("base of the slice category"));
        }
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
        let Some(first) = factors.first() else {
            return Ok(Cone {
                vertex: self.terminal_object()?,
                legs: Vec::new(),
            });
        };
        let pullback = self.category.fiber_product(factors)?;
        check_legs(&pullback, factors.len(), "legs of a fiber product")?;
        let vertex = self.category.pre_compose(&pullback.legs[0], first)?;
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
        self.over_checked(test, u, &product.vertex, PRODUCT_CONE)
    }
}

impl<C: HasEqualizers> HasEqualizers for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The equalizer `e: E → A` of `C`, over `X` by `e ; a`.
    fn equalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = self.parallel(morphisms)?;
        let equalizer = self.category.equalizer(&Self::underlying(morphisms))?;
        let e = single_leg(&equalizer)?;
        let vertex = self.category.pre_compose(e, &first.source)?;
        Ok(Cone {
            legs: vec![self.over(&vertex, e.clone(), &first.source)],
            vertex,
        })
    }
    /// [`Error::NotParallel`] unless `morphisms` is a non-empty parallel
    /// family of this slice, [`Error::NotACone`] unless `tau` goes into its
    /// source and equalizes it.
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Self::Morphism],
        equalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let first = self.parallel(morphisms)?;
        let leg = single_leg(equalizer)?;
        if tau.range != first.source {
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
        self.over_checked(&tau.source, u, &equalizer.vertex, EQUALIZER_CONE)
    }
}

impl<C: HasFiberProducts> HasFiberProducts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The fiber product `P` of the underlying cospan, over `X` by `p_1 ;
    /// a_1`.
    fn fiber_product(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = self.cospan(diagram)?;
        let pullback = self.category.fiber_product(&Self::underlying(diagram))?;
        check_legs(&pullback, diagram.len(), "legs of a fiber product")?;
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
    /// [`Error::NotACone`] unless `tau` has one morphism from one object to
    /// the source of each morphism of the diagram (and is a cone),
    /// [`Error::NotADiagram`] unless `diagram` is a non-empty cospan of this
    /// slice.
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
        self.cospan(diagram)?;
        check_legs(fiber_product, diagram.len(), "legs of a fiber product")?;
        let underlying = Cone {
            vertex: self.category.source(&fiber_product.vertex),
            legs: Self::underlying(&fiber_product.legs),
        };
        let u = self.category.universal_morphism_into_fiber_product(
            &Self::underlying(diagram),
            &underlying,
            &Self::underlying(tau),
        )?;
        self.over_checked(&test, u, &fiber_product.vertex, FIBER_PRODUCT_CONE)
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
        check_legs(&sum, cofactors.len(), "legs of a coproduct")?;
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
        self.over_checked(&coproduct.vertex, u, test, COPRODUCT_CONE)
    }
}

impl<C: HasCoequalizers> HasCoequalizers for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The coequalizer `q: B → Q` of `C`, over `X` by the morphism `Q → X`
    /// that `b` induces (`m_i ; b = a` for every `m_i`).
    fn coequalizer(&self, morphisms: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        let first = self.parallel(morphisms)?;
        let c = &self.category;
        let underlying = Self::underlying(morphisms);
        let coequalizer = c.coequalizer(&underlying)?;
        let q = single_leg(&coequalizer)?.clone();
        let vertex =
            c.universal_morphism_from_coequalizer(&underlying, &coequalizer, &first.range)?;
        Ok(Cone {
            legs: vec![self.over(&first.range, q, &vertex)],
            vertex,
        })
    }
    /// [`Error::NotParallel`] unless `morphisms` is a non-empty parallel
    /// family of this slice, [`Error::NotACone`] unless `tau` goes out of
    /// its range and coequalizes it.
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Self::Morphism],
        coequalizer: &ConeOf<Self>,
        tau: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let first = self.parallel(morphisms)?;
        let leg = single_leg(coequalizer)?;
        if tau.source != first.range {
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
        self.over_checked(&coequalizer.vertex, u, &tau.range, COEQUALIZER_CONE)
    }
}

impl<C: HasPushouts> HasPushouts for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    /// The pushout `Q` of the underlying span, over `X` by the morphism that
    /// the cocone of the `b_i` induces (`m_i ; b_i = a` for every `i`).
    fn pushout(&self, diagram: &[Self::Morphism]) -> Result<ConeOf<Self>> {
        self.span(diagram)?;
        let c = &self.category;
        let underlying = Self::underlying(diagram);
        let pushout = c.pushout(&underlying)?;
        check_legs(&pushout, diagram.len(), "legs of a pushout")?;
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
    /// [`Error::NotACone`] unless `tau` has one morphism from the range of
    /// each morphism of the diagram to one object (and is a cocone),
    /// [`Error::NotADiagram`] unless `diagram` is a non-empty span of this
    /// slice.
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
        self.span(diagram)?;
        check_legs(pushout, diagram.len(), "legs of a pushout")?;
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
        self.over_checked(&pushout.vertex, u, &test, PUSHOUT_CONE)
    }
}

/// The limit in `C` of the diagram with `X` added below every object (see
/// the module documentation), its leg to `X` the vertex.
impl<C: HasFiniteLimits + HasFiberProducts> HasFiniteLimits for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    fn limit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        let objects = diagram.objects();
        self.check_objects(objects)?;
        let mut cone = self.category.limit(&self.extended(diagram)?)?;
        check_legs(&cone, objects.len() + 1, "legs of a limit")?;
        // The leg to `X`, the last (there is one, as was just checked).
        let Some(vertex) = cone.legs.pop() else {
            return Err(Error::DoesNotExist("leg to the base of a limit"));
        };
        let legs = cone
            .legs
            .into_iter()
            .zip(objects)
            .map(|(l, a)| self.over(&vertex, l, a))
            .collect();
        Ok(Cone { vertex, legs })
    }
    /// [`Error::NotACone`] unless `tau` has one morphism from `test` to each
    /// object of the diagram (and is a cone).
    fn universal_morphism_into_limit(
        &self,
        diagram: &DiagramOf<Self>,
        limit: &ConeOf<Self>,
        test: &C::Morphism,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let objects = diagram.objects();
        self.check_objects(std::slice::from_ref(test))?;
        if tau.len() != objects.len()
            || tau
                .iter()
                .zip(objects)
                .any(|(t, a)| t.source != *test || t.range != *a)
        {
            return Err(Error::NotACone);
        }
        check_legs(limit, objects.len(), "legs of a limit")?;
        let c = &self.category;
        let mut legs = Self::underlying(&limit.legs);
        legs.push(limit.vertex.clone());
        let underlying = Cone {
            vertex: c.source(&limit.vertex),
            legs,
        };
        let mut family = Self::underlying(tau);
        family.push(test.clone());
        let u = c.universal_morphism_into_limit(
            &self.extended(diagram)?,
            &underlying,
            &c.source(test),
            &family,
        )?;
        self.over_checked(test, u, &limit.vertex, LIMIT_CONE)
    }
}

/// The colimit of `C` with the morphism to `X` induced by the objects: the
/// forgetful functor creates colimits.
impl<C: HasFiniteColimits> HasFiniteColimits for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    fn colimit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        let objects = diagram.objects();
        self.check_objects(objects)?;
        let c = &self.category;
        let underlying = self.underlying_diagram(diagram)?;
        let cocone = c.colimit(&underlying)?;
        check_legs(&cocone, objects.len(), "legs of a colimit")?;
        // The objects `a_v` form a cocone into `X`, as `m_e ; a_t = a_s`.
        let vertex =
            c.universal_morphism_from_colimit(&underlying, &cocone, &self.base, objects)?;
        let legs = cocone
            .legs
            .into_iter()
            .zip(objects)
            .map(|(l, a)| self.over(a, l, &vertex))
            .collect();
        Ok(Cone { vertex, legs })
    }
    /// [`Error::NotACone`] unless `tau` has one morphism from each object of
    /// the diagram to `test` (and is a cocone).
    fn universal_morphism_from_colimit(
        &self,
        diagram: &DiagramOf<Self>,
        colimit: &ConeOf<Self>,
        test: &C::Morphism,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        let objects = diagram.objects();
        self.check_objects(std::slice::from_ref(test))?;
        if tau.len() != objects.len()
            || tau
                .iter()
                .zip(objects)
                .any(|(t, a)| t.range != *test || t.source != *a)
        {
            return Err(Error::NotACone);
        }
        check_legs(colimit, objects.len(), "legs of a colimit")?;
        let c = &self.category;
        let underlying = Cone {
            vertex: c.source(&colimit.vertex),
            legs: Self::underlying(&colimit.legs),
        };
        let u = c.universal_morphism_from_colimit(
            &self.underlying_diagram(diagram)?,
            &underlying,
            &c.source(test),
            &Self::underlying(tau),
        )?;
        self.over_checked(&colimit.vertex, u, test, COLIMIT_CONE)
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
        self.check_base(&f.source)?;
        self.category.is_monomorphism(&f.morphism)
    }
    /// Epimorphisms likewise, by cokernel pairs (pushouts are computed in
    /// `C`).
    fn is_epimorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.check_base(&f.source)?;
        self.category.is_epimorphism(&f.morphism)
    }
    /// Isomorphisms likewise: the inverse of `m` in `C` is over `X`.
    fn is_isomorphism(&self, f: &Self::Morphism) -> Result<bool> {
        self.check_base(&f.source)?;
        self.category.is_isomorphism(&f.morphism)
    }
    /// `m⁻¹: b → a`, over `X` as `m⁻¹ ; a = m⁻¹ ; m ; b = b`.
    fn inverse(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        self.check_base(&f.source)?;
        let m = self.category.inverse(&f.morphism)?;
        Ok(self.over(&f.range, m, &f.source))
    }
}

/// The image of `m` in `C`, over `X` by `e ; b` (see the module
/// documentation).
impl<C: HasImages> HasImages for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    fn image_factorization(
        &self,
        f: &Self::Morphism,
    ) -> Result<ImageFactorization<C::Morphism, Self::Morphism>> {
        self.check_base(&f.range)?;
        let c = &self.category;
        let image = c.image_factorization(&f.morphism)?;
        let vertex = c.pre_compose(&image.embedding, &f.range)?;
        Ok(ImageFactorization {
            // `q ; (e ; b) = m ; b = a`.
            coastriction: self.over(&f.source, image.coastriction, &vertex),
            embedding: self.over(&vertex, image.embedding, &f.range),
            image: vertex,
        })
    }
}

/// The subobjects of `b: B → X` are those of `B` (a factorization through a
/// subobject is over `X`), each `k: K → B` over `X` by `k ; b`; every
/// operation is that of `C`. [`Error::NotADiagram`] for two subobjects of
/// different objects.
impl<C: HasSubobjectLattice> HasSubobjectLattice for SliceCategory<C>
where
    C::Morphism: PartialEq,
{
    fn top_subobject(&self, b: &C::Morphism) -> Result<Self::Morphism> {
        self.check_objects(std::slice::from_ref(b))?;
        let c = &self.category;
        self.subobject_over(c.top_subobject(&c.source(b))?, b)
    }
    fn bottom_subobject(&self, b: &C::Morphism) -> Result<Self::Morphism> {
        self.check_objects(std::slice::from_ref(b))?;
        let c = &self.category;
        self.subobject_over(c.bottom_subobject(&c.source(b))?, b)
    }
    fn intersection_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let b = self.common_range(m, n)?;
        let k = self
            .category
            .intersection_subobject(&m.morphism, &n.morphism)?;
        self.subobject_over(k, b)
    }
    fn union_subobject(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<Self::Morphism> {
        let b = self.common_range(m, n)?;
        let k = self.category.union_subobject(&m.morphism, &n.morphism)?;
        self.subobject_over(k, b)
    }
    fn implication_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let b = self.common_range(m, n)?;
        let k = self
            .category
            .implication_subobject(&m.morphism, &n.morphism)?;
        self.subobject_over(k, b)
    }
    fn pseudo_complement_subobject(&self, m: &Self::Morphism) -> Result<Self::Morphism> {
        self.check_base(&m.range)?;
        let k = self.category.pseudo_complement_subobject(&m.morphism)?;
        self.subobject_over(k, &m.range)
    }
    fn is_subobject_contained(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<bool> {
        self.common_range(m, n)?;
        self.category
            .is_subobject_contained(&m.morphism, &n.morphism)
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
        self.0.check_base(&f.source)?;
        Ok(f.morphism.clone())
    }
}
