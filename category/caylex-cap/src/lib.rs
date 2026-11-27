//! Computable categories in the style of CAP (Categories, Algorithms,
//! Programming; Gutsche, Skartsæterhagen and Posur, for GAP): a category is
//! given by its basic operations, universal constructions are computed
//! together with their universal morphisms, and constructions are derived
//! from others. Part of the category-theory layer in `category/` (see
//! `category/README.md` and `category/docs/cap-2026-11-27.md`).
//!
//! | CAP | here |
//! |---|---|
//! | `IdentityMorphism`, `PreCompose`, `Source`, `Range`, `IsEqualForMorphisms`, `IsWellDefined` | [`Category`] |
//! | `Opposite` | [`Opposite`] (every capability gives its dual) |
//! | `TerminalObject`, `UniversalMorphismIntoTerminalObject` | [`HasTerminalObject`] |
//! | `InitialObject`, `UniversalMorphismFromInitialObject` | [`HasInitialObject`] |
//! | `DirectProduct`, `ProjectionInFactorOfDirectProduct`, `UniversalMorphismIntoDirectProduct` | [`HasDirectProducts`] |
//! | `Coproduct`, `InjectionOfCofactorOfCoproduct`, `UniversalMorphismFromCoproduct` | [`HasCoproducts`] |
//! | `Equalizer`, `EmbeddingOfEqualizer`, `UniversalMorphismIntoEqualizer` | [`HasEqualizers`] |
//! | `Coequalizer`, `ProjectionOntoCoequalizer`, `UniversalMorphismFromCoequalizer` | [`HasCoequalizers`] |
//! | `FiberProduct`, `ProjectionInFactorOfFiberProduct`, `UniversalMorphismIntoFiberProduct` | [`HasFiberProducts`] |
//! | `Pushout`, `InjectionOfCofactorOfPushout`, `UniversalMorphismFromPushout` | [`HasPushouts`] |
//! | `IsMonomorphism`, `IsEpimorphism`, `IsIsomorphism`, `InverseForMorphisms` | [`IsomorphismTests`] |
//! | `ImageObject`, `ImageEmbedding`, `CoastrictionToImage` | [`HasImages`] |
//! | `Lift`, `Colift` | [`HasLifts`] |
//! | `ExponentialOnObjects`, `CartesianEvaluationMorphism`, `CartesianLambdaIntroduction`, `CartesianLambdaElimination` | [`CartesianClosed`] |
//! | `SubobjectClassifier`, `TruthMorphismOfTrue`, `ClassifyingMorphismOfSubobject`, `SubobjectOfClassifyingMorphism` | [`HasSubobjectClassifier`] |
//! | `ZeroMorphism`, `AdditionForMorphisms`, `AdditiveInverseForMorphisms`, `SubtractionForMorphisms`, `IsZeroForMorphisms` | [`PreAdditive`] |
//! | `ZeroObject`, `UniversalMorphismIntoZeroObject`, `UniversalMorphismFromZeroObject` | [`HasZeroObject`] |
//! | `DirectSum`, `ProjectionInFactorOfDirectSum`, `InjectionOfCofactorOfDirectSum`, `UniversalMorphismIntoDirectSum`, `UniversalMorphismFromDirectSum` | [`HasDirectSums`] |
//! | `KernelObject`, `KernelEmbedding`, `KernelLift` | [`HasKernels`] |
//! | `CokernelObject`, `CokernelProjection`, `CokernelColift` | [`HasCokernels`] |
//! | derivations | [`limits::derived`], [`structure::cartesian_uncurry`], [`additive::derived`] (limits from kernels, images, homology) |
//! | `CapFunctor`, `ApplyFunctor`, `IdentityFunctor`, `PreCompose` (of functors), `Opposite` (of a functor) | [`Functor`], [`IdentityFunctor`], [`Composite`], [`OppositeFunctor`] |
//! | `CapNaturalTransformation`, `ApplyNaturalTransformation`, `IdentityNaturalTransformation`, `VerticalPreCompose`, whiskering | [`NaturalTransformation`], [`IdentityTransformation`], [`VerticalComposite`], [`PostWhiskering`], [`PreWhiskering`] |
//! | `DirectProductOnMorphisms`, `CoproductOnMorphisms`, `EqualizerFunctorial`, `CoequalizerFunctorial`, `FiberProductFunctorial`, `PushoutFunctorial` | methods of [`HasDirectProducts`], [`HasCoproducts`], [`HasEqualizers`], [`HasCoequalizers`], [`HasFiberProducts`], [`HasPushouts`] |
//! | `DirectSumFunctorial`, `KernelObjectFunctorial`, `CokernelObjectFunctorial`, `ExponentialOnMorphisms` | methods of [`HasDirectSums`], [`HasKernels`], [`HasCokernels`], [`CartesianClosed`] |
//! | `DistinguishedObjectOfHomomorphismStructure`, `HomomorphismStructureOnObjects`, `HomomorphismStructureOnMorphisms`, `InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure` and its inverse | [`HasHomomorphismStructure`], [`ByListing`]; lifts from it in [`hom_structure::derived`] |
//! | `Limit`, `ProjectionInFactorOfLimit`, `UniversalMorphismIntoLimit`, and the colimits | [`Diagram`], [`HasFiniteLimits`], [`HasFiniteColimits`] |
//! | `TensorUnit`, `TensorProductOnObjects`, `TensorProductOnMorphisms`, `AssociatorLeftToRight`, `LeftUnitor`, `RightUnitor`, `Braiding`, `InternalHomOnObjects`, `ClosedMonoidalLeftEvaluationMorphism`, `TensorProductToInternalHomAdjunctionMap` | [`MonoidalCategory`], [`BraidedMonoidalCategory`], [`SymmetricMonoidalCategory`], [`ClosedMonoidalCategory`]; [`CartesianMonoidal`], [`CocartesianMonoidal`] |
//! | `ProductCategory`, `SliceCategory` (and coslices) | [`ProductCategory`], [`SliceCategory`], [`CosliceCategory`] |
//! | `IntersectionSubobject`, `UnionSubobject`, `ImplicationSubobject`, `PseudoComplementSubobject` | [`HasSubobjectLattice`] |
//!
//! Instances: [`FinSets`] (finite sets, a topos), [`Copresheaves`] (the
//! `C`-sets over a finite category, limits and colimits pointwise, a
//! subobject classifier by cosieves, the Heyting algebra of subobjects),
//! [`FiniteCategory`] (a finite category, its limits and colimits found by
//! search, lifts from its homomorphism structure), and [`MatrixCategory`]
//! (matrices over a prime field, an abelian category, symmetric monoidal
//! closed under the Kronecker product); functors between them in
//! [`functor::instances`] (evaluation, restriction, representables, the
//! free vector space and the underlying set, `− × A` and `(−)^A`); and
//! categories built from others in [`constructions`]. [`check`] verifies
//! by definition, where hom-sets can be listed: universal properties (also
//! of arbitrary finite diagrams), the category, functor, preadditive,
//! monoidal, braided and closed axioms, naturality, the preservation of
//! limits, homomorphism structures, subobject classifiers and the Heyting
//! algebra of subobjects; the tests run it on every construction.
//!
//! ```
//! use caylex_cap::functor::instances::UnderlyingSet;
//! use caylex_cap::{HasKernels, MatrixCategory, PreAdditive, check};
//! // Over F_3, the kernel of (x, y, z) ↦ (x + y, y + z) is spanned by
//! // (1, −1, 1) = (1, 2, 1).
//! let m = MatrixCategory::new(3)?;
//! let a = m.matrix(3, 2, vec![1, 0, 1, 1, 0, 1])?;
//! let k = m.kernel(&a)?;
//! assert_eq!(k.legs[0].entries(), &[1, 2, 1]);
//! // The underlying-set functor preserves it: as sets, the kernel's 3
//! // vectors are the solutions among the 27.
//! let u = UnderlyingSet::new(m);
//! let zero = m.zero_morphism(&3, &2)?;
//! assert!(check::preserves_equalizer(&u, &[a, zero], &[0, 1], 1 << 12)?);
//! # Ok::<(), caylex_cap::Error>(())
//! ```
//!
//! ```
//! use caylex_cap::{Category, FinMap, FinSets, HasFiberProducts};
//! // The pullback of x ↦ x mod 2 (on 0..4) and y ↦ 0 (on 0..3) into 0..2:
//! // the pairs (x, y) with x even.
//! let f = FinMap::new(4, 2, vec![0, 1, 0, 1])?;
//! let g = FinMap::new(3, 2, vec![0, 0, 0])?;
//! let p = FinSets.fiber_product(&[f, g])?;
//! assert_eq!(p.vertex, 6);
//! assert_eq!(p.legs[0].images(), &[0, 0, 0, 2, 2, 2]);
//! assert_eq!(FinSets.source(&p.legs[1]), 6);
//! # Ok::<(), caylex_cap::Error>(())
//! ```
pub mod additive;
pub mod category;
pub mod check;
pub mod constructions;
mod copresheaves;
pub mod diagrams;
mod error;
mod finite;
mod finsets;
pub mod functor;
pub mod hom_structure;
pub mod limits;
mod matrices;
pub mod monoidal;
pub mod search;
pub mod structure;
pub mod subobjects;

pub use additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
};
pub use category::{Category, FiniteHomSets, FiniteObjects, Opposite};
pub use constructions::{
    CosliceCategory, DiagonalFunctor, FirstProjection, ProductCategory, SecondProjection,
    SliceCategory, SliceForgetful, SliceMorphism,
};
pub use copresheaves::{CSet, Copresheaves, NaturalMap};
pub use diagrams::{Diagram, DiagramOf, HasFiniteColimits, HasFiniteLimits};
pub use error::{Error, Result};
pub use finite::FiniteCategory;
pub use finsets::{FinMap, FinSets};
pub use functor::{
    Composite, Functor, IdentityFunctor, IdentityTransformation, NaturalTransformation,
    OppositeFunctor, PostWhiskering, PreWhiskering, VerticalComposite,
};
pub use hom_structure::{ByListing, HasHomomorphismStructure};
pub use limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
pub use matrices::{Matrix, MatrixCategory, PrimeField};
pub use monoidal::{
    BraidedMonoidalCategory, CartesianMonoidal, ClosedMonoidalCategory, CocartesianMonoidal,
    MonoidalCategory, SymmetricMonoidalCategory,
};
pub use structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};
pub use subobjects::HasSubobjectLattice;
