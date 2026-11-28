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
//! | `DualOnObjects`, `DualOnMorphisms`, `EvaluationForDual`, `CoevaluationForDual`, `MorphismToBidual`, `TraceMap`, `RankMorphism` | [`RigidMonoidalCategory`], [`PivotalCategory`], [`SphericalCategory`]; [`duality`] (mates, traces, dimensions, `δ: a → a**`, twists), [`RigidClosed`], [`CanonicalPivotal`] |
//! | (dagger categories, not in CAP) | [`DaggerCategory`], [`DaggerMonoidalCategory`], [`DaggerSymmetricMonoidalCategory`] |
//! | (fusion and modular categories) | [`FusionRules`], [`FusionCategory`], [`fusion::modular`], [`fusion::examples`] over [`Field`]s ([`PrimeField`], [`Cyclotomic`]) |
//! | `FinGSetsForCAP` (finite `G`-sets; orbits, stabilizers, cosets, marks) | [`GSets`], [`gsets::Restriction`], [`gsets::Induction`] |
//! | `ComplexesCategoriesForCAP`, homology, connecting morphisms | [`complexes`] |
//! | shifts, truncations, mapping cones, chain homotopies | [`complexes::windows`], [`complexes::homotopy`] |
//! | `EpimorphismFromSomeProjectiveObject`, `ProjectiveLift`, `MonomorphismIntoSomeInjectiveObject`, `InjectiveColift`, resolutions, derived functors, `Ext` | [`resolutions`] |
//! | representations of finite categories (modules over group algebras) | [`representations`] |
//! | Catlab: `homomorphism`, `homomorphisms`, `is_homomorphic` (`monic`, `epic`, `iso`, `initial`); up to automorphisms | [`homsearch`] |
//! | Catlab: `AlgebraicRewriting` (DPO, SqPO and SPO rules, gluing conditions, pushout and final pullback complements, `rewrite`) | [`rewriting`] |
//! | Catlab: `DataMigrations` (`Δ`, `Σ`, `Π` and their units and counits) | [`functor::instances::Restriction`], [`migration`] |
//!
//! Instances: [`FinSets`] (finite sets, a topos), [`Copresheaves`] (the
//! `C`-sets over a finite category, limits and colimits pointwise, a
//! subobject classifier by cosieves, the Heyting algebra of subobjects),
//! [`FiniteCategory`] (a finite category, its limits and colimits found by
//! search, lifts from its homomorphism structure), and [`MatrixCategory`]
//! (matrices over a prime field, an abelian category, symmetric monoidal
//! closed under the Kronecker product); functors between them in
//! [`functor::instances`] (evaluation, restriction, representables, the
//! free vector space and the underlying set, `− × A` and `(−)^A`);
//! categories built from others in [`constructions`]; [`FinRel`] (finite
//! sets and relations, dagger compact); and [`FusionCategory`]
//! (skeletal multiplicity-free fusion categories over `F_p` or an exact
//! cyclotomic field `Q(ζ_n)`, with braidings, pivotal and spherical
//! structures, and their modular data: dimensions, twists, the `S` and `T`
//! matrices, Gauss sums, the central charge); [`GSets`] (the finite `G`-sets
//! of a permutation group, a topos, with the group theory of the Caylex
//! engine); chain complexes over an abelian category ([`complexes`]), with
//! cones, truncations and homotopies; the representations of a finite
//! category over `F_p` ([`representations`], an abelian category with enough
//! projectives and injectives), with resolutions, derived functors and
//! `Ext` ([`resolutions`]); and, for `C`-sets, the constrained homomorphism
//! search, also up to automorphisms ([`homsearch`]), rewriting by double
//! pushouts, sesqui-pushouts and single pushouts ([`rewriting`]),
//! exponentials (so that
//! [`Copresheaves`] is a topos) and data migration ([`migration`]). [`check`] verifies
//! by definition, where hom-sets can be listed: universal properties (also
//! of arbitrary finite diagrams), the category, functor, preadditive,
//! monoidal, braided and closed axioms, naturality, the preservation of
//! limits, homomorphism structures, subobject classifiers and the Heyting
//! algebra of subobjects, daggers, duals, pivotal, spherical and ribbon
//! structures (with coherence checks on objects alone, for categories over
//! infinite fields); the tests run it on every construction.
//!
//! ```
//! use caylex_cap::fusion::examples;
//! use caylex_cap::Field;
//! // The Fibonacci category: d_τ = φ, θ_τ = e^{4πi/5}, central charge
//! // 14/5 (mod 4), all exact in Q(ζ_5).
//! let fib = examples::fibonacci()?;
//! let k = fib.field();
//! let twist = &fib.twists()?[1];
//! assert_eq!(k.as_root_of_unity(twist), Some((2, 5)));
//! assert!(fib.is_modular()?);
//! assert_eq!(fib.central_charge_mod_4()?, (14, 5));
//! fib.check_modular_relations()?;
//! # Ok::<(), caylex_cap::Error>(())
//! ```
//!
//! ```
//! use caylex_bsgs::PermutationGroup;
//! use caylex_cap::representations::Representations;
//! use caylex_cap::resolutions;
//! use caylex_permutation::Permutation;
//! // H^n(S_3, F_3) = Ext^n_{F_3[S_3]}(F_3, F_3): 1, 0, 0, 1, 1, 0, 0, 1.
//! let s3 = PermutationGroup::new(
//!     3,
//!     vec![Permutation::new(vec![1, 0, 2])?, Permutation::new(vec![1, 2, 0])?],
//! )?;
//! let reps = Representations::of_group(&s3, 3, 100)?;
//! let k = reps.trivial();
//! let dims = resolutions::ext_dimensions(&reps, &k, &k, 7)?;
//! assert_eq!(dims, vec![1, 0, 0, 1, 1, 0, 0, 1]);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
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
pub mod complexes;
pub mod constructions;
mod copresheaves;
pub mod diagrams;
pub mod duality;
mod error;
pub mod field;
mod finite;
mod finsets;
pub mod functor;
pub mod fusion;
pub mod gsets;
pub mod hom_structure;
pub mod homsearch;
pub mod limits;
mod matrices;
pub mod migration;
pub mod monoidal;
mod presheaf_topos;
mod relations;
pub mod representations;
pub mod resolutions;
pub mod rewriting;
pub mod search;
pub mod structure;
pub mod subobjects;
mod symmetry;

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
pub use duality::{
    CanonicalPivotal, DaggerCategory, DaggerMonoidalCategory, DaggerSymmetricMonoidalCategory,
    PivotalCategory, RigidClosed, RigidMonoidalCategory, SphericalCategory,
};
pub use error::{Error, Result};
pub use field::{
    Cyclotomic, CyclotomicNumber, CyclotomicReduction, DenseMatrix, Field, FiniteField,
};
pub use finite::FiniteCategory;
pub use finsets::{FinMap, FinSets};
pub use functor::{
    Composite, Functor, IdentityFunctor, IdentityTransformation, NaturalTransformation,
    OppositeFunctor, PostWhiskering, PreWhiskering, VerticalComposite,
};
pub use fusion::{FusionCategory, FusionMorphism, FusionRules};
pub use gsets::{Equivariant, GAction, GSet, GSets};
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
pub use relations::{FinRel, Relation};
pub use structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};
pub use subobjects::HasSubobjectLattice;
