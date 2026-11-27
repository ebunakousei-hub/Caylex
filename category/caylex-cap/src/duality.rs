//! Daggers and duals in monoidal categories: dagger categories (an
//! involutive identity-on-objects contravariant functor `†`), rigid
//! monoidal categories (every object has a left dual), pivotal categories
//! (left duals that are also right duals, compatibly) and spherical
//! categories (whose left and right traces agree); with the constructions
//! derived from them (mates, traces, dimensions, the morphism to the
//! double dual, the twist of a braided pivotal category) and two derived
//! structures ([`RigidClosed`], [`CanonicalPivotal`]). In CAP these are
//! part of `RigidSymmetricClosedMonoidalCategories` (`DualOnObjects`,
//! `DualOnMorphisms`, `EvaluationForDual`, `CoevaluationForDual`,
//! `MorphismToBidual`, `TraceMap`, `RankMorphism`), from my knowledge of it
//! (not checked here against its documentation).
//!
//! **Conventions** (those of EGNO, *Tensor categories*, §2.10, written in
//! diagrammatic order). A left dual of `a` is `a*` with `ev_a: a* ⊗ a → 1`
//! and `coev_a: 1 → a ⊗ a*` satisfying the snake identities
//!
//! ```text
//! a → 1 ⊗ a → (a ⊗ a*) ⊗ a → a ⊗ (a* ⊗ a) → a ⊗ 1 → a        = id_a
//! a* → a* ⊗ 1 → a* ⊗ (a ⊗ a*) → (a* ⊗ a) ⊗ a* → 1 ⊗ a* → a*  = id_{a*}
//! ```
//!
//! (with `coev ⊗ id`, `α`, `id ⊗ ev` in the first and `id ⊗ coev`, `α⁻¹`,
//! `ev ⊗ id` in the second). A right dual of `a` on the same object is
//! `ev'_a: a ⊗ a* → 1`, `coev'_a: 1 → a* ⊗ a` with the mirrored snakes.
//!
//! **Pivotal structures as right duals.** Right duality data `(ev', coev')`
//! on `a*` make `a` a left dual of `a*`, so by the uniqueness of left duals
//! they correspond to the isomorphisms `δ_a: a → a**` (the left dual of
//! `a*`), `ev'_a = (δ_a ⊗ id) ; ev_{a*}` ([`morphism_to_bidual`] computes
//! `δ`). A pivotal structure is such a `δ` that is natural and monoidal.
//! [`PivotalCategory`] gives the right duality data, and
//! [`crate::check::pivotal_axioms`] verifies the two conditions in these
//! terms:
//!
//! - **Naturality** iff the left and right mates agree, `f^∨ = f^{∨'}` for
//!   every `f: a → b` ([`left_dual_on_morphisms`],
//!   [`right_dual_on_morphisms`]). Proof: `f^{∨'}` is the unique `g: b* →
//!   a*` with `(id_a ⊗ g) ; ev'_a = (f ⊗ id) ; ev'_b`; substituting `ev'`
//!   and using the left mate `g^∨: a** → b**` of `g` (the unique morphism
//!   with `(g^∨ ⊗ id) ; ev_{b*} = (id ⊗ g) ; ev_{a*}`), this reads `((δ_a ;
//!   g^∨) ⊗ id) ; ev_{b*} = ((f ; δ_b) ⊗ id) ; ev_{b*}`, that is `δ_a ;
//!   g^∨ = f ; δ_b`, as `h ↦ (h ⊗ id) ; ev_{b*}` is a bijection `Hom(a,
//!   b**) → Hom(a ⊗ b*, 1)`. Naturality says `δ_a ; f^{∨∨} = f ; δ_b`.
//!   As `δ_a` is invertible and `g ↦ g^∨` injective, the two say the same
//!   iff `f^{∨'} = f^∨`.
//! - **Monoidality** iff the two comparisons of duals of a tensor product
//!   agree: `b* ⊗ a*` is a left dual of `a ⊗ b` (composite evaluation and
//!   coevaluation) and a right dual (composite right data), and the
//!   isomorphisms `φ^L, φ^R: (a ⊗ b)* → b* ⊗ a*` that compare it with the
//!   chosen dual ([`dual_of_tensor_product`],
//!   [`right_dual_of_tensor_product`]) are equal. Proof (the record
//!   `docs/monoidal-2026-11-27.md` §2.2 writes it out): the monoidal
//!   structure of `(−)**` is `J_{a,b} = (φ^L_{b*,a*})⁻¹ ; (φ^L_{a,b})^∨:
//!   a** ⊗ b** → (a ⊗ b)**`. Under the bijection `h ↦ (h ⊗ id) ;
//!   ev_{(a⊗b)*}`, `δ_{a⊗b}` goes to `ev'_{a⊗b}`, and `(δ_a ⊗ δ_b) ; J`
//!   goes to `(id ⊗ φ^L) ; ev'^{comp}`: the mate property of
//!   `(φ^L_{a,b})^∨` and the definition of `φ^L_{b*,a*}` turn `(J ⊗ id) ;
//!   ev_{(a⊗b)*}` into `(id ⊗ φ^L) ; ev^{comp}_{b*,a*}`, and `ev'_x = (δ_x ⊗
//!   id) ; ev_{x*}` for `x = a, b` (with the naturality of `α`, `λ`) turns
//!   `((δ_a ⊗ δ_b) ⊗ id) ; ev^{comp}_{b*,a*}` into `ev'^{comp}`. So `δ_{a⊗b}
//!   = (δ_a ⊗ δ_b) ; J` iff `(id ⊗ φ^L) ; ev'^{comp} = ev'_{a⊗b}`, iff `φ^L
//!   = φ^R`, `φ^R` being the unique morphism with that property (`g ↦ (id ⊗
//!   g) ; ev'^{comp}` is a bijection, `a ⊗ b` being a left dual of `b* ⊗
//!   a*`). The unit condition `δ_1 = (1 ≅ 1**)` follows from the one at
//!   `(1, 1)` as `δ_1` is invertible. Both equivalences assume that the
//!   chosen left duals of the objects involved, `a*`, `b*` and `(a ⊗ b)*`
//!   included, satisfy the snakes (rigidity); [`crate::check`] checks them
//!   on the objects it is given and on their tensor products.
//!
//! **Traces.** For `f: a → a`, the left trace is `coev_a ; (f ⊗ id) ;
//! ev'_a` and the right trace `coev'_a ; (id ⊗ f) ; ev_a`, both
//! endomorphisms of `1`; a pivotal category is spherical when they agree
//! for every `f`, and the dimension of `a` is then the trace of `id_a`.
//!
//! **Twist.** In a braided pivotal category, `θ_a = (id ⊗ coev_a) ;
//! (σ_{a,a} ⊗ id) ; (id ⊗ ev'_a)` (with the associators and unitors that
//! make it a morphism `a → a`, [`twist`]); [`crate::check::ribbon_axioms`]
//! checks that it is a ribbon twist (balanced, and compatible with duals).
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::monoidal::{
    BraidedMonoidalCategory, ClosedMonoidalCategory, MonoidalCategory, SymmetricMonoidalCategory,
    delegate_monoidal, wrapper,
};

/// A dagger category: `f ↦ f†`, `Hom(a, b) → Hom(b, a)`, with `f†† = f`,
/// `id† = id` and `(f ; g)† = g† ; f†` (checked by
/// [`crate::check::dagger_axioms`]).
pub trait DaggerCategory: Category {
    /// `f†: b → a` for `f: a → b`.
    fn dagger(&self, f: &Self::Morphism) -> Result<Self::Morphism>;
}

/// A dagger monoidal category: `(f ⊗ g)† = f† ⊗ g†`, and the associators
/// and unitors are unitary ([`crate::check::dagger_monoidal_axioms`]).
pub trait DaggerMonoidalCategory: DaggerCategory + MonoidalCategory {}

/// A dagger symmetric monoidal category: also the braiding is unitary.
pub trait DaggerSymmetricMonoidalCategory:
    DaggerMonoidalCategory + SymmetricMonoidalCategory
{
}

/// A rigid monoidal category: every object `a` has a left dual `a*`, with
/// `ev_a: a* ⊗ a → 1` and `coev_a: 1 → a ⊗ a*` satisfying the snake
/// identities (see the module documentation;
/// [`crate::check::rigid_axioms`]).
pub trait RigidMonoidalCategory: MonoidalCategory {
    /// `a*`.
    fn dual_on_objects(&self, a: &Self::Object) -> Result<Self::Object>;
    /// `ev_a: a* ⊗ a → 1`.
    fn evaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `coev_a: 1 → a ⊗ a*`.
    fn coevaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `f*: b* → a*` for `f: a → b`, the left mate; the default is
    /// [`left_dual_on_morphisms`], which a category may compute directly.
    fn dual_on_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        left_dual_on_morphisms(self, f)
    }
}

/// A pivotal category: the left dual `a*` is also a right dual, with
/// `ev'_a: a ⊗ a* → 1` and `coev'_a: 1 → a* ⊗ a`, such that the
/// corresponding `δ: id ⇒ (−)**` is natural and monoidal (see the module
/// documentation; [`crate::check::pivotal_axioms`]).
pub trait PivotalCategory: RigidMonoidalCategory {
    /// `ev'_a: a ⊗ a* → 1`.
    fn right_evaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `coev'_a: 1 → a* ⊗ a`.
    fn right_coevaluation_for_dual(&self, a: &Self::Object) -> Result<Self::Morphism>;
}

/// A spherical category: a pivotal category whose left and right traces
/// agree on every endomorphism ([`crate::check::spherical_axioms`]).
pub trait SphericalCategory: PivotalCategory {}

/// `f_1 ; f_2 ; …`, the composite of a non-empty list.
fn chain<C: Category + ?Sized>(c: &C, morphisms: &[C::Morphism]) -> Result<C::Morphism> {
    c.pre_compose_list(morphisms)
}

/// `f* = (ev_b ⊗ id_{a*}) ∘ (id_{b*} ⊗ f ⊗ id_{a*}) ∘ (id_{b*} ⊗ coev_a)`,
/// the left mate of `f: a → b`: `b* → b* ⊗ 1 → b* ⊗ (a ⊗ a*) → (b* ⊗ a) ⊗
/// a* → (b* ⊗ b) ⊗ a* → 1 ⊗ a* → a*`.
pub fn left_dual_on_morphisms<C: RigidMonoidalCategory + ?Sized>(
    c: &C,
    f: &C::Morphism,
) -> Result<C::Morphism> {
    let (a, b) = (c.source(f), c.range(f));
    let (da, db) = (c.dual_on_objects(&a)?, c.dual_on_objects(&b)?);
    let (id_da, id_db) = (c.identity_morphism(&da), c.identity_morphism(&db));
    chain(
        c,
        &[
            c.right_unitor_inverse(&db)?,
            c.tensor_product_on_morphisms(&id_db, &c.coevaluation_for_dual(&a)?)?,
            c.associator_right_to_left(&db, &a, &da)?,
            c.tensor_product_on_morphisms(&c.tensor_product_on_morphisms(&id_db, f)?, &id_da)?,
            c.tensor_product_on_morphisms(&c.evaluation_for_dual(&b)?, &id_da)?,
            c.left_unitor(&da)?,
        ],
    )
}

/// The right mate of `f: a → b` in a pivotal category: `b* → 1 ⊗ b* → (a*
/// ⊗ a) ⊗ b* → a* ⊗ (a ⊗ b*) → a* ⊗ (b ⊗ b*) → a* ⊗ 1 → a*` (with
/// `coev'_a` and `ev'_b`).
pub fn right_dual_on_morphisms<C: PivotalCategory + ?Sized>(
    c: &C,
    f: &C::Morphism,
) -> Result<C::Morphism> {
    let (a, b) = (c.source(f), c.range(f));
    let (da, db) = (c.dual_on_objects(&a)?, c.dual_on_objects(&b)?);
    let (id_da, id_db) = (c.identity_morphism(&da), c.identity_morphism(&db));
    chain(
        c,
        &[
            c.left_unitor_inverse(&db)?,
            c.tensor_product_on_morphisms(&c.right_coevaluation_for_dual(&a)?, &id_db)?,
            c.associator_left_to_right(&da, &a, &db)?,
            c.tensor_product_on_morphisms(&id_da, &c.tensor_product_on_morphisms(f, &id_db)?)?,
            c.tensor_product_on_morphisms(&id_da, &c.right_evaluation_for_dual(&b)?)?,
            c.right_unitor(&da)?,
        ],
    )
}

/// `δ_a: a → a**` of a pivotal category, the comparison of the two left
/// duals `(a, ev'_a, coev'_a)` and `(a**, ev_{a*}, coev_{a*})` of `a*`: `a →
/// a ⊗ 1 → a ⊗ (a* ⊗ a**) → (a ⊗ a*) ⊗ a** → 1 ⊗ a** → a**`. It is the
/// unique morphism with `(δ_a ⊗ id) ; ev_{a*} = ev'_a`.
pub fn morphism_to_bidual<C: PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
) -> Result<C::Morphism> {
    let da = c.dual_on_objects(a)?;
    let dda = c.dual_on_objects(&da)?;
    chain(
        c,
        &[
            c.right_unitor_inverse(a)?,
            c.tensor_product_on_morphisms(&c.identity_morphism(a), &c.coevaluation_for_dual(&da)?)?,
            c.associator_right_to_left(a, &da, &dda)?,
            c.tensor_product_on_morphisms(
                &c.right_evaluation_for_dual(a)?,
                &c.identity_morphism(&dda),
            )?,
            c.left_unitor(&dda)?,
        ],
    )
}

/// The source of an endomorphism ([`Error::NotParallel`] if its source and
/// range differ).
fn endomorphism_object<C: Category + ?Sized>(c: &C, f: &C::Morphism) -> Result<C::Object> {
    let a = c.source(f);
    if c.range(f) != a {
        return Err(Error::NotParallel);
    }
    Ok(a)
}

/// The left trace `coev_a ; (f ⊗ id_{a*}) ; ev'_a: 1 → 1` of `f: a → a`.
pub fn left_trace<C: PivotalCategory + ?Sized>(c: &C, f: &C::Morphism) -> Result<C::Morphism> {
    let a = endomorphism_object(c, f)?;
    let da = c.dual_on_objects(&a)?;
    chain(
        c,
        &[
            c.coevaluation_for_dual(&a)?,
            c.tensor_product_on_morphisms(f, &c.identity_morphism(&da))?,
            c.right_evaluation_for_dual(&a)?,
        ],
    )
}

/// The right trace `coev'_a ; (id_{a*} ⊗ f) ; ev_a: 1 → 1` of `f: a → a`.
pub fn right_trace<C: PivotalCategory + ?Sized>(c: &C, f: &C::Morphism) -> Result<C::Morphism> {
    let a = endomorphism_object(c, f)?;
    let da = c.dual_on_objects(&a)?;
    chain(
        c,
        &[
            c.right_coevaluation_for_dual(&a)?,
            c.tensor_product_on_morphisms(&c.identity_morphism(&da), f)?,
            c.evaluation_for_dual(&a)?,
        ],
    )
}

/// The left dimension `tr_L(id_a)` (CAP's `RankMorphism` in the symmetric
/// case).
pub fn left_dimension<C: PivotalCategory + ?Sized>(c: &C, a: &C::Object) -> Result<C::Morphism> {
    left_trace(c, &c.identity_morphism(a))
}

/// The right dimension `tr_R(id_a)`.
pub fn right_dimension<C: PivotalCategory + ?Sized>(c: &C, a: &C::Object) -> Result<C::Morphism> {
    right_trace(c, &c.identity_morphism(a))
}

/// `σ_{a,b} ; σ_{b,a}: a ⊗ b → a ⊗ b`.
pub fn double_braiding<C: BraidedMonoidalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    c.pre_compose(&c.braiding(a, b)?, &c.braiding(b, a)?)
}

/// The twist `θ_a: a → a` of a braided pivotal category: `a → a ⊗ 1 → a ⊗
/// (a ⊗ a*) → (a ⊗ a) ⊗ a* → (a ⊗ a) ⊗ a* → a ⊗ (a ⊗ a*) → a ⊗ 1 → a`,
/// with `coev_a`, `σ_{a,a}` and `ev'_a`.
pub fn twist<C: BraidedMonoidalCategory + PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
) -> Result<C::Morphism> {
    let da = c.dual_on_objects(a)?;
    let (id_a, id_da) = (c.identity_morphism(a), c.identity_morphism(&da));
    chain(
        c,
        &[
            c.right_unitor_inverse(a)?,
            c.tensor_product_on_morphisms(&id_a, &c.coevaluation_for_dual(a)?)?,
            c.associator_right_to_left(a, a, &da)?,
            c.tensor_product_on_morphisms(&c.braiding(a, a)?, &id_da)?,
            c.associator_left_to_right(a, a, &da)?,
            c.tensor_product_on_morphisms(&id_a, &c.right_evaluation_for_dual(a)?)?,
            c.right_unitor(a)?,
        ],
    )
}

/// The composite evaluation `(b* ⊗ a*) ⊗ (a ⊗ b) → 1` that makes `b* ⊗ a*`
/// a left dual of `a ⊗ b`: `α`, `id ⊗ α⁻¹`, `id ⊗ (ev_a ⊗ id)`, `id ⊗ λ`,
/// `ev_b`.
fn composite_evaluation<C: RigidMonoidalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let ab = c.tensor_product_on_objects(a, b)?;
    let id_db = c.identity_morphism(&db);
    chain(
        c,
        &[
            c.associator_left_to_right(&db, &da, &ab)?,
            c.tensor_product_on_morphisms(&id_db, &c.associator_right_to_left(&da, a, b)?)?,
            c.tensor_product_on_morphisms(
                &id_db,
                &c.tensor_product_on_morphisms(
                    &c.evaluation_for_dual(a)?,
                    &c.identity_morphism(b),
                )?,
            )?,
            c.tensor_product_on_morphisms(&id_db, &c.left_unitor(b)?)?,
            c.evaluation_for_dual(b)?,
        ],
    )
}

/// The composite coevaluation `1 → (a ⊗ b) ⊗ (b* ⊗ a*)`: `coev_a`, `ρ⁻¹ ⊗
/// id`, `(id ⊗ coev_b) ⊗ id`, `α⁻¹ ⊗ id`, `α`.
fn composite_coevaluation<C: RigidMonoidalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let ab = c.tensor_product_on_objects(a, b)?;
    let id_da = c.identity_morphism(&da);
    chain(
        c,
        &[
            c.coevaluation_for_dual(a)?,
            c.tensor_product_on_morphisms(&c.right_unitor_inverse(a)?, &id_da)?,
            c.tensor_product_on_morphisms(
                &c.tensor_product_on_morphisms(
                    &c.identity_morphism(a),
                    &c.coevaluation_for_dual(b)?,
                )?,
                &id_da,
            )?,
            c.tensor_product_on_morphisms(&c.associator_right_to_left(a, b, &db)?, &id_da)?,
            c.associator_left_to_right(&ab, &db, &da)?,
        ],
    )
}

/// The composite right evaluation `(a ⊗ b) ⊗ (b* ⊗ a*) → 1`: `α`, `id ⊗
/// α⁻¹`, `id ⊗ (ev'_b ⊗ id)`, `id ⊗ λ`, `ev'_a`.
fn composite_right_evaluation<C: PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let dbda = c.tensor_product_on_objects(&db, &da)?;
    let id_a = c.identity_morphism(a);
    chain(
        c,
        &[
            c.associator_left_to_right(a, b, &dbda)?,
            c.tensor_product_on_morphisms(&id_a, &c.associator_right_to_left(b, &db, &da)?)?,
            c.tensor_product_on_morphisms(
                &id_a,
                &c.tensor_product_on_morphisms(
                    &c.right_evaluation_for_dual(b)?,
                    &c.identity_morphism(&da),
                )?,
            )?,
            c.tensor_product_on_morphisms(&id_a, &c.left_unitor(&da)?)?,
            c.right_evaluation_for_dual(a)?,
        ],
    )
}

/// The composite right coevaluation `1 → (b* ⊗ a*) ⊗ (a ⊗ b)`: `coev'_b`,
/// `ρ⁻¹ ⊗ id`, `(id ⊗ coev'_a) ⊗ id`, `α⁻¹ ⊗ id`, `α`.
fn composite_right_coevaluation<C: PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let dbda = c.tensor_product_on_objects(&db, &da)?;
    let id_b = c.identity_morphism(b);
    chain(
        c,
        &[
            c.right_coevaluation_for_dual(b)?,
            c.tensor_product_on_morphisms(&c.right_unitor_inverse(&db)?, &id_b)?,
            c.tensor_product_on_morphisms(
                &c.tensor_product_on_morphisms(
                    &c.identity_morphism(&db),
                    &c.right_coevaluation_for_dual(a)?,
                )?,
                &id_b,
            )?,
            c.tensor_product_on_morphisms(&c.associator_right_to_left(&db, &da, a)?, &id_b)?,
            c.associator_left_to_right(&dbda, a, b)?,
        ],
    )
}

/// `φ^L: (a ⊗ b)* → b* ⊗ a*`, the comparison of the chosen left dual of `a
/// ⊗ b` with the composite one: `D → D ⊗ 1 → D ⊗ ((a ⊗ b) ⊗ (b* ⊗ a*)) →
/// (D ⊗ (a ⊗ b)) ⊗ (b* ⊗ a*) → 1 ⊗ (b* ⊗ a*) → b* ⊗ a*` with the composite
/// coevaluation and `ev_{a⊗b}`. It is the unique morphism with `(φ^L ⊗ id)
/// ; ev^{comp} = ev_{a⊗b}`, an isomorphism.
pub fn dual_of_tensor_product<C: RigidMonoidalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let ab = c.tensor_product_on_objects(a, b)?;
    let d = c.dual_on_objects(&ab)?;
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let dbda = c.tensor_product_on_objects(&db, &da)?;
    chain(
        c,
        &[
            c.right_unitor_inverse(&d)?,
            c.tensor_product_on_morphisms(
                &c.identity_morphism(&d),
                &composite_coevaluation(c, a, b)?,
            )?,
            c.associator_right_to_left(&d, &ab, &dbda)?,
            c.tensor_product_on_morphisms(
                &c.evaluation_for_dual(&ab)?,
                &c.identity_morphism(&dbda),
            )?,
            c.left_unitor(&dbda)?,
        ],
    )
}

/// `φ^R: (a ⊗ b)* → b* ⊗ a*`, the comparison of the chosen right dual of
/// `a ⊗ b` with the composite one: `D → 1 ⊗ D → ((b* ⊗ a*) ⊗ (a ⊗ b)) ⊗ D →
/// (b* ⊗ a*) ⊗ ((a ⊗ b) ⊗ D) → (b* ⊗ a*) ⊗ 1 → b* ⊗ a*` with the composite
/// right coevaluation and `ev'_{a⊗b}`. It is the unique morphism with `(id ⊗
/// φ^R) ; ev'^{comp} = ev'_{a⊗b}`.
pub fn right_dual_of_tensor_product<C: PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<C::Morphism> {
    let ab = c.tensor_product_on_objects(a, b)?;
    let d = c.dual_on_objects(&ab)?;
    let (da, db) = (c.dual_on_objects(a)?, c.dual_on_objects(b)?);
    let dbda = c.tensor_product_on_objects(&db, &da)?;
    chain(
        c,
        &[
            c.left_unitor_inverse(&d)?,
            c.tensor_product_on_morphisms(
                &composite_right_coevaluation(c, a, b)?,
                &c.identity_morphism(&d),
            )?,
            c.associator_left_to_right(&dbda, &ab, &d)?,
            c.tensor_product_on_morphisms(
                &c.identity_morphism(&dbda),
                &c.right_evaluation_for_dual(&ab)?,
            )?,
            c.right_unitor(&dbda)?,
        ],
    )
}

/// The composite (left) evaluation of `b* ⊗ a*` as a dual of `a ⊗ b`, and
/// the composite right evaluation (for the checks).
pub(crate) fn composite_evaluations<C: PivotalCategory + ?Sized>(
    c: &C,
    a: &C::Object,
    b: &C::Object,
) -> Result<(C::Morphism, C::Morphism)> {
    Ok((
        composite_evaluation(c, a, b)?,
        composite_right_evaluation(c, a, b)?,
    ))
}

/// Whether `f†; f = id` and `f ; f† = id` (`f` is unitary).
pub fn is_unitary<C: DaggerCategory + ?Sized>(c: &C, f: &C::Morphism) -> Result<bool> {
    let d = c.dagger(f)?;
    Ok(
        c.is_equal_for_morphisms(&c.pre_compose(f, &d)?, &c.identity_morphism(&c.source(f)))
            && c.is_equal_for_morphisms(&c.pre_compose(&d, f)?, &c.identity_morphism(&c.range(f))),
    )
}

/// Whether `f ; f† = id_a` for `f: a → b` (`f` is an isometry).
pub fn is_isometry<C: DaggerCategory + ?Sized>(c: &C, f: &C::Morphism) -> Result<bool> {
    let d = c.dagger(f)?;
    Ok(c.is_equal_for_morphisms(&c.pre_compose(f, &d)?, &c.identity_morphism(&c.source(f))))
}

/// Whether `f = f†` (`f` is self-adjoint; an endomorphism).
pub fn is_self_adjoint<C: DaggerCategory + ?Sized>(c: &C, f: &C::Morphism) -> Result<bool> {
    Ok(c.is_equal_for_morphisms(f, &c.dagger(f)?))
}

/// The closed structure of a rigid monoidal category, `[a, b] = b ⊗ a*`,
/// with `ev: (b ⊗ a*) ⊗ a → b ⊗ (a* ⊗ a) → b ⊗ 1 → b` and the transpose of
/// `f: x ⊗ a → b` the composite `x → x ⊗ 1 → x ⊗ (a ⊗ a*) → (x ⊗ a) ⊗ a* →
/// b ⊗ a*`. That `g ↦ (g ⊗ id) ; ev` and the transpose are inverse is the
/// pair of snake identities; [`crate::check::closed_monoidal_axioms`]
/// verifies it on instances.
#[derive(Clone, Debug, PartialEq)]
pub struct RigidClosed<C>(pub C);
wrapper!(RigidClosed);
delegate_monoidal!(RigidClosed);

impl<C: RigidMonoidalCategory> ClosedMonoidalCategory for RigidClosed<C> {
    fn internal_hom_on_objects(&self, a: &C::Object, b: &C::Object) -> Result<C::Object> {
        let c = &self.0;
        c.tensor_product_on_objects(b, &c.dual_on_objects(a)?)
    }
    fn closed_monoidal_evaluation(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        let c = &self.0;
        let da = c.dual_on_objects(a)?;
        chain(
            c,
            &[
                c.associator_left_to_right(b, &da, a)?,
                c.tensor_product_on_morphisms(&c.identity_morphism(b), &c.evaluation_for_dual(a)?)?,
                c.right_unitor(b)?,
            ],
        )
    }
    /// [`Error::NotADiagram`] unless `f: x ⊗ a → b`.
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &C::Object,
        a: &C::Object,
        b: &C::Object,
        f: &C::Morphism,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        if c.source(f) != c.tensor_product_on_objects(x, a)? || c.range(f) != *b {
            return Err(Error::NotADiagram);
        }
        let da = c.dual_on_objects(a)?;
        chain(
            c,
            &[
                c.right_unitor_inverse(x)?,
                c.tensor_product_on_morphisms(
                    &c.identity_morphism(x),
                    &c.coevaluation_for_dual(a)?,
                )?,
                c.associator_right_to_left(x, a, &da)?,
                c.tensor_product_on_morphisms(f, &c.identity_morphism(&da))?,
            ],
        )
    }
}

/// Delegates [`RigidMonoidalCategory`] to the wrapped category.
macro_rules! delegate_rigid {
    ($name:ident) => {
        impl<C: RigidMonoidalCategory> RigidMonoidalCategory for $name<C> {
            fn dual_on_objects(&self, a: &C::Object) -> Result<C::Object> {
                self.0.dual_on_objects(a)
            }
            fn evaluation_for_dual(&self, a: &C::Object) -> Result<C::Morphism> {
                self.0.evaluation_for_dual(a)
            }
            fn coevaluation_for_dual(&self, a: &C::Object) -> Result<C::Morphism> {
                self.0.coevaluation_for_dual(a)
            }
            fn dual_on_morphisms(&self, f: &C::Morphism) -> Result<C::Morphism> {
                self.0.dual_on_morphisms(f)
            }
        }
    };
}
delegate_rigid!(RigidClosed);

/// The pivotal structure of a symmetric rigid category given by its
/// symmetry: `ev'_a = σ_{a,a*} ; ev_a` and `coev'_a = coev_a ; σ_{a,a*}`.
///
/// It is spherical: `tr_R(f) = coev ; σ ; (id ⊗ f) ; ev = coev ; (f ⊗ id) ;
/// σ ; ev = tr_L(f)` by the naturality of `σ`. The corresponding `δ` is
/// Drinfeld's morphism `u_a = (id ⊗ coev_{a*}) ; (σ_{a,a*} ⊗ id) ; (ev_a ⊗
/// id)` ([`morphism_to_bidual`] with this `ev'`), natural, and monoidal in
/// a symmetric category because `u_{a⊗b} = (u_a ⊗ u_b) ; (σ_{b,a}
/// σ_{a,b})⁻¹` in any braided rigid category (EGNO, from my knowledge, not
/// checked here against the book). The tests verify it with
/// [`crate::check::pivotal_axioms`] on matrices and relations (strict) and
/// on `Rep(S_3)`, whose associator is not the identity.
///
/// The symmetry is needed already for the right duals: in a braided
/// category that is not symmetric these formulas need not satisfy the
/// right snakes (for the semion, the snake is `(R^{ss}_1)² = −1`). There
/// `coev'_a = coev_a ; σ⁻¹_{a*,a}` gives right duals, whose `δ` is again
/// `u`, natural but in general not monoidal (the semion: `σ_{s,s} ;
/// σ_{s,s} = −id` on `s ⊗ s = 1`); `tests/rigor_round4.rs` checks both on
/// the semion.
#[derive(Clone, Debug, PartialEq)]
pub struct CanonicalPivotal<C>(pub C);
wrapper!(CanonicalPivotal);
delegate_monoidal!(CanonicalPivotal);
delegate_rigid!(CanonicalPivotal);

impl<C: BraidedMonoidalCategory> BraidedMonoidalCategory for CanonicalPivotal<C> {
    fn braiding(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        self.0.braiding(a, b)
    }
    fn braiding_inverse(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        self.0.braiding_inverse(a, b)
    }
}
impl<C: SymmetricMonoidalCategory> SymmetricMonoidalCategory for CanonicalPivotal<C> {}

impl<C: SymmetricMonoidalCategory + RigidMonoidalCategory> PivotalCategory for CanonicalPivotal<C> {
    fn right_evaluation_for_dual(&self, a: &C::Object) -> Result<C::Morphism> {
        let c = &self.0;
        let da = c.dual_on_objects(a)?;
        c.pre_compose(&c.braiding(a, &da)?, &c.evaluation_for_dual(a)?)
    }
    fn right_coevaluation_for_dual(&self, a: &C::Object) -> Result<C::Morphism> {
        let c = &self.0;
        let da = c.dual_on_objects(a)?;
        c.pre_compose(&c.coevaluation_for_dual(a)?, &c.braiding(a, &da)?)
    }
}
impl<C: SymmetricMonoidalCategory + RigidMonoidalCategory> SphericalCategory
    for CanonicalPivotal<C>
{
}

impl<C: DaggerCategory> DaggerCategory for CanonicalPivotal<C> {
    fn dagger(&self, f: &C::Morphism) -> Result<C::Morphism> {
        self.0.dagger(f)
    }
}
impl<C: DaggerMonoidalCategory> DaggerMonoidalCategory for CanonicalPivotal<C> {}
impl<C: DaggerSymmetricMonoidalCategory> DaggerSymmetricMonoidalCategory for CanonicalPivotal<C> {}
