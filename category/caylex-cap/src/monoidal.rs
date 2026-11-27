//! Monoidal structure (CAP's `MonoidalCategories`: `TensorUnit`,
//! `TensorProductOnObjects`, `TensorProductOnMorphisms`,
//! `AssociatorLeftToRight`, `LeftUnitor`, `RightUnitor`, `Braiding`,
//! `InternalHomOnObjects`, `ClosedMonoidalLeftEvaluationMorphism`,
//! `TensorProductToInternalHomAdjunctionMap`; Catlab's symmetric monoidal
//! categories with `mcopy`, `delete`, `mmerge`, `create`).
//!
//! **Instances.** [`CartesianMonoidal`]: any category with finite products,
//! `⊗ = ×` and unit the terminal object, symmetric, with diagonals and
//! deletions, and closed when the category is cartesian closed.
//! [`CocartesianMonoidal`]: the dual, `⊗ = +` and unit the initial object,
//! with codiagonals and creations (not closed in general). [`MatrixCategory`]
//! itself: the Kronecker product, `F_p^m ⊗ F_p^n = F_p^{m n}` with the basis
//! `e_i ⊗ e_j` numbered lexicographically, strictly associative and unital
//! (the associators and unitors are identities, as both bracketings number
//! `((i, j), k)` and `(i, (j, k))` alike), symmetric, and closed with `[V,
//! W] = F_p^{dim V · dim W}`, the matrix units. The product category of two
//! monoidal categories is monoidal componentwise
//! ([`crate::ProductCategory`]). [`crate::check::monoidal_axioms`] and its
//! companions verify the axioms: pentagon, triangle, hexagons, naturality,
//! inverses, the bifunctor laws and the tensor–hom adjunction.
//!
//! **Errors.** The operations check their input as the underlying
//! operations do: a tensor product of objects is an error when the product
//! (coproduct) is ([`Error::TooLarge`], say), and both directions of the
//! adjunction refuse a morphism with the wrong ends ([`Error::NotADiagram`];
//! the default inverse of the transpose checks that `g` goes into `[a, b]`).
//! A binary product (coproduct) cone of the underlying category with other
//! than two legs is [`Error::WrongLength`].
use crate::category::Category;
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoproducts, HasDirectProducts, HasInitialObject, HasTerminalObject,
};
use crate::matrices::{Matrix, MatrixCategory};
use crate::structure::CartesianClosed;

/// A monoidal category: a bifunctor `⊗` with a unit `1`, associative and
/// unital up to the natural isomorphisms below, which satisfy the pentagon
/// and triangle axioms.
pub trait MonoidalCategory: Category {
    fn tensor_unit(&self) -> Result<Self::Object>;
    fn tensor_product_on_objects(&self, a: &Self::Object, b: &Self::Object)
    -> Result<Self::Object>;
    /// `f ⊗ g: a ⊗ b → a' ⊗ b'` for `f: a → a'` and `g: b → b'`.
    fn tensor_product_on_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// `α: (a ⊗ b) ⊗ c → a ⊗ (b ⊗ c)`.
    fn associator_left_to_right(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        c: &Self::Object,
    ) -> Result<Self::Morphism>;
    /// `α⁻¹: a ⊗ (b ⊗ c) → (a ⊗ b) ⊗ c`.
    fn associator_right_to_left(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        c: &Self::Object,
    ) -> Result<Self::Morphism>;
    /// `λ: 1 ⊗ a → a`.
    fn left_unitor(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `λ⁻¹: a → 1 ⊗ a`.
    fn left_unitor_inverse(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `ρ: a ⊗ 1 → a`.
    fn right_unitor(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `ρ⁻¹: a → a ⊗ 1`.
    fn right_unitor_inverse(&self, a: &Self::Object) -> Result<Self::Morphism>;
}

/// A braided monoidal category: natural isomorphisms `σ: a ⊗ b → b ⊗ a`
/// satisfying the two hexagon axioms.
pub trait BraidedMonoidalCategory: MonoidalCategory {
    fn braiding(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism>;
    /// `σ⁻¹: b ⊗ a → a ⊗ b`.
    fn braiding_inverse(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Morphism>;
}

/// A symmetric monoidal category: a braiding with `σ_{a, b} ; σ_{b, a} =
/// id`, so that `σ⁻¹_{a, b} = σ_{b, a}`.
pub trait SymmetricMonoidalCategory: BraidedMonoidalCategory {}

/// A closed monoidal category: `− ⊗ a` has a right adjoint `[a, −]`,
/// `Hom(x ⊗ a, b) ≅ Hom(x, [a, b])` naturally in `x`.
pub trait ClosedMonoidalCategory: MonoidalCategory {
    /// `[a, b]`.
    fn internal_hom_on_objects(&self, a: &Self::Object, b: &Self::Object) -> Result<Self::Object>;
    /// `ev: [a, b] ⊗ a → b`.
    fn closed_monoidal_evaluation(
        &self,
        a: &Self::Object,
        b: &Self::Object,
    ) -> Result<Self::Morphism>;
    /// The transpose `x → [a, b]` of `f: x ⊗ a → b`, the unique `g` with `(g
    /// ⊗ id_a) ; ev = f`; `x` is the left factor of the source of `f`. An
    /// error unless `f` goes from `x ⊗ a` to `b` ([`Error::NotADiagram`] for
    /// the instances of this crate).
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &Self::Object,
        a: &Self::Object,
        b: &Self::Object,
        f: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The inverse: `(g ⊗ id_a) ; ev` for `g: x → [a, b]`
    /// ([`Error::NotADiagram`] unless `g` goes into `[a, b]`). The default
    /// computes it so; a category may compute it directly.
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        // Without this check, `g: x → y` with `y ≠ [a, b]` would still give
        // a composite whenever `y ⊗ a = [a, b] ⊗ a` (for `a` an empty set
        // or the zero space, say).
        if self.range(g) != self.internal_hom_on_objects(a, b)? {
            return Err(Error::NotADiagram);
        }
        let lifted = self.tensor_product_on_morphisms(g, &self.identity_morphism(a))?;
        self.pre_compose(&lifted, &self.closed_monoidal_evaluation(a, b)?)
    }
}

/// Delegates [`Category`] and [`crate::FiniteHomSets`] to the wrapped
/// category of a newtype `$name<C>(pub C)`. With [`delegate_monoidal!`]
/// (and `delegate_rigid!` of [`crate::duality`]), the wrappers of this
/// crate that add one structure ([`CartesianMonoidal`],
/// [`crate::RigidClosed`], [`crate::CanonicalPivotal`]) keep the rest of
/// the wrapped category. The paths are absolute, so the macros need no
/// imports where they are used.
macro_rules! delegate_category {
    ($name:ident) => {
        impl<C: $crate::category::Category> $crate::category::Category for $name<C> {
            type Object = C::Object;
            type Morphism = C::Morphism;
            fn source(&self, f: &C::Morphism) -> C::Object {
                self.0.source(f)
            }
            fn range(&self, f: &C::Morphism) -> C::Object {
                self.0.range(f)
            }
            fn identity_morphism(&self, a: &C::Object) -> C::Morphism {
                self.0.identity_morphism(a)
            }
            fn pre_compose(&self, f: &C::Morphism, g: &C::Morphism) -> $crate::Result<C::Morphism> {
                self.0.pre_compose(f, g)
            }
            fn is_equal_for_morphisms(&self, f: &C::Morphism, g: &C::Morphism) -> bool {
                self.0.is_equal_for_morphisms(f, g)
            }
            fn is_well_defined_object(&self, a: &C::Object) -> bool {
                self.0.is_well_defined_object(a)
            }
            fn is_well_defined_morphism(&self, f: &C::Morphism) -> bool {
                self.0.is_well_defined_morphism(f)
            }
        }
        impl<C: $crate::category::FiniteHomSets> $crate::category::FiniteHomSets for $name<C> {
            fn morphisms(
                &self,
                a: &C::Object,
                b: &C::Object,
                limit: usize,
            ) -> $crate::Result<Vec<C::Morphism>> {
                self.0.morphisms(a, b, limit)
            }
        }
    };
}
pub(crate) use delegate_category;

/// Delegates [`MonoidalCategory`] to the wrapped category (see
/// [`delegate_category!`]).
macro_rules! delegate_monoidal {
    ($name:ident) => {
        impl<C: $crate::monoidal::MonoidalCategory> $crate::monoidal::MonoidalCategory
            for $name<C>
        {
            fn tensor_unit(&self) -> $crate::Result<C::Object> {
                self.0.tensor_unit()
            }
            fn tensor_product_on_objects(
                &self,
                a: &C::Object,
                b: &C::Object,
            ) -> $crate::Result<C::Object> {
                self.0.tensor_product_on_objects(a, b)
            }
            fn tensor_product_on_morphisms(
                &self,
                f: &C::Morphism,
                g: &C::Morphism,
            ) -> $crate::Result<C::Morphism> {
                self.0.tensor_product_on_morphisms(f, g)
            }
            fn associator_left_to_right(
                &self,
                a: &C::Object,
                b: &C::Object,
                c: &C::Object,
            ) -> $crate::Result<C::Morphism> {
                self.0.associator_left_to_right(a, b, c)
            }
            fn associator_right_to_left(
                &self,
                a: &C::Object,
                b: &C::Object,
                c: &C::Object,
            ) -> $crate::Result<C::Morphism> {
                self.0.associator_right_to_left(a, b, c)
            }
            fn left_unitor(&self, a: &C::Object) -> $crate::Result<C::Morphism> {
                self.0.left_unitor(a)
            }
            fn left_unitor_inverse(&self, a: &C::Object) -> $crate::Result<C::Morphism> {
                self.0.left_unitor_inverse(a)
            }
            fn right_unitor(&self, a: &C::Object) -> $crate::Result<C::Morphism> {
                self.0.right_unitor(a)
            }
            fn right_unitor_inverse(&self, a: &C::Object) -> $crate::Result<C::Morphism> {
                self.0.right_unitor_inverse(a)
            }
        }
    };
}
pub(crate) use delegate_monoidal;

/// The two legs of a cone computed for two objects ([`Error::WrongLength`]
/// if the category gave another number, rather than a panic).
fn two_legs<'a, O, M>(cone: &'a Cone<O, M>, what: &'static str) -> Result<[&'a M; 2]> {
    match cone.legs.as_slice() {
        [first, second] => Ok([first, second]),
        legs => Err(Error::WrongLength {
            what,
            expected: 2,
            actual: legs.len(),
        }),
    }
}

/// [`two_legs`], taking the legs (so that a leg is moved out of its cone
/// rather than copied).
fn into_two_legs<M>(legs: Vec<M>, what: &'static str) -> Result<[M; 2]> {
    <[M; 2]>::try_from(legs).map_err(|legs| Error::WrongLength {
        what,
        expected: 2,
        actual: legs.len(),
    })
}

const PRODUCT_LEGS: &str = "legs of a binary product";
const COPRODUCT_LEGS: &str = "legs of a binary coproduct";

/// The cartesian monoidal structure of a category with finite products:
/// `a ⊗ b = a × b`, unit the terminal object. Every morphism is built from
/// projections by universal morphisms, so the axioms hold by uniqueness.
#[derive(Clone, Debug, PartialEq)]
pub struct CartesianMonoidal<C>(pub C);
delegate_category!(CartesianMonoidal);

impl<C: HasDirectProducts + HasTerminalObject> CartesianMonoidal<C> {
    fn product(&self, a: &C::Object, b: &C::Object) -> Result<ConeOf<C>> {
        self.0.direct_product(&[a.clone(), b.clone()])
    }
    /// `⟨tau_1, tau_2⟩: test → a × b`, into the product cone of `a` and `b`.
    fn pair(
        &self,
        product: &ConeOf<C>,
        test: &C::Object,
        tau: [C::Morphism; 2],
    ) -> Result<C::Morphism> {
        self.0
            .universal_morphism_into_direct_product(product, test, &tau)
    }
    /// The diagonal `⟨id, id⟩: a → a × a` (Catlab's `mcopy`).
    pub fn diagonal(&self, a: &C::Object) -> Result<C::Morphism> {
        let id = self.0.identity_morphism(a);
        self.pair(&self.product(a, a)?, a, [id.clone(), id])
    }
    /// The deletion `a → 1` (Catlab's `delete`).
    pub fn delete(&self, a: &C::Object) -> Result<C::Morphism> {
        self.0
            .universal_morphism_into_terminal_object(&self.0.terminal_object()?, a)
    }
}

impl<C: HasDirectProducts + HasTerminalObject> MonoidalCategory for CartesianMonoidal<C> {
    fn tensor_unit(&self) -> Result<C::Object> {
        self.0.terminal_object()
    }
    fn tensor_product_on_objects(&self, a: &C::Object, b: &C::Object) -> Result<C::Object> {
        Ok(self.product(a, b)?.vertex)
    }
    fn tensor_product_on_morphisms(&self, f: &C::Morphism, g: &C::Morphism) -> Result<C::Morphism> {
        let c = &self.0;
        let source = self.product(&c.source(f), &c.source(g))?;
        let range = self.product(&c.range(f), &c.range(g))?;
        c.direct_product_on_morphisms(&source, &[f.clone(), g.clone()], &range)
    }
    /// `⟨π_1 ; π_1, ⟨π_1 ; π_2, π_2⟩⟩`, from the four product cones it
    /// involves, each computed once (and dropped once used, so that no more
    /// of them are kept at a time than the universal morphisms need).
    fn associator_left_to_right(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let (whole, to_a, to_b, q) = {
            let ab = self.product(a, b)?;
            let Cone { vertex, legs } = self.product(&ab.vertex, x)?;
            let [p, q] = into_two_legs(legs, PRODUCT_LEGS)?;
            let [to_a, to_b] = two_legs(&ab, PRODUCT_LEGS)?;
            (
                vertex,
                c.pre_compose(&p, to_a)?,
                c.pre_compose(&p, to_b)?,
                q,
            )
        };
        let (into_bx, bx) = {
            let bx = self.product(b, x)?;
            (self.pair(&bx, &whole, [to_b, q])?, bx.vertex)
        };
        self.pair(&self.product(a, &bx)?, &whole, [to_a, into_bx])
    }
    /// `⟨⟨π_1, π_2 ; π_1⟩, π_2 ; π_2⟩`, from the four product cones it
    /// involves, each computed once (and dropped once used).
    fn associator_right_to_left(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let (whole, p, to_b, to_x) = {
            let bx = self.product(b, x)?;
            let Cone { vertex, legs } = self.product(a, &bx.vertex)?;
            let [p, q] = into_two_legs(legs, PRODUCT_LEGS)?;
            let [to_b, to_x] = two_legs(&bx, PRODUCT_LEGS)?;
            (
                vertex,
                p,
                c.pre_compose(&q, to_b)?,
                c.pre_compose(&q, to_x)?,
            )
        };
        let (into_ab, ab) = {
            let ab = self.product(a, b)?;
            (self.pair(&ab, &whole, [p, to_b])?, ab.vertex)
        };
        self.pair(&self.product(&ab, x)?, &whole, [into_ab, to_x])
    }
    /// `π_2: 1 × a → a`.
    fn left_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let product = self.product(&self.0.terminal_object()?, a)?;
        let [_, q] = into_two_legs(product.legs, PRODUCT_LEGS)?;
        Ok(q)
    }
    /// `⟨!, id⟩`.
    fn left_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let one = self.0.terminal_object()?;
        let delete = self.0.universal_morphism_into_terminal_object(&one, a)?;
        let id = self.0.identity_morphism(a);
        self.pair(&self.product(&one, a)?, a, [delete, id])
    }
    /// `π_1: a × 1 → a`.
    fn right_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let product = self.product(a, &self.0.terminal_object()?)?;
        let [p, _] = into_two_legs(product.legs, PRODUCT_LEGS)?;
        Ok(p)
    }
    /// `⟨id, !⟩`.
    fn right_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let one = self.0.terminal_object()?;
        let delete = self.0.universal_morphism_into_terminal_object(&one, a)?;
        let id = self.0.identity_morphism(a);
        self.pair(&self.product(a, &one)?, a, [id, delete])
    }
}

impl<C: HasDirectProducts + HasTerminalObject> BraidedMonoidalCategory for CartesianMonoidal<C> {
    /// `⟨π_2, π_1⟩: a × b → b × a`. When `a = b` the product cone of `a × a`
    /// serves twice; otherwise its projections are moved into the family
    /// (not copied) before the cone of `b × a` is computed.
    fn braiding(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        let ab = self.product(a, b)?;
        if a == b {
            let [p, q] = two_legs(&ab, PRODUCT_LEGS)?;
            let tau = [q.clone(), p.clone()];
            return self.pair(&ab, &ab.vertex, tau);
        }
        let Cone { vertex, legs } = ab;
        let [p, q] = into_two_legs(legs, PRODUCT_LEGS)?;
        self.pair(&self.product(b, a)?, &vertex, [q, p])
    }
    fn braiding_inverse(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        self.braiding(b, a)
    }
}
impl<C: HasDirectProducts + HasTerminalObject> SymmetricMonoidalCategory for CartesianMonoidal<C> {}

impl<C: CartesianClosed + HasTerminalObject> ClosedMonoidalCategory for CartesianMonoidal<C> {
    fn internal_hom_on_objects(&self, a: &C::Object, b: &C::Object) -> Result<C::Object> {
        self.0.exponential(a, b)
    }
    fn closed_monoidal_evaluation(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        self.0.evaluation(a, b)
    }
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &C::Object,
        a: &C::Object,
        b: &C::Object,
        f: &C::Morphism,
    ) -> Result<C::Morphism> {
        self.0.cartesian_lambda(&self.product(x, a)?, b, f)
    }
    /// [`CartesianClosed::cartesian_lambda_elimination`], `(g × id_a) ; ev`,
    /// which a category may compute without the evaluation (finite sets do,
    /// in `O(|X| · |A|)` instead of the size of `B^A × A`); its default is
    /// the composite itself.
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        a: &C::Object,
        b: &C::Object,
        g: &C::Morphism,
    ) -> Result<C::Morphism> {
        if self.0.range(g) != self.0.exponential(a, b)? {
            return Err(Error::NotADiagram);
        }
        self.0.cartesian_lambda_elimination(a, b, g)
    }
}

/// The cocartesian monoidal structure of a category with finite
/// coproducts: `a ⊗ b = a + b`, unit the initial object (the dual of
/// [`CartesianMonoidal`]).
#[derive(Clone, Debug, PartialEq)]
pub struct CocartesianMonoidal<C>(pub C);
delegate_category!(CocartesianMonoidal);

impl<C: HasCoproducts + HasInitialObject> CocartesianMonoidal<C> {
    fn coproduct(&self, a: &C::Object, b: &C::Object) -> Result<ConeOf<C>> {
        self.0.coproduct(&[a.clone(), b.clone()])
    }
    /// `[tau_1, tau_2]: a + b → test`, out of the coproduct cone of `a` and
    /// `b`.
    fn copair(
        &self,
        coproduct: &ConeOf<C>,
        test: &C::Object,
        tau: [C::Morphism; 2],
    ) -> Result<C::Morphism> {
        self.0
            .universal_morphism_from_coproduct(coproduct, test, &tau)
    }
    /// The codiagonal `[id, id]: a + a → a` (Catlab's `mmerge`).
    pub fn codiagonal(&self, a: &C::Object) -> Result<C::Morphism> {
        let id = self.0.identity_morphism(a);
        self.copair(&self.coproduct(a, a)?, a, [id.clone(), id])
    }
    /// The creation `0 → a` (Catlab's `create`).
    pub fn create(&self, a: &C::Object) -> Result<C::Morphism> {
        self.0
            .universal_morphism_from_initial_object(&self.0.initial_object()?, a)
    }
}

impl<C: HasCoproducts + HasInitialObject> MonoidalCategory for CocartesianMonoidal<C> {
    fn tensor_unit(&self) -> Result<C::Object> {
        self.0.initial_object()
    }
    fn tensor_product_on_objects(&self, a: &C::Object, b: &C::Object) -> Result<C::Object> {
        Ok(self.coproduct(a, b)?.vertex)
    }
    fn tensor_product_on_morphisms(&self, f: &C::Morphism, g: &C::Morphism) -> Result<C::Morphism> {
        let c = &self.0;
        let source = self.coproduct(&c.source(f), &c.source(g))?;
        let range = self.coproduct(&c.range(f), &c.range(g))?;
        c.coproduct_on_morphisms(&source, &[f.clone(), g.clone()], &range)
    }
    /// `[[ι_1, ι'_1 ; ι_2], ι'_2 ; ι_2]: (a + b) + c → a + (b + c)`, with `ι`
    /// the injections of `a + (b + c)` and `ι'` those of `b + c`, from the
    /// four coproduct cones it involves, each computed once (and dropped
    /// once used).
    fn associator_left_to_right(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let (whole, i, from_b, from_x) = {
            let bx = self.coproduct(b, x)?;
            let Cone { vertex, legs } = self.coproduct(a, &bx.vertex)?;
            let [i, j] = into_two_legs(legs, COPRODUCT_LEGS)?;
            let [from_b, from_x] = two_legs(&bx, COPRODUCT_LEGS)?;
            (
                vertex,
                i,
                c.pre_compose(from_b, &j)?,
                c.pre_compose(from_x, &j)?,
            )
        };
        let (out_of_ab, ab) = {
            let ab = self.coproduct(a, b)?;
            (self.copair(&ab, &whole, [i, from_b])?, ab.vertex)
        };
        self.copair(&self.coproduct(&ab, x)?, &whole, [out_of_ab, from_x])
    }
    /// `[ι_1 ; ι_1, [ι_2 ; ι_1, ι_2]]` into `(a + b) + c`, from the four
    /// coproduct cones it involves, each computed once (and dropped once
    /// used).
    fn associator_right_to_left(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let (whole, j, from_a, from_b) = {
            let ab = self.coproduct(a, b)?;
            let Cone { vertex, legs } = self.coproduct(&ab.vertex, x)?;
            let [i, j] = into_two_legs(legs, COPRODUCT_LEGS)?;
            let [from_a, from_b] = two_legs(&ab, COPRODUCT_LEGS)?;
            (
                vertex,
                j,
                c.pre_compose(from_a, &i)?,
                c.pre_compose(from_b, &i)?,
            )
        };
        let (out_of_bx, bx) = {
            let bx = self.coproduct(b, x)?;
            (self.copair(&bx, &whole, [from_b, j])?, bx.vertex)
        };
        self.copair(&self.coproduct(a, &bx)?, &whole, [from_a, out_of_bx])
    }
    /// `[!, id]: 0 + a → a`.
    fn left_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let zero = self.0.initial_object()?;
        let create = self.0.universal_morphism_from_initial_object(&zero, a)?;
        let id = self.0.identity_morphism(a);
        self.copair(&self.coproduct(&zero, a)?, a, [create, id])
    }
    /// `ι_2: a → 0 + a`.
    fn left_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let coproduct = self.coproduct(&self.0.initial_object()?, a)?;
        let [_, j] = into_two_legs(coproduct.legs, COPRODUCT_LEGS)?;
        Ok(j)
    }
    /// `[id, !]: a + 0 → a`.
    fn right_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let zero = self.0.initial_object()?;
        let create = self.0.universal_morphism_from_initial_object(&zero, a)?;
        let id = self.0.identity_morphism(a);
        self.copair(&self.coproduct(a, &zero)?, a, [id, create])
    }
    /// `ι_1: a → a + 0`.
    fn right_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let coproduct = self.coproduct(a, &self.0.initial_object()?)?;
        let [i, _] = into_two_legs(coproduct.legs, COPRODUCT_LEGS)?;
        Ok(i)
    }
}

impl<C: HasCoproducts + HasInitialObject> BraidedMonoidalCategory for CocartesianMonoidal<C> {
    /// `[ι_2, ι_1]: a + b → b + a`. When `a = b` the coproduct cone of `a +
    /// a` serves twice; otherwise the injections of `b + a` are moved into
    /// the family (not copied) before the cone of `a + b` is computed.
    fn braiding(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        let ba = self.coproduct(b, a)?;
        if a == b {
            let [i, j] = two_legs(&ba, COPRODUCT_LEGS)?;
            let tau = [j.clone(), i.clone()];
            return self.copair(&ba, &ba.vertex, tau);
        }
        let Cone { vertex, legs } = ba;
        let [i, j] = into_two_legs(legs, COPRODUCT_LEGS)?;
        self.copair(&self.coproduct(a, b)?, &vertex, [j, i])
    }
    fn braiding_inverse(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        self.braiding(b, a)
    }
}
impl<C: HasCoproducts + HasInitialObject> SymmetricMonoidalCategory for CocartesianMonoidal<C> {}

/// `m n`, or [`Error::TooLarge`].
fn times(m: usize, n: usize) -> Result<usize> {
    m.checked_mul(n).ok_or(Error::TooLarge)
}

/// The `rows × cols` 0/1 matrix with a `1` at `(i, column(i))` in each row.
fn permutation(
    c: &MatrixCategory,
    rows: usize,
    cols: usize,
    column: impl Fn(usize) -> usize,
) -> Result<Matrix> {
    let mut entries = vec![0u32; times(rows, cols)?];
    for i in 0..rows {
        entries[i * cols + column(i)] = 1;
    }
    c.matrix(rows, cols, entries)
}

impl MonoidalCategory for MatrixCategory {
    fn tensor_unit(&self) -> Result<usize> {
        Ok(1)
    }
    fn tensor_product_on_objects(&self, &a: &usize, &b: &usize) -> Result<usize> {
        times(a, b)
    }
    /// The Kronecker product ([`MatrixCategory::kronecker`]).
    fn tensor_product_on_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.kronecker(f, g)
    }
    /// The identity: `e_{(i, j)} ⊗ e_k` and `e_i ⊗ e_{(j, k)}` are both
    /// basis vector number `(i b + j) c + k = i b c + j c + k`.
    fn associator_left_to_right(&self, &a: &usize, &b: &usize, &c: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(&times(times(a, b)?, c)?))
    }
    fn associator_right_to_left(&self, &a: &usize, &b: &usize, &c: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(&times(times(a, b)?, c)?))
    }
    fn left_unitor(&self, a: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(a))
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(a))
    }
    fn right_unitor(&self, a: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(a))
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        Ok(self.identity_morphism(a))
    }
}

impl BraidedMonoidalCategory for MatrixCategory {
    /// The permutation `e_i ⊗ e_j ↦ e_j ⊗ e_i`: row `i b + j` has its `1` in
    /// column `j a + i`. It is the identity when `a` or `b` is `1`.
    fn braiding(&self, &a: &usize, &b: &usize) -> Result<Matrix> {
        let n = times(a, b)?;
        if a == 1 || b == 1 {
            return Ok(self.identity_morphism(&n));
        }
        permutation(self, n, n, |r| (r % b) * a + r / b)
    }
    fn braiding_inverse(&self, a: &usize, b: &usize) -> Result<Matrix> {
        self.braiding(b, a)
    }
}
impl SymmetricMonoidalCategory for MatrixCategory {}

impl ClosedMonoidalCategory for MatrixCategory {
    /// `F_p^{a b}`, with basis the matrix units `E_{ij}: e_i ↦ e_j`
    /// numbered `i b + j`.
    fn internal_hom_on_objects(&self, &a: &usize, &b: &usize) -> Result<usize> {
        times(a, b)
    }
    /// `E_{ij} ⊗ e_k ↦ δ_{ik} e_j`: row `(i b + j) a + k` is `e_j` if `k =
    /// i`, else zero.
    fn closed_monoidal_evaluation(&self, &a: &usize, &b: &usize) -> Result<Matrix> {
        let rows = times(times(a, b)?, a)?;
        let mut entries = vec![0u32; times(rows, b)?];
        for i in 0..a {
            for j in 0..b {
                entries[((i * b + j) * a + i) * b + j] = 1;
            }
        }
        self.matrix(rows, b, entries)
    }
    /// `(λf)[ξ][i b + j] = f[ξ a + i][j]`: the image of `e_ξ` is the matrix
    /// whose row `i` is the image of `e_ξ ⊗ e_i`. Then row `(ξ, k)` of `(λf ⊗
    /// id_a) ; ev` is `Σ_j (λf)[ξ][k b + j] e_j`, row `ξ a + k` of `f`.
    /// [`Error::NotADiagram`] unless `f` is `x a × b`.
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        &x: &usize,
        &a: &usize,
        &b: &usize,
        f: &Matrix,
    ) -> Result<Matrix> {
        if f.rows() != times(x, a)? || f.cols() != b {
            return Err(Error::NotADiagram);
        }
        // Row `ξ` of `λf` is rows `ξ a .. ξ a + a` of `f`, one after another.
        self.matrix(x, times(a, b)?, f.entries().to_vec())
    }
    /// `(g ⊗ id_a) ; ev` read off `g`: by the transpose's formula, its row
    /// `ξ a + k` is `Σ_j g[ξ][k b + j] e_j`, so it has the entries of `g` in
    /// the same order, cut into rows of `b` (no Kronecker product and no
    /// matrix product). [`Error::NotADiagram`] unless `g` has `a b`
    /// columns.
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        &a: &usize,
        &b: &usize,
        g: &Matrix,
    ) -> Result<Matrix> {
        if g.cols() != times(a, b)? {
            return Err(Error::NotADiagram);
        }
        self.matrix(times(g.rows(), a)?, b, g.entries().to_vec())
    }
}
