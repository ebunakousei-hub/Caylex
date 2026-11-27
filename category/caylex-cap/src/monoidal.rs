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
//! with codiagonals and creations. [`MatrixCategory`] itself: the Kronecker
//! product, `F_p^m ⊗ F_p^n = F_p^{m n}` with the basis `e_i ⊗ e_j` numbered
//! lexicographically, strictly associative and unital (the associators and
//! unitors are identities, as both bracketings number `((i, j), k)` and `(i,
//! (j, k))` alike), symmetric, and closed with `[V, W] = F_p^{dim V · dim
//! W}`, the matrix units. [`crate::check::monoidal_axioms`] and its
//! companions verify the axioms: pentagon, triangle, hexagons, naturality,
//! inverses, the bifunctor laws and the tensor–hom adjunction.
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::limits::{
    ConeOf, HasCoproducts, HasDirectProducts, HasInitialObject, HasTerminalObject,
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
    /// ⊗ id_a) ; ev = f`; `x` is the left factor of the source of `f`.
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &Self::Object,
        a: &Self::Object,
        b: &Self::Object,
        f: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// The inverse: `(g ⊗ id_a) ; ev` for `g: x → [a, b]`.
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        let lifted = self.tensor_product_on_morphisms(g, &self.identity_morphism(a))?;
        self.pre_compose(&lifted, &self.closed_monoidal_evaluation(a, b)?)
    }
}

/// Delegates [`Category`] and [`FiniteHomSets`] to the wrapped category.
macro_rules! wrapper {
    ($name:ident) => {
        impl<C: Category> Category for $name<C> {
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
            fn pre_compose(&self, f: &C::Morphism, g: &C::Morphism) -> Result<C::Morphism> {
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
        impl<C: FiniteHomSets> FiniteHomSets for $name<C> {
            fn morphisms(
                &self,
                a: &C::Object,
                b: &C::Object,
                limit: usize,
            ) -> Result<Vec<C::Morphism>> {
                self.0.morphisms(a, b, limit)
            }
        }
    };
}

/// The cartesian monoidal structure of a category with finite products:
/// `a ⊗ b = a × b`, unit the terminal object. Every morphism is built from
/// projections by universal morphisms, so the axioms hold by uniqueness.
#[derive(Clone, Debug, PartialEq)]
pub struct CartesianMonoidal<C>(pub C);
wrapper!(CartesianMonoidal);

impl<C: HasDirectProducts + HasTerminalObject> CartesianMonoidal<C> {
    fn product(&self, a: &C::Object, b: &C::Object) -> Result<ConeOf<C>> {
        self.0.direct_product(&[a.clone(), b.clone()])
    }
    /// `⟨tau_1, tau_2⟩` into `a × b`.
    fn pair(
        &self,
        a: &C::Object,
        b: &C::Object,
        test: &C::Object,
        tau: [C::Morphism; 2],
    ) -> Result<C::Morphism> {
        self.0
            .universal_morphism_into_direct_product(&self.product(a, b)?, test, &tau)
    }
    /// The diagonal `⟨id, id⟩: a → a × a` (Catlab's `mcopy`).
    pub fn diagonal(&self, a: &C::Object) -> Result<C::Morphism> {
        let id = self.0.identity_morphism(a);
        self.pair(a, a, a, [id.clone(), id])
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
    /// `⟨π_1 ; π_1, ⟨π_1 ; π_2, π_2⟩⟩`.
    fn associator_left_to_right(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let ab = self.product(a, b)?;
        let whole = self.product(&ab.vertex, x)?;
        let (p, q) = (&whole.legs[0], &whole.legs[1]);
        let to_a = c.pre_compose(p, &ab.legs[0])?;
        let to_b = c.pre_compose(p, &ab.legs[1])?;
        let bx = self.pair(b, x, &whole.vertex, [to_b, q.clone()])?;
        let bx_object = self.product(b, x)?.vertex;
        self.pair(a, &bx_object, &whole.vertex, [to_a, bx])
    }
    /// `⟨⟨π_1, π_2 ; π_1⟩, π_2 ; π_2⟩`.
    fn associator_right_to_left(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let bx = self.product(b, x)?;
        let whole = self.product(a, &bx.vertex)?;
        let (p, q) = (&whole.legs[0], &whole.legs[1]);
        let to_b = c.pre_compose(q, &bx.legs[0])?;
        let to_x = c.pre_compose(q, &bx.legs[1])?;
        let ab = self.pair(a, b, &whole.vertex, [p.clone(), to_b])?;
        let ab_object = self.product(a, b)?.vertex;
        self.pair(&ab_object, x, &whole.vertex, [ab, to_x])
    }
    /// `π_2: 1 × a → a`.
    fn left_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        Ok(self.product(&self.0.terminal_object()?, a)?.legs[1].clone())
    }
    /// `⟨!, id⟩`.
    fn left_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let one = self.0.terminal_object()?;
        self.pair(&one, a, a, [self.delete(a)?, self.0.identity_morphism(a)])
    }
    /// `π_1: a × 1 → a`.
    fn right_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        Ok(self.product(a, &self.0.terminal_object()?)?.legs[0].clone())
    }
    /// `⟨id, !⟩`.
    fn right_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        let one = self.0.terminal_object()?;
        self.pair(a, &one, a, [self.0.identity_morphism(a), self.delete(a)?])
    }
}

impl<C: HasDirectProducts + HasTerminalObject> BraidedMonoidalCategory for CartesianMonoidal<C> {
    /// `⟨π_2, π_1⟩: a × b → b × a`.
    fn braiding(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        let ab = self.product(a, b)?;
        self.pair(b, a, &ab.vertex, [ab.legs[1].clone(), ab.legs[0].clone()])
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
}

/// The cocartesian monoidal structure of a category with finite
/// coproducts: `a ⊗ b = a + b`, unit the initial object (the dual of
/// [`CartesianMonoidal`]).
#[derive(Clone, Debug, PartialEq)]
pub struct CocartesianMonoidal<C>(pub C);
wrapper!(CocartesianMonoidal);

impl<C: HasCoproducts + HasInitialObject> CocartesianMonoidal<C> {
    fn coproduct(&self, a: &C::Object, b: &C::Object) -> Result<ConeOf<C>> {
        self.0.coproduct(&[a.clone(), b.clone()])
    }
    /// `[tau_1, tau_2]` out of `a + b`.
    fn copair(
        &self,
        a: &C::Object,
        b: &C::Object,
        test: &C::Object,
        tau: [C::Morphism; 2],
    ) -> Result<C::Morphism> {
        self.0
            .universal_morphism_from_coproduct(&self.coproduct(a, b)?, test, &tau)
    }
    /// The codiagonal `[id, id]: a + a → a` (Catlab's `mmerge`).
    pub fn codiagonal(&self, a: &C::Object) -> Result<C::Morphism> {
        let id = self.0.identity_morphism(a);
        self.copair(a, a, a, [id.clone(), id])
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
    /// the injections of `a + (b + c)` and `ι'` those of `b + c`.
    fn associator_left_to_right(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let bx = self.coproduct(b, x)?;
        let whole = self.coproduct(a, &bx.vertex)?;
        let (i, j) = (&whole.legs[0], &whole.legs[1]);
        let from_b = c.pre_compose(&bx.legs[0], j)?;
        let from_x = c.pre_compose(&bx.legs[1], j)?;
        let ab = self.copair(a, b, &whole.vertex, [i.clone(), from_b])?;
        let ab_object = self.coproduct(a, b)?.vertex;
        self.copair(&ab_object, x, &whole.vertex, [ab, from_x])
    }
    /// `[ι_1 ; ι_1, [ι_2 ; ι_1, ι_2]]` into `(a + b) + c`.
    fn associator_right_to_left(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &C::Object,
    ) -> Result<C::Morphism> {
        let c = &self.0;
        let ab = self.coproduct(a, b)?;
        let whole = self.coproduct(&ab.vertex, x)?;
        let (i, j) = (&whole.legs[0], &whole.legs[1]);
        let from_a = c.pre_compose(&ab.legs[0], i)?;
        let from_b = c.pre_compose(&ab.legs[1], i)?;
        let bx = self.copair(b, x, &whole.vertex, [from_b, j.clone()])?;
        let bx_object = self.coproduct(b, x)?.vertex;
        self.copair(a, &bx_object, &whole.vertex, [from_a, bx])
    }
    /// `[!, id]: 0 + a → a`.
    fn left_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let zero = self.0.initial_object()?;
        self.copair(&zero, a, a, [self.create(a)?, self.0.identity_morphism(a)])
    }
    /// `ι_2: a → 0 + a`.
    fn left_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        Ok(self.coproduct(&self.0.initial_object()?, a)?.legs[1].clone())
    }
    /// `[id, !]: a + 0 → a`.
    fn right_unitor(&self, a: &C::Object) -> Result<C::Morphism> {
        let zero = self.0.initial_object()?;
        self.copair(a, &zero, a, [self.0.identity_morphism(a), self.create(a)?])
    }
    /// `ι_1: a → a + 0`.
    fn right_unitor_inverse(&self, a: &C::Object) -> Result<C::Morphism> {
        Ok(self.coproduct(a, &self.0.initial_object()?)?.legs[0].clone())
    }
}

impl<C: HasCoproducts + HasInitialObject> BraidedMonoidalCategory for CocartesianMonoidal<C> {
    /// `[ι_2, ι_1]: a + b → b + a`.
    fn braiding(&self, a: &C::Object, b: &C::Object) -> Result<C::Morphism> {
        let ba = self.coproduct(b, a)?;
        self.copair(a, b, &ba.vertex, [ba.legs[1].clone(), ba.legs[0].clone()])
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
    /// column `j a + i`.
    fn braiding(&self, &a: &usize, &b: &usize) -> Result<Matrix> {
        permutation(self, times(a, b)?, times(b, a)?, |r| (r % b) * a + r / b)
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
}
