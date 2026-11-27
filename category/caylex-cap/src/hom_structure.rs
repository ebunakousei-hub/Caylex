//! Homomorphism structures (CAP's `HomomorphismStructure`): each hom-set
//! `Hom(a, b)` of a category `C` represented by an object `H(a, b)` of a
//! category `V`, as the morphisms `1 → H(a, b)` out of a distinguished
//! object of `V`, functorially in `a` (contravariantly) and `b`.
//!
//! **Laws.** `ν: Hom(a, b) → Hom_V(1, H(a, b))` (CAP's
//! `InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure`)
//! is a bijection, with inverse [`HasHomomorphismStructure::interpret_as_morphism`]
//! (CAP's `…AsMorphism`), and natural: for `alpha: a' → a` and `beta: b →
//! b'`, `ν(alpha ; h ; beta) = ν(h) ; H(alpha, beta)`, where `H(alpha,
//! beta): H(a, b) → H(a', b')` (CAP's `HomomorphismStructureOnMorphisms`) is
//! a functor `C^op × C → V`. [`crate::check::homomorphism_structure`]
//! verifies them.
//!
//! **What it gives.** Questions about morphisms of `C` become questions
//! about morphisms of `V`: the lifts and colifts of `C` from those of `V`
//! ([`derived::lift`], [`derived::colift`]; so `C`-sets and finite
//! categories get lifts from finite sets, which [`ByListing`] and
//! [`crate::FiniteCategory`] find directly, by a search of the hom-set that
//! stops at the first, with the same results), and, with `V` the finite sets,
//! the size of each hom-set (`H(a, b)`) and the position of a morphism in it
//! (`ν(f)`).
//!
//! **Instances.** [`FinSets`] over itself, `H(a, b) = b^a` (the maps
//! numbered as for the exponential, the order of
//! [`FiniteHomSets::morphisms`]); [`MatrixCategory`] over itself, `H(m, n) =
//! m n` (CAP's linear homomorphism structure: a matrix as the row vector of
//! its entries, `H(alpha, beta) = alphaᵀ ⊗ beta`); [`crate::FiniteCategory`]
//! over the finite sets, by its hom-set index; and any category with
//! listed hom-sets over the finite sets through [`ByListing`] (for
//! [`crate::Copresheaves`], say).
use crate::category::{Category, FiniteHomSets, FiniteObjects};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::functor::instances::by_positions;
use crate::functor::{MorphismOf, ObjectOf};
use crate::limits::defined;
use crate::matrices::{Matrix, MatrixCategory};
use crate::structure::{CartesianClosed, HasLifts};

/// A homomorphism structure with values in `Values` (see the module
/// documentation).
pub trait HasHomomorphismStructure: Category {
    type Values: Category;
    /// `V`.
    fn hom_structure_category(&self) -> &Self::Values;
    /// The distinguished object `1` of `V` (CAP's
    /// `DistinguishedObjectOfHomomorphismStructure`).
    fn distinguished_object(&self) -> Result<ObjectOf<Self::Values>>;
    /// `H(a, b)` (CAP's `HomomorphismStructureOnObjects`).
    fn hom_structure_on_objects(
        &self,
        a: &Self::Object,
        b: &Self::Object,
    ) -> Result<ObjectOf<Self::Values>>;
    /// `H(alpha, beta): H(a, b) → H(a', b')` for `alpha: a' → a` and `beta:
    /// b → b'`, `h ↦ alpha ; h ; beta` (CAP's
    /// `HomomorphismStructureOnMorphisms`).
    fn hom_structure_on_morphisms(
        &self,
        alpha: &Self::Morphism,
        beta: &Self::Morphism,
    ) -> Result<MorphismOf<Self::Values>>;
    /// `ν(f): 1 → H(a, b)` for `f: a → b`.
    fn interpret_morphism(&self, f: &Self::Morphism) -> Result<MorphismOf<Self::Values>>;
    /// The morphism `a → b` that `x: 1 → H(a, b)` interprets
    /// ([`Error::NotADiagram`] unless `x` goes from `1` to `H(a, b)`).
    fn interpret_as_morphism(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        x: &MorphismOf<Self::Values>,
    ) -> Result<Self::Morphism>;
}

/// Constructions derived from a homomorphism structure.
pub mod derived {
    use super::*;

    /// A morphism `l: A → B` with `l ; beta = alpha`, for `alpha: A → C` and
    /// `beta: B → C`, or `None`: the lift in `V` of `ν(alpha): 1 → H(A, C)`
    /// along `H(id_A, beta): H(A, B) → H(A, C)`, interpreted. By
    /// naturality `ν(l ; beta) = ν(l) ; H(id_A, beta)`, and `ν` is a
    /// bijection, so the lifts in `C` are exactly the interpretations of the
    /// lifts in `V`. [`Error::NotWellDefined`] unless `alpha` and `beta`
    /// are well defined, [`Error::NotADiagram`] unless they share their
    /// range; then the errors of the structure.
    pub fn lift<C>(c: &C, alpha: &C::Morphism, beta: &C::Morphism) -> Result<Option<C::Morphism>>
    where
        C: HasHomomorphismStructure,
        C::Values: HasLifts,
    {
        defined(c, [alpha, beta])?;
        if c.range(alpha) != c.range(beta) {
            return Err(Error::NotADiagram);
        }
        let a = c.source(alpha);
        let along = c.hom_structure_on_morphisms(&c.identity_morphism(&a), beta)?;
        let found = c
            .hom_structure_category()
            .lift(&c.interpret_morphism(alpha)?, &along)?;
        found
            .map(|x| c.interpret_as_morphism(&a, &c.source(beta), &x))
            .transpose()
    }

    /// A morphism `l: B → C` with `beta ; l = alpha`, for `alpha: A → C` and
    /// `beta: A → B`, or `None`: the lift of `ν(alpha)` along `H(beta,
    /// id_C): H(B, C) → H(A, C)`, as `ν(beta ; l) = ν(l) ; H(beta, id_C)`.
    /// [`Error::NotWellDefined`] unless `alpha` and `beta` are well defined,
    /// [`Error::NotADiagram`] unless they share their source.
    pub fn colift<C>(c: &C, alpha: &C::Morphism, beta: &C::Morphism) -> Result<Option<C::Morphism>>
    where
        C: HasHomomorphismStructure,
        C::Values: HasLifts,
    {
        defined(c, [alpha, beta])?;
        if c.source(alpha) != c.source(beta) {
            return Err(Error::NotADiagram);
        }
        let target = c.range(alpha);
        let along = c.hom_structure_on_morphisms(beta, &c.identity_morphism(&target))?;
        let found = c
            .hom_structure_category()
            .lift(&c.interpret_morphism(alpha)?, &along)?;
        found
            .map(|x| c.interpret_as_morphism(&c.range(beta), &target, &x))
            .transpose()
    }
}

/// The checks of an interpretation `x: 1 → H(a, b)` in finite sets: `x`
/// goes from `1` to `H(a, b) = size`; its image is the number.
fn number_of(x: &FinMap, size: usize) -> Result<usize> {
    if x.source() != 1 || x.range() != size {
        return Err(Error::NotADiagram);
    }
    Ok(x.images()[0] as usize)
}

impl HasHomomorphismStructure for FinSets {
    type Values = FinSets;
    fn hom_structure_category(&self) -> &FinSets {
        &FinSets
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    /// `b^a`, the maps numbered as `a`-tuples of `b`.
    fn hom_structure_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.exponential(a, b)
    }
    /// `φ ↦ alpha ; φ ; beta`, the exponential on morphisms.
    fn hom_structure_on_morphisms(&self, alpha: &FinMap, beta: &FinMap) -> Result<FinMap> {
        self.exponential_on_morphisms(alpha, beta)
    }
    /// The number of `f`, `Σ_x f(x) · b^{a−1−x}` (its position in the
    /// listed hom-set).
    fn interpret_morphism(&self, f: &FinMap) -> Result<FinMap> {
        let size = self.exponential(&f.source(), &f.range())?;
        let b = f.range();
        let code = f
            .images()
            .iter()
            .fold(0usize, |acc, &y| acc * b + y as usize);
        Ok(FinMap::raw(1, size, vec![code as u32]))
    }
    /// The map with the digits of the number in base `b`.
    fn interpret_as_morphism(&self, &a: &usize, &b: &usize, x: &FinMap) -> Result<FinMap> {
        let mut code = number_of(x, self.exponential(&a, &b)?)?;
        let mut images = vec![0u32; a];
        for d in images.iter_mut().rev() {
            *d = (code % b) as u32;
            code /= b;
        }
        Ok(FinMap::raw(a, b, images))
    }
}

/// [`Error::OutOfRange`] for the first entry of `f` not below `p`, as
/// [`MatrixCategory::matrix`] reports it.
fn below_p(c: &MatrixCategory, f: &Matrix) -> Result<()> {
    let p = c.field().characteristic();
    match f.entries().iter().position(|&x| x >= p) {
        Some(index) => Err(Error::OutOfRange {
            what: "matrix entry (not below p)",
            index,
        }),
        None => Ok(()),
    }
}

impl HasHomomorphismStructure for MatrixCategory {
    type Values = MatrixCategory;
    fn hom_structure_category(&self) -> &MatrixCategory {
        self
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    /// `F_p^{m n}`, the matrices `m × n` as row vectors of their entries.
    fn hom_structure_on_objects(&self, &m: &usize, &n: &usize) -> Result<usize> {
        m.checked_mul(n).ok_or(Error::TooLarge)
    }
    /// `alphaᵀ ⊗ beta`: the entry of `alpha · h · beta` at `(i', j')` is
    /// `Σ_{i, j} alpha[i'][i] h[i][j] beta[j][j']`, so the row vector of `h`
    /// times the matrix with entry `alpha[i'][i] · beta[j][j']` at `(i n +
    /// j, i' n' + j')`, which is `alphaᵀ ⊗ beta`. The entries are checked
    /// against `p` first, as [`MatrixCategory::matrix`] checks them
    /// ([`Error::OutOfRange`]): the product reduces mod `p`, so a matrix
    /// over a larger field would otherwise give a wrong answer.
    fn hom_structure_on_morphisms(&self, alpha: &Matrix, beta: &Matrix) -> Result<Matrix> {
        below_p(self, alpha)?;
        below_p(self, beta)?;
        self.kronecker(&alpha.transpose(), beta)
    }
    /// The entries of `f` as a row vector ([`Error::OutOfRange`] for an
    /// entry not below `p`).
    fn interpret_morphism(&self, f: &Matrix) -> Result<Matrix> {
        self.matrix(1, f.entries().len(), f.entries().to_vec())
    }
    /// The row vector `x` as an `m × n` matrix: [`Error::TooLarge`] if `m
    /// n` overflows (as for `H(m, n)`), [`Error::NotADiagram`] unless `x`
    /// is `1 × m n`, [`Error::OutOfRange`] for an entry not below `p`.
    fn interpret_as_morphism(&self, m: &usize, n: &usize, x: &Matrix) -> Result<Matrix> {
        let size = self.hom_structure_on_objects(m, n)?;
        if x.rows() != 1 || x.cols() != size {
            return Err(Error::NotADiagram);
        }
        self.matrix(*m, *n, x.entries().to_vec())
    }
}

/// A category with listed hom-sets, with the homomorphism structure of
/// its listings in the finite sets: `H(a, b)` the number of morphisms `a →
/// b`, `ν(f)` the position of `f` in the listing, `H(alpha, beta)` the map
/// of positions `h ↦ alpha ; h ; beta`; and the lifts and colifts derived
/// from it. Hom-sets of more than `limit` morphisms are an error
/// ([`Error::LimitExceeded`]). It is the category itself otherwise (every
/// operation is delegated).
#[derive(Clone, Debug, PartialEq)]
pub struct ByListing<C> {
    category: C,
    limit: usize,
}

impl<C: FiniteHomSets> ByListing<C> {
    pub fn new(category: C, limit: usize) -> Self {
        Self { category, limit }
    }
    /// The category.
    pub fn category(&self) -> &C {
        &self.category
    }
    pub fn limit(&self) -> usize {
        self.limit
    }
}

impl<C: Category> Category for ByListing<C> {
    type Object = C::Object;
    type Morphism = C::Morphism;
    fn source(&self, f: &C::Morphism) -> C::Object {
        self.category.source(f)
    }
    fn range(&self, f: &C::Morphism) -> C::Object {
        self.category.range(f)
    }
    fn identity_morphism(&self, a: &C::Object) -> C::Morphism {
        self.category.identity_morphism(a)
    }
    fn pre_compose(&self, f: &C::Morphism, g: &C::Morphism) -> Result<C::Morphism> {
        self.category.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &C::Morphism, g: &C::Morphism) -> bool {
        self.category.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &C::Object) -> bool {
        self.category.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &C::Morphism) -> bool {
        self.category.is_well_defined_morphism(f)
    }
}

impl<C: FiniteHomSets> FiniteHomSets for ByListing<C> {
    fn morphisms(&self, a: &C::Object, b: &C::Object, limit: usize) -> Result<Vec<C::Morphism>> {
        self.category.morphisms(a, b, limit)
    }
}

impl<C: FiniteObjects> FiniteObjects for ByListing<C> {
    fn objects(&self) -> Vec<C::Object> {
        self.category.objects()
    }
}

impl<C: FiniteHomSets> HasHomomorphismStructure for ByListing<C> {
    type Values = FinSets;
    fn hom_structure_category(&self) -> &FinSets {
        &FinSets
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn hom_structure_on_objects(&self, a: &C::Object, b: &C::Object) -> Result<usize> {
        Ok(self.category.morphisms(a, b, self.limit)?.len())
    }
    /// The positions of `h ↦ alpha ; h ; beta` from the listing of `Hom(a,
    /// b)` into that of `Hom(a', b')` (one listing when they are the same
    /// hom-set, as the order is fixed). [`Error::NotWellDefined`] unless
    /// `alpha` and `beta` are well defined.
    fn hom_structure_on_morphisms(
        &self,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<FinMap> {
        defined(self, [alpha, beta])?;
        let c = &self.category;
        let (a, b) = (c.range(alpha), c.source(beta));
        let (a2, b2) = (c.source(alpha), c.range(beta));
        let from = c.morphisms(&a, &b, self.limit)?;
        let listed;
        let to = if a == a2 && b == b2 {
            &from
        } else {
            listed = c.morphisms(&a2, &b2, self.limit)?;
            &listed
        };
        by_positions(c, &from, to, |h| {
            c.pre_compose(&c.pre_compose(alpha, h)?, beta)
        })
    }
    /// The position of `f` in its listed hom-set
    /// ([`Error::NotWellDefined`] unless `f` is well defined and listed).
    fn interpret_morphism(&self, f: &C::Morphism) -> Result<FinMap> {
        defined(self, [f])?;
        let c = &self.category;
        let listed = c.morphisms(&c.source(f), &c.range(f), self.limit)?;
        let position = position_in(c, &listed, f)?;
        Ok(FinMap::raw(1, listed.len(), vec![position as u32]))
    }
    fn interpret_as_morphism(
        &self,
        a: &C::Object,
        b: &C::Object,
        x: &FinMap,
    ) -> Result<C::Morphism> {
        let mut listed = self.category.morphisms(a, b, self.limit)?;
        let position = number_of(x, listed.len())?;
        Ok(listed.swap_remove(position))
    }
}

/// The position of `f` in `listed` ([`Error::NotWellDefined`] if it is
/// missing).
fn position_in<C: Category>(c: &C, listed: &[C::Morphism], f: &C::Morphism) -> Result<usize> {
    listed
        .iter()
        .position(|g| c.is_equal_for_morphisms(f, g))
        .ok_or(Error::NotWellDefined(
            "hom-set listing (a morphism is missing)",
        ))
}

impl<C: FiniteHomSets> HasLifts for ByListing<C> {
    /// The first `l` in the listing of `Hom(A, B)` with `l ; beta =
    /// alpha`, which is what [`derived::lift`] finds, without the map of
    /// positions. There, the lift in the finite sets of `ν(alpha)` along
    /// `H(id_A, beta)` takes the least position `l` with `H(id_A,
    /// beta)(l) = ν(alpha)` (the least preimage, see [`FinSets`]), and the
    /// position of `id_A ; l ; beta` is that of `alpha` iff the two are
    /// equal, since a listing names each morphism once. So the first `l`
    /// with `l ; beta = alpha` is the answer, and the search stops there;
    /// `Hom(A, C)` is still listed and `alpha` found in it, so that the
    /// errors are the same ([`Error::LimitExceeded`] for a hom-set of more
    /// than `limit` morphisms, [`Error::NotWellDefined`] for an `alpha`
    /// missing from it). Errors: [`Error::NotWellDefined`] unless `alpha`
    /// and `beta` are well defined, [`Error::NotADiagram`] unless they
    /// share their range.
    fn lift(&self, alpha: &C::Morphism, beta: &C::Morphism) -> Result<Option<C::Morphism>> {
        defined(self, [alpha, beta])?;
        let c = &self.category;
        let target = c.range(alpha);
        if target != c.range(beta) {
            return Err(Error::NotADiagram);
        }
        let a = c.source(alpha);
        let candidates = c.morphisms(&a, &c.source(beta), self.limit)?;
        position_in(c, &c.morphisms(&a, &target, self.limit)?, alpha)?;
        for l in candidates {
            if c.is_equal_for_morphisms(&c.pre_compose(&l, beta)?, alpha) {
                return Ok(Some(l));
            }
        }
        Ok(None)
    }
    /// The first `l` in the listing of `Hom(B, C)` with `beta ; l =
    /// alpha`, which is what [`derived::colift`] finds (as for
    /// [`HasLifts::lift`]), with the same errors ([`Error::NotADiagram`]
    /// unless `alpha` and `beta` share their source).
    fn colift(&self, alpha: &C::Morphism, beta: &C::Morphism) -> Result<Option<C::Morphism>> {
        defined(self, [alpha, beta])?;
        let c = &self.category;
        let a = c.source(alpha);
        if a != c.source(beta) {
            return Err(Error::NotADiagram);
        }
        let target = c.range(alpha);
        let candidates = c.morphisms(&c.range(beta), &target, self.limit)?;
        position_in(c, &c.morphisms(&a, &target, self.limit)?, alpha)?;
        for l in candidates {
            if c.is_equal_for_morphisms(&c.pre_compose(beta, &l)?, alpha) {
                return Ok(Some(l));
            }
        }
        Ok(None)
    }
}
