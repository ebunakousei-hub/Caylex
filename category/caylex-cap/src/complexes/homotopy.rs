//! Chain homotopies.
//!
//! **Definition.** A chain homotopy `h` between chain maps `f, g: X → Y` is
//! a family `h_k: X_k → Y_{k+1}` with `f_k − g_k = h_k ; d^Y_{k+1} + d^X_k ;
//! h_{k−1}` (diagrammatic order) in every degree. In a window, `h_k` for the
//! highest degree maps into `Y_{top+1} = 0` and is omitted, and `h_{k−1}` for
//! the lowest degree starts at `X_{lowest−1} = 0`: so `h` has one component
//! per differential, `components[k]: X_k → Y_{k+1}` at window positions `k =
//! 0, …, length − 2`. For any such family, `d h + h d` is a chain map (it
//! commutes with `d`: both `d (d h + h d)` and `(d h + h d) d` are `d h d`),
//! the *null-homotopic* map of `h` ([`ChainComplexes::homotopic_map`]).
//!
//! **Finding a homotopy.** For a category with a homomorphism structure in
//! the matrices over `F_p` ([`HasHomomorphismStructure`], `Values =
//! MatrixCategory`), the equation is linear in `h`: with `ν` the bijection
//! `Hom(a, b) → Hom(1, H(a, b))`, `ν(h_k ; d) = ν(h_k) H(id, d)` and `ν(d ;
//! h_{k−1}) = ν(h_{k−1}) H(d, id)` (naturality of `ν`). The structure must
//! be linear (`ν` additive, as CAP's linear homomorphism structures are:
//! the matrices over themselves, and [`crate::representations`]); then `f ≃ g`
//! if and only if the row vector `(ν(f_k − g_k))_k` is `x M` for the block
//! matrix `M` with the blocks `H(id_{X_k}, d^Y_{k+1})` (from the unknowns of
//! `h_k` to the equation of degree `k`) and `H(d^X_{k+1}, id_{Y_{k+1}})` (from
//! `h_k` to the equation of degree `k + 1`); [`ChainComplexes::homotopy_between`]
//! solves it by a lift in [`MatrixCategory`] and checks the result.
//!
//! **Uses.** `X` is contractible if `id_X ≃ 0`; `f` is a homotopy
//! equivalence if and only if its mapping cone is contractible (a standard
//! lemma for complexes over an additive category; the Stacks Project, from
//! my knowledge of it), which [`ChainComplexes::is_homotopy_equivalence`]
//! tests in the widened window of the cone.
use super::{ChainComplex, ChainComplexes, ChainMap};
use crate::additive::{HasDirectSums, HasZeroObject, PreAdditive};
use crate::category::Category;
use crate::error::{Error, Result};
use crate::hom_structure::HasHomomorphismStructure;
use crate::matrices::{Matrix, MatrixCategory};
use crate::structure::HasLifts;
use std::fmt;

/// A family `components[k]: X_k → Y_{k+1}` (window positions `0 ..
/// length − 1`) between two complexes of one window (see the module
/// documentation).
#[derive(Clone)]
pub struct ChainHomotopy<C: Category> {
    source: ChainComplex<C>,
    range: ChainComplex<C>,
    components: Vec<C::Morphism>,
}

impl<C: Category> ChainHomotopy<C> {
    pub fn source(&self) -> &ChainComplex<C> {
        &self.source
    }
    pub fn range(&self) -> &ChainComplex<C> {
        &self.range
    }
    /// `components[k]: X_k → Y_{k+1}`, one per differential.
    pub fn components(&self) -> &[C::Morphism] {
        &self.components
    }
}

impl<C: Category> fmt::Debug for ChainHomotopy<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChainHomotopy")
            .field("source", &self.source)
            .field("range", &self.range)
            .field("components", &self.components)
            .finish()
    }
}

impl<C: PreAdditive + Clone + PartialEq> ChainComplexes<C> {
    /// The family with these components between two complexes of the
    /// window: [`Error::CategoryMismatch`] for a complex of another window
    /// or category, [`Error::WrongLength`] unless there is one component per
    /// differential, [`Error::NotWellDefined`] or [`Error::NotADiagram`] for
    /// a component that is not well defined or has the wrong ends.
    pub fn chain_homotopy(
        &self,
        source: &ChainComplex<C>,
        range: &ChainComplex<C>,
        components: Vec<C::Morphism>,
    ) -> Result<ChainHomotopy<C>> {
        self.admit(source)?;
        self.admit(range)?;
        let c = &*self.category;
        if components.len() != self.length - 1 {
            return Err(Error::WrongLength {
                what: "components of a chain homotopy (one per differential)",
                expected: self.length - 1,
                actual: components.len(),
            });
        }
        for (k, h) in components.iter().enumerate() {
            if !c.is_well_defined_morphism(h) {
                return Err(Error::NotWellDefined("component of a chain homotopy"));
            }
            if c.source(h) != source.objects[k] || c.range(h) != range.objects[k + 1] {
                return Err(Error::NotADiagram);
            }
        }
        Ok(ChainHomotopy {
            source: source.clone(),
            range: range.clone(),
            components,
        })
    }
    /// The null-homotopic chain map `d h + h d` of `h`: at position `k`,
    /// `h_k ; d^Y_{k+1} + d^X_k ; h_{k−1}` (the terms past the window zero).
    pub fn homotopic_map(&self, h: &ChainHomotopy<C>) -> Result<ChainMap<C>> {
        self.admit(&h.source)?;
        self.admit(&h.range)?;
        let c = &*self.category;
        let (x, y) = (&h.source, &h.range);
        let components = (0..self.length)
            .map(|k| {
                let mut sum = c.zero_morphism(&x.objects[k], &y.objects[k])?;
                if k + 1 < self.length {
                    let up = c.pre_compose(&h.components[k], &y.differentials[k])?;
                    sum = c.addition_for_morphisms(&sum, &up)?;
                }
                if k > 0 {
                    let down = c.pre_compose(&x.differentials[k - 1], &h.components[k - 1])?;
                    sum = c.addition_for_morphisms(&sum, &down)?;
                }
                Ok(sum)
            })
            .collect::<Result<Vec<_>>>()?;
        // A chain map (module documentation).
        self.proven_map(x.clone(), y.clone(), components)
    }
    /// Whether `h` is a homotopy between `f` and `g`: `f − g = d h + h d`
    /// ([`Error::NotParallel`] unless `f`, `g` and `h` share their source
    /// and range).
    pub fn is_homotopy_between(
        &self,
        h: &ChainHomotopy<C>,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
    ) -> Result<bool> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        if f.source != g.source || f.range != g.range || h.source != f.source || h.range != f.range
        {
            return Err(Error::NotParallel);
        }
        let difference = self.subtraction_for_morphisms(f, g)?;
        let dh = self.homotopic_map(h)?;
        Ok(self.is_equal_for_morphisms(&difference, &dh))
    }
}

impl<C> ChainComplexes<C>
where
    C: HasHomomorphismStructure<Values = MatrixCategory> + PreAdditive + Clone + PartialEq,
{
    /// A homotopy between `f` and `g`, or `None` if they are not homotopic
    /// (see the module documentation; [`Error::NotParallel`] unless they
    /// share their source and range). The homotopy found is checked.
    pub fn homotopy_between(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
    ) -> Result<Option<ChainHomotopy<C>>> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        if f.source != g.source || f.range != g.range {
            return Err(Error::NotParallel);
        }
        let c = &*self.category;
        let v = c.hom_structure_category();
        let (x, y) = (&f.source, &f.range);
        let difference = self.subtraction_for_morphisms(f, g)?;
        // The unknowns: `ν(h_k)`, `h_k: X_k → Y_{k+1}`; the equations: one
        // block per degree, `ν(f_k − g_k)`.
        let unknowns: Vec<usize> = (0..self.length - 1)
            .map(|k| c.hom_structure_on_objects(&x.objects[k], &y.objects[k + 1]))
            .collect::<Result<_>>()?;
        let equations: Vec<usize> = (0..self.length)
            .map(|k| c.hom_structure_on_objects(&x.objects[k], &y.objects[k]))
            .collect::<Result<_>>()?;
        let starts = |sizes: &[usize]| -> Vec<usize> {
            sizes
                .iter()
                .scan(0, |at, &n| {
                    let here = *at;
                    *at += n;
                    Some(here)
                })
                .collect()
        };
        let (row_at, col_at) = (starts(&unknowns), starts(&equations));
        let (rows, cols) = (
            unknowns.iter().sum::<usize>(),
            equations.iter().sum::<usize>(),
        );
        let mut entries = vec![0u32; rows.checked_mul(cols).ok_or(Error::TooLarge)?];
        let mut place = |block: &Matrix, row: usize, col: usize| {
            for i in 0..block.rows() {
                for j in 0..block.cols() {
                    entries[(row + i) * cols + col + j] = block.entry(i, j);
                }
            }
        };
        for k in 0..self.length - 1 {
            // `h_k ; d^Y_{k+1}` in the equation of degree `k`.
            let same = c.hom_structure_on_morphisms(
                &c.identity_morphism(&x.objects[k]),
                &y.differentials[k],
            )?;
            place(&same, row_at[k], col_at[k]);
            // `d^X_{k+1} ; h_k` in the equation of degree `k + 1`.
            let next = c.hom_structure_on_morphisms(
                &x.differentials[k],
                &c.identity_morphism(&y.objects[k + 1]),
            )?;
            place(&next, row_at[k], col_at[k + 1]);
        }
        let system = v.matrix(rows, cols, entries)?;
        let mut target = Vec::with_capacity(cols);
        for component in &difference.components {
            target.extend_from_slice(c.interpret_morphism(component)?.entries());
        }
        let target = v.matrix(1, cols, target)?;
        let Some(solution) = v.lift(&target, &system)? else {
            return Ok(None);
        };
        let components = (0..self.length - 1)
            .map(|k| {
                let part = solution.entries()[row_at[k]..row_at[k] + unknowns[k]].to_vec();
                let part = v.matrix(1, unknowns[k], part)?;
                c.interpret_as_morphism(&x.objects[k], &y.objects[k + 1], &part)
            })
            .collect::<Result<Vec<_>>>()?;
        let h = self.chain_homotopy(x, y, components)?;
        if !self.is_homotopy_between(&h, f, g)? {
            return Err(Error::UniversalPropertyFails(
                "the solved homotopy does not satisfy f − g = d h + h d",
            ));
        }
        Ok(Some(h))
    }
    /// Whether `f ≃ g`.
    pub fn are_homotopic(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<bool> {
        Ok(self.homotopy_between(f, g)?.is_some())
    }
    /// Whether `x` is contractible (`id_x ≃ 0`).
    pub fn is_contractible(&self, x: &ChainComplex<C>) -> Result<bool> {
        self.admit(x)?;
        let id = self.identity_morphism(x);
        let zero = self.zero_morphism(x, x)?;
        self.are_homotopic(&id, &zero)
    }
}

impl<C> ChainComplexes<C>
where
    C: HasHomomorphismStructure<Values = MatrixCategory>
        + HasDirectSums
        + HasZeroObject
        + Clone
        + PartialEq,
{
    /// Whether `f` is a homotopy equivalence: whether its mapping cone is
    /// contractible (see the module documentation).
    pub fn is_homotopy_equivalence(&self, f: &ChainMap<C>) -> Result<bool> {
        let cone = self.mapping_cone(f)?;
        cone.complexes.is_contractible(&cone.cone)
    }
}
