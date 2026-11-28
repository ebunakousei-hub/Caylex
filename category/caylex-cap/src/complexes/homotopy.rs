//! Chain homotopies.
//!
//! **Definition.** A chain homotopy `h` between chain maps `f, g: X → Y` is
//! a family `h_k: X_k → Y_{k+1}` with `f_k − g_k = h_k ; d^Y_{k+1} + d^X_k ;
//! h_{k−1}` (diagrammatic order) in every degree. In a window, `h_k` for the
//! highest degree maps into `Y_{top+1} = 0` and is omitted, and `h_{k−1}` for
//! the lowest degree starts at `X_{lowest−1} = 0`: so `h` has one component
//! per differential, `components[k]: X_k → Y_{k+1}` at window positions `k =
//! 0, …, length − 2`. (As complexes over all of `Z`, zero outside the
//! window, the omitted components are maps into or out of zero objects, so
//! they are zero: a homotopy of the window is one over `Z`, and two maps are
//! homotopic in the window if and only if they are in any wider one.) For
//! any such family, `d h + h d` is a chain map (it commutes with `d`: both
//! `d (d h + h d)` and `(d h + h d) d` are `d h d`), the *null-homotopic* map
//! of `h` ([`ChainComplexes::homotopic_map`]). Homotopy is compatible with
//! composition: if `a − b = d h + h d`, then `c ; a ; e − c ; b ; e = d (c ;
//! h ; e) + (c ; h ; e) d` for chain maps `c`, `e`.
//!
//! **Finding a homotopy.** For a category with a homomorphism structure in
//! the matrices over `F_p` ([`HasHomomorphismStructure`], `Values =
//! MatrixCategory`), the equation is linear in `h`: with `ν` the bijection
//! `Hom(a, b) → Hom(1, H(a, b))`, `ν(h_k ; d) = ν(h_k) H(id, d)` and `ν(d ;
//! h_{k−1}) = ν(h_{k−1}) H(d, id)` (naturality of `ν`). The structure must
//! be linear, `ν` additive on each hom-set (as CAP's linear homomorphism
//! structures are: the matrices over themselves, and
//! [`crate::representations`]): that is what turns the sum `h_k ; d + d ;
//! h_{k−1}` into a sum of row vectors, and it is not checked (with a `ν`
//! that is not additive, a homotopy may be missed; one that is found is
//! still checked). Then `f ≃ g` if and only if the row vector `(ν(f_k −
//! g_k))_k` is `x M` for the block matrix `M` with the blocks `H(id_{X_k},
//! d^Y_{k+1})` (from the unknowns of `h_k` to the equation of degree `k`)
//! and `H(d^X_{k+1}, id_{Y_{k+1}})` (from `h_k` to the equation of the next
//! degree), zero elsewhere: `x` gives `h_k = ν^{-1}(x_k)`, and `ν` is a
//! bijection. [`ChainComplexes::homotopy_between`] solves it by a lift in
//! [`MatrixCategory`] (whose solution is canonical: the free variables
//! `0`) and checks the result. The sizes of the blocks are read off the
//! blocks themselves (`H(X_k, Y_{k+1})` rows, `H(X_k, Y_k)` columns) and
//! the row vectors `ν(f_k − g_k)`, and a block of the wrong size is an
//! error ([`Error::UniversalPropertyFails`]).
//!
//! **Uses.** `X` is contractible if `id_X ≃ 0`. `f: X → Y` is a homotopy
//! equivalence if some `g: Y → X` has `f ; g ≃ id_X` and `g ; f ≃ id_Y`.
//!
//! *Two one-sided inverses (proof).* `f` is a homotopy equivalence if and
//! only if some chain map `g` has `g ; f ≃ id_Y` and some chain map `g'`
//! has `f ; g' ≃ id_X`: then `g = g ; id_X ≃ g ; f ; g' ≃ id_Y ; g' = g'`, so
//! `f ; g ≃ f ; g' ≃ id_X`. Each condition is linear in the unknowns, as for
//! a homotopy: for `g ; f ≃ id_Y`, the components `g_k: Y_k → X_k` and
//! `κ_k: Y_k → Y_{k+1}` with `d^Y_k ; g_{k−1} − g_k ; d^X_k = 0` (`g` a chain
//! map) and `g_k ; f_k + κ_k ; d^Y_{k+1} + d^Y_k ; κ_{k−1} = id_{Y_k}`, with
//! the blocks `H(d^Y_k, id)`, `−H(id, d^X_k)`, `H(id, f_k)`, `H(id,
//! d^Y_{k+1})` and `H(d^Y_k, id)`; for `f ; g' ≃ id_X`, the same with `f_k ;
//! g'_k + η_k ; d^X_{k+1} + d^X_k ; η_{k−1} = id_{X_k}` (the block `H(f_k,
//! id)`). [`ChainComplexes::is_homotopy_equivalence`] solves the two
//! systems and checks the solutions it finds. It needs no wider window, so
//! it answers at the edges of `i64` too.
//!
//! *The cone (proof).* Equivalently, `f` is a homotopy equivalence if and
//! only if its mapping cone ([`ChainComplexes::mapping_cone`]: `Cone_n =
//! X_{n−1} ⊕ Y_n`, `D(x, y) = (−d x, f x + d y)`) is contractible. In this
//! proof only, maps are written applicatively (`f x`, and `f g` for "first
//! `g`, then `f`"); every step is an equation between morphisms of direct
//! sums, so it holds in any additive category. A map `s: Cone_n →
//! Cone_{n+1}` is a matrix `s(x, y) = (α x + β y, γ x + ε y)` with `α:
//! X_{n−1} → X_n`, `β: Y_n → X_n`, `γ: X_{n−1} → Y_{n+1}`, `ε: Y_n →
//! Y_{n+1}`, and `D s + s D = id` reads, coefficient by coefficient,
//!
//! 1. `−d α − α d + β f = id_X`,
//! 2. `−d β + β d = 0`,
//! 3. `f β + d ε + ε d = id_Y`,
//! 4. `f α + d γ − γ d + ε f = 0`.
//!
//! If the cone is contractible, (2) says `β` is a chain map `Y → X`, (3) that
//! `f β ≃ id_Y` (by `ε`) and (1) that `β f ≃ id_X` (by `−α`). Conversely, let
//! `g` be a homotopy inverse, with `id_X − g f = d h + h d` and `id_Y − f g
//! = d m + m d`. Then `φ = f h − m f` (`X_{n−1} → Y_n`) has `d φ + φ d = f
//! (d h + h d) − (d m + m d) f`, that is `f − f g f − f + f g f = 0`. Put
//! `m' = m + φ g`: as `d (φ g) + (φ g) d = (d φ + φ d) g = 0`, it is a
//! homotopy `id_Y − f g = d m' + m' d` too, and `f h − m' f = φ − φ g f`,
//! that is `φ (d h + h d)`. Take `α = −h`, `β = g`, `ε = m'` and `γ = −φ h`:
//! (1)–(3) hold as above, and (4) asks `d γ − γ d = f h − m' f`, where `d γ
//! − γ d = −d φ h + φ h d`, that is `φ d h + φ h d` (as `d φ = −φ d`). So
//! the cone is contractible. The tests check the two characterizations
//! against each other, and against a search by brute force over the modules
//! of `F_2[Z/2]`, where quasi-isomorphisms need not be homotopy
//! equivalences.
use super::{ChainComplex, ChainComplexes, ChainMap};
use crate::additive::PreAdditive;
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

/// A linear system `x · M = y` over the matrices, in blocks: `x` is cut into
/// blocks of unknowns, `y` into blocks of equations, and `M` is zero but for
/// the placed blocks (at most one per pair of an unknown and an equation
/// block). The size of a block of unknowns (equations) is set by the first
/// matrix placed in its rows (columns) or the first target, and every later
/// one must agree.
struct BlockSystem {
    unknowns: Vec<Option<usize>>,
    equations: Vec<Option<usize>>,
    /// `(unknown block, equation block, matrix)`.
    blocks: Vec<(usize, usize, Matrix)>,
    /// `1 × size` row vectors; zero where `None`.
    targets: Vec<Option<Matrix>>,
}

/// The error of a block of the wrong size: the homomorphism structure is
/// not one (its matrices do not have the sizes `H(a, b)`).
const WRONG_SIZE: Error =
    Error::UniversalPropertyFails("a matrix of the homomorphism structure has the wrong size");

/// `slot` set to `size`, or [`WRONG_SIZE`] if it holds another.
fn agree(slot: &mut Option<usize>, size: usize) -> Result<()> {
    match *slot {
        Some(s) if s != size => Err(WRONG_SIZE),
        _ => {
            *slot = Some(size);
            Ok(())
        }
    }
}

impl BlockSystem {
    fn new(unknowns: usize, equations: usize) -> Self {
        Self {
            unknowns: vec![None; unknowns],
            equations: vec![None; equations],
            blocks: Vec::new(),
            targets: vec![None; equations],
        }
    }
    /// `block` from the unknowns `u` to the equations `e` (placed once).
    fn place(&mut self, u: usize, e: usize, block: Matrix) -> Result<()> {
        debug_assert!(self.blocks.iter().all(|&(a, b, _)| (a, b) != (u, e)));
        agree(&mut self.unknowns[u], block.rows())?;
        agree(&mut self.equations[e], block.cols())?;
        self.blocks.push((u, e, block));
        Ok(())
    }
    /// The right-hand side of the equations `e`, a row vector.
    fn target(&mut self, e: usize, y: Matrix) -> Result<()> {
        if y.rows() != 1 {
            return Err(WRONG_SIZE);
        }
        agree(&mut self.equations[e], y.cols())?;
        self.targets[e] = Some(y);
        Ok(())
    }
    /// The canonical solution of `x · M = y` (the lift in [`MatrixCategory`]:
    /// the free variables `0`), cut into its blocks of unknowns, or `None`
    /// if there is none. [`Error::TooLarge`] if `M` would have more than
    /// `usize::MAX` entries; [`WRONG_SIZE`] for a block whose size no matrix
    /// set.
    fn solve(&self, v: &MatrixCategory) -> Result<Option<Vec<Matrix>>> {
        let sizes = |s: &[Option<usize>]| -> Result<Vec<usize>> {
            s.iter().map(|n| n.ok_or(WRONG_SIZE)).collect()
        };
        let (unknowns, equations) = (sizes(&self.unknowns)?, sizes(&self.equations)?);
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
        for (u, e, block) in &self.blocks {
            let (row, col) = (row_at[*u], col_at[*e]);
            for i in 0..block.rows() {
                entries[(row + i) * cols + col..][..block.cols()].copy_from_slice(block.row(i));
            }
        }
        let system = v.matrix(rows, cols, entries)?;
        let mut target = Vec::with_capacity(cols);
        for (y, &n) in self.targets.iter().zip(&equations) {
            match y {
                Some(y) => target.extend_from_slice(y.entries()),
                None => target.extend(std::iter::repeat_n(0, n)),
            }
        }
        let target = v.matrix(1, cols, target)?;
        let Some(solution) = v.lift(&target, &system)? else {
            return Ok(None);
        };
        let parts = row_at
            .iter()
            .zip(&unknowns)
            .map(|(&at, &n)| v.matrix(1, n, solution.entries()[at..at + n].to_vec()))
            .collect::<Result<Vec<_>>>()?;
        Ok(Some(parts))
    }
}

impl<C> ChainComplexes<C>
where
    C: HasHomomorphismStructure<Values = MatrixCategory> + PreAdditive + Clone + PartialEq,
{
    /// A homotopy between `f` and `g`, or `None` if they are not homotopic
    /// (see the module documentation; [`Error::NotParallel`] unless they
    /// share their source and range, [`Error::UniversalPropertyFails`] for a
    /// homomorphism structure whose matrices have the wrong sizes, or a
    /// solution that is not a homotopy). The homotopy found is checked.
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
        let (x, y) = (&f.source, &f.range);
        let difference = self.subtraction_for_morphisms(f, g)?;
        // The unknowns: `ν(h_k)`, `h_k: X_k → Y_{k+1}`; the equations: one
        // block per degree, `ν(f_k − g_k)`.
        let mut system = BlockSystem::new(self.length - 1, self.length);
        for k in 0..self.length - 1 {
            // `h_k ; d^Y_{k+1}` in the equation of degree `k`.
            let same = c.hom_structure_on_morphisms(
                &c.identity_morphism(&x.objects[k]),
                &y.differentials[k],
            )?;
            system.place(k, k, same)?;
            // `d^X_{k+1} ; h_k` in the equation of degree `k + 1`.
            let next = c.hom_structure_on_morphisms(
                &x.differentials[k],
                &c.identity_morphism(&y.objects[k + 1]),
            )?;
            system.place(k, k + 1, next)?;
        }
        for (k, component) in difference.components.iter().enumerate() {
            system.target(k, c.interpret_morphism(component)?)?;
        }
        let Some(solution) = system.solve(c.hom_structure_category())? else {
            return Ok(None);
        };
        let components = solution
            .iter()
            .enumerate()
            .map(|(k, part)| c.interpret_as_morphism(&x.objects[k], &y.objects[k + 1], part))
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
    /// Whether `f` is a homotopy equivalence: whether it has a homotopy
    /// inverse on each side, by the two linear systems of the module
    /// documentation, whose solutions are checked (the errors of
    /// [`Self::homotopy_between`]). It is so if and only if the mapping
    /// cone of `f` is contractible (module documentation), but the cone is
    /// not formed: the two systems are each about half the size of the
    /// cone's, and need no wider window.
    pub fn is_homotopy_equivalence(&self, f: &ChainMap<C>) -> Result<bool> {
        self.admit_map(f)?;
        Ok(self.one_sided_inverse(f, true)? && self.one_sided_inverse(f, false)?)
    }
    /// Whether some chain map `g: Y → X` has `g ; f ≃ id_Y` (with `right`:
    /// first `g`, then `f`) or `f ; g ≃ id_X` (without), for `f: X → Y`
    /// (module documentation). The unknowns at degree `k` are `ν(g_k)` and `ν(κ_k)`,
    /// `κ_k: Z_k → Z_{k+1}` the homotopy on `Z = Y` (`right`) or `Z = X`;
    /// the equations at degree `k` are those of `g` being a chain map
    /// (`Y_k → X_{k−1}`, for `k ≥ 1`) and of the homotopy (`Z_k → Z_k`).
    fn one_sided_inverse(&self, f: &ChainMap<C>, right: bool) -> Result<bool> {
        let c = &*self.category;
        let v = c.hom_structure_category();
        let (x, y) = (&f.source, &f.range);
        let z = if right { y } else { x };
        let n = self.length;
        // Blocks of unknowns: `g_k` at `2k`, `κ_k` at `2k + 1` (`k < n −
        // 1`); of equations: the chain-map condition at `2k − 1` (`k ≥ 1`),
        // the homotopy at `2k`.
        let mut system = BlockSystem::new(2 * n - 1, 2 * n - 1);
        for k in 0..n {
            let (g, kappa, chain, homotopy) = (2 * k, 2 * k + 1, 2 * k + 1, 2 * k);
            // `g` a chain map: `d^Y_k ; g_{k−1} − g_k ; d^X_k = 0`.
            if k >= 1 {
                let minus = v.additive_inverse_for_morphisms(&c.hom_structure_on_morphisms(
                    &c.identity_morphism(&y.objects[k]),
                    &x.differentials[k - 1],
                )?)?;
                system.place(g, chain - 2, minus)?;
            }
            if k + 1 < n {
                let up = c.hom_structure_on_morphisms(
                    &y.differentials[k],
                    &c.identity_morphism(&x.objects[k]),
                )?;
                system.place(g, chain, up)?;
            }
            // `g_k ; f_k` (`right`) or `f_k ; g_k`, then `κ_k ; d_{k+1} + d_k ;
            // κ_{k−1}`, equal to `id_{Z_k}`.
            let through = if right {
                c.hom_structure_on_morphisms(&c.identity_morphism(&y.objects[k]), &f.components[k])?
            } else {
                c.hom_structure_on_morphisms(&f.components[k], &c.identity_morphism(&x.objects[k]))?
            };
            system.place(g, homotopy, through)?;
            if k + 1 < n {
                let same = c.hom_structure_on_morphisms(
                    &c.identity_morphism(&z.objects[k]),
                    &z.differentials[k],
                )?;
                system.place(kappa, homotopy, same)?;
                let next = c.hom_structure_on_morphisms(
                    &z.differentials[k],
                    &c.identity_morphism(&z.objects[k + 1]),
                )?;
                system.place(kappa, homotopy + 2, next)?;
            }
            system.target(
                homotopy,
                c.interpret_morphism(&c.identity_morphism(&z.objects[k]))?,
            )?;
        }
        let Some(solution) = system.solve(v)? else {
            return Ok(false);
        };
        // Check the solution: `g` a chain map, `κ` a homotopy `id_Z ≃ g ; f`
        // (or `f ; g`).
        let gs = (0..n)
            .map(|k| c.interpret_as_morphism(&y.objects[k], &x.objects[k], &solution[2 * k]))
            .collect::<Result<Vec<_>>>()?;
        let kappas = (0..n - 1)
            .map(|k| {
                c.interpret_as_morphism(&z.objects[k], &z.objects[k + 1], &solution[2 * k + 1])
            })
            .collect::<Result<Vec<_>>>()?;
        let failed = Error::UniversalPropertyFails(
            "the solved homotopy inverse is not a chain map or not a homotopy inverse",
        );
        let g = self.chain_map(y, x, gs).map_err(|_| failed.clone())?;
        let kappa = self.chain_homotopy(z, z, kappas)?;
        let composite = if right {
            self.pre_compose(&g, f)?
        } else {
            self.pre_compose(f, &g)?
        };
        if !self.is_homotopy_between(&kappa, &self.identity_morphism(z), &composite)? {
            return Err(failed);
        }
        Ok(true)
    }
}
