//! Representations of a finite category over a prime field: the functors
//! `C → Vect_{F_p}` into finite-dimensional vector spaces (for `C = BG`, the
//! modules over the group algebra `F_p[G]`), an abelian category with
//! enough projectives and injectives, a linear homomorphism structure, and
//! the limit and colimit functors (for `BG`, invariants and coinvariants).
//! With [`crate::resolutions`] it gives derived functors, `Ext`, and group
//! cohomology.
//!
//! **Conventions.** Vectors are rows and composition is diagrammatic, as in
//! [`MatrixCategory`]: a representation `M` has a dimension `dim M(c)` per
//! object and a matrix `M(f)` (`dim M(c) × dim M(d)`) per morphism `f: c →
//! d` of `C`, with `M(id) = 1` and `M(f ; g) = M(f) · M(g)`; a morphism `φ:
//! M → N` has a matrix `φ_c` per object, with `M(f) · φ_d = φ_c · N(f)`.
//! For a group, `f ; g` is "first `f`, then `g`", so vectors are acted on
//! from the right, as GAP's permutations act on points.
//!
//! **Values and their category.** A representation remembers the category
//! and the field it was built for, and every operation refuses a
//! representation or a morphism of another category or field with
//! [`Error::CategoryMismatch`] (two categories are the same when they are
//! equal, compared first by pointer, as for [`Representations`] itself).
//! Read with the morphisms of another category, the matrices need not form
//! a functor, nor have the number and shapes that the operations index by.
//!
//! **Checks.** [`Representations::representation`] checks `M(id) = 1` and
//! `M(f ; s) = M(f) · M(s)` for every morphism `f` and every generator `s`
//! of `C` composable with it. That is functoriality: every morphism `g` is
//! an identity or a composite `s_1 ; … ; s_n` of generators, and by
//! induction on `n`, `M(f ; g) = M(f) M(s_1) ⋯ M(s_n)`, which for `f = id`
//! is `M(g)`. [`Representations::from_generators`] builds the matrices of
//! all morphisms from those of the generators (the products along words,
//! from the identities) and checks the same equations, so it refuses
//! matrices that violate a relation of `C`; the generator matrices are
//! checked for their shapes and entries before any product. Naturality of
//! a morphism is checked at the generators (it then holds at composites).
//!
//! **Abelian structure, objectwise.** Zero, sums, direct sums (block
//! diagonal), kernels and cokernels are computed at each object, with the
//! maps induced on kernels (the kernel lift of `ι_c · M(f)`, killed by
//! `φ_d` by naturality) and on cokernels (the cokernel colift of `N(f) ·
//! q_d`). These are the limits and colimits of the functor category,
//! computed pointwise; a morphism is monic, epic or invertible if and only
//! if it is at every object. The kernel lift of `τ` through a cone `(K,
//! ι)` is read off objectwise and is natural when `ι` is monic (followed by
//! `ι`, both sides of a square are those of `τ`); the cone is the caller's,
//! who may pass one whose leg is not monic, so the lift is checked in every
//! build ([`Error::NotWellDefined`] if it is not natural), and dually the
//! cokernel colift.
//!
//! **Checks that release builds skip** (README, rule 5;
//! `docs/optimization-2026-11-27.md` §2.2). These constructions are
//! functors and natural maps by the proofs given here and at each of them:
//! `P(c)` and `I(c)`; direct sums with their injections and projections;
//! kernels and cokernels with their embeddings and projections; inverses of
//! isomorphisms; the morphisms that [`crate::FiniteHomSets::morphisms`],
//! `ν⁻¹` and the lifts give (combinations of solutions of the naturality
//! equations); `ε` and `η`. Release builds skip their checks, debug builds
//! run them (and check that `ε` is onto) and return their errors. The
//! public constructors ([`Representations::representation`],
//! [`Representations::from_generators`], [`Representations::morphism`]) and
//! the universal morphisms of the caller's cones are checked in every
//! build.
//!
//! **Homomorphism structure** (CAP's linear one, into [`MatrixCategory`]).
//! `Hom(M, N)` is the solution space of the linear equations `M(s) · φ_d −
//! φ_c · N(s) = 0` (one per generator `s: c → d`) in the entries of the
//! `φ_c`; `H(M, N)` is its dimension, `ν(φ)` the coordinates of `φ` in the
//! canonical basis of the solutions (the rows of the kernel of the system,
//! [`MatrixCategory`]'s basis), and `H(α, β)` the matrix of `φ ↦ α ; φ ;
//! β` in those bases. `ν` is linear and bijective, and natural by its
//! definition, so lifts and colifts come from those of matrices
//! ([`crate::hom_structure::derived`]).
//!
//! **Projectives** (Yoneda). `P(c) = F_p[Hom(c, −)]`, with the morphisms `g:
//! c → d` as the basis of `P(c)(d)` and `P(c)(f): g ↦ g ; f`, is projective:
//! `Hom(P(c), N) ≅ N(c)`, `φ ↦ φ_c(id_c)`, is exact in `N`. For generators
//! `(c_j, v_j)` of `M` (`v_j ∈ M(c_j)`), `ε: ⊕_j P(c_j) → M`, `g ↦ v_j ·
//! M(g)` on the `j`-th summand, is natural, and onto exactly when the `v_j`
//! generate `M`. [`Representations::epimorphism_from_projective`] chooses the
//! generators greedily: the unit vectors of each `M(c)` in turn, each kept
//! if it is not in the subrepresentation generated so far (spanned by the
//! `v_j · M(g)`), so no generator is redundant at the moment it is chosen.
//!
//! **Injectives** (dually). `I(c) = F_p[Hom(−, c)]^*`, with the dual basis
//! `δ_g` of the morphisms `g: d → c` in `I(c)(d)` and `I(c)(f): δ_g ↦ Σ_{f ;
//! g' = g} δ_{g'}` for `f: d → d'`, is injective: `Hom(N, I(c)) ≅ N(c)^*`,
//! `φ ↦ (n ↦ φ_c(n)(id_c))`, is exact in `N`. For functionals `(c_j, λ_j)`
//! (`λ_j` on `M(c_j)`), `η: M → ⊕_j I(c_j)`, `m ↦ (g ↦ λ_j(m · M(g)))`, is
//! natural (both sides of the square at `f` send `m` to `g' ↦ λ_j(m M(f ;
//! g'))`), and monic exactly when every nonzero `m ∈ M(d)` has some `λ_j(m
//! M(g)) ≠ 0`. [`Representations::monomorphism_into_injective`] adds, while
//! the kernel of `η` is nonzero at some `d`, the coordinate functional at
//! the first nonzero entry of the first vector `w` of that kernel (at the
//! first such `d`). Adding a functional appends columns to every `η_d`, so
//! no kernel grows (the new kernel is the old one cut by the new columns),
//! and the kernel at `d` loses `w`: the column of `g = id_d` sends `w` to
//! `λ(w) ≠ 0`. So `Σ_d dim ker η_d` drops at each step, and the loop ends
//! after at most `dim M` functionals with `η` monic.
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
};
use crate::category::{Category, same};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::hom_structure::{self, HasHomomorphismStructure};
use crate::limits::{Cone, ConeOf, IsomorphismTests, single_leg};
use crate::matrices::{Matrix, MatrixCategory, PrimeField};
use crate::resolutions::{HasEnoughInjectives, HasEnoughProjectives};
use crate::structure::HasLifts;
use caylex_bsgs::PermutationGroup;
use caylex_fincat::ValidatedFinCat;
use std::collections::HashMap;
use std::sync::Arc;

/// The category of representations of a finite category over `F_p` (see
/// the module documentation).
#[derive(Clone, Debug)]
pub struct Representations {
    category: Arc<ValidatedFinCat>,
    field: MatrixCategory,
}

impl PartialEq for Representations {
    fn eq(&self, other: &Self) -> bool {
        same(&self.category, &other.category) && self.field == other.field
    }
}

/// A representation: `dims[c] = dim M(c)` and `maps[f] = M(f)` for every
/// morphism `f` of the category, with the category and the field it was
/// built for (see the module documentation). Two representations are equal
/// when they are of the same category and field and have the same matrices.
#[derive(Clone)]
pub struct Representation {
    category: Arc<ValidatedFinCat>,
    field: PrimeField,
    dims: Vec<usize>,
    maps: Vec<Matrix>,
}

impl PartialEq for Representation {
    fn eq(&self, other: &Self) -> bool {
        self.dims == other.dims
            && self.field == other.field
            && same(&self.category, &other.category)
            && self.maps == other.maps
    }
}

impl std::fmt::Debug for Representation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Representation")
            .field("p", &self.field.characteristic())
            .field("dims", &self.dims)
            .field("maps", &self.maps)
            .finish_non_exhaustive()
    }
}

impl Representation {
    /// `dim M(c)` for each object.
    pub fn dims(&self) -> &[usize] {
        &self.dims
    }
    /// `M(f)`.
    ///
    /// # Panics
    ///
    /// If `f` is not a morphism of the category (as slice indexing does).
    pub fn map(&self, f: u32) -> &Matrix {
        &self.maps[f as usize]
    }
    /// The total dimension `Σ_c dim M(c)`.
    pub fn dimension(&self) -> usize {
        self.dims.iter().sum()
    }
}

/// A morphism of representations: `components[c] = φ_c`.
#[derive(Clone, Debug, PartialEq)]
pub struct RepMap {
    source: Arc<Representation>,
    range: Arc<Representation>,
    components: Vec<Matrix>,
}

impl RepMap {
    pub fn source(&self) -> &Representation {
        &self.source
    }
    pub fn range(&self) -> &Representation {
        &self.range
    }
    /// `φ_c` for each object.
    pub fn components(&self) -> &[Matrix] {
        &self.components
    }
}

impl Representations {
    /// The representations of `category` over `F_p`
    /// ([`Error::NotWellDefined`] unless `p` is a prime, as for
    /// [`MatrixCategory::new`]).
    pub fn new(category: Arc<ValidatedFinCat>, p: u32) -> Result<Self> {
        Ok(Self {
            category,
            field: MatrixCategory::new(p)?,
        })
    }
    /// The representations of the group `group` (its delooping `BG`, one
    /// object and a morphism per element, composed as permutations: first
    /// `f`, then `g`), listing at most `limit` elements
    /// ([`Error::LimitExceeded`] for a larger group).
    pub fn of_group(group: &PermutationGroup, p: u32, limit: usize) -> Result<Self> {
        let elements = group
            .elements(limit)?
            .ok_or(Error::LimitExceeded { limit })?;
        let index: HashMap<&[u32], u32> = elements
            .iter()
            .enumerate()
            .map(|(i, e)| (e.images(), i as u32))
            .collect();
        let n = elements.len();
        let identity = elements
            .iter()
            .position(|e| e.images().iter().enumerate().all(|(i, &x)| i == x as usize))
            .ok_or(Error::UniversalPropertyFails(
                "a group without its identity",
            ))?;
        let category =
            ValidatedFinCat::from_fn(1, vec![0; n], vec![0; n], vec![identity as u32], |f, g| {
                let product = elements[f as usize].compose(&elements[g as usize]).ok()?;
                index.get(product.images()).copied()
            })?;
        Self::new(Arc::new(category), p)
    }
    /// The finite category.
    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    /// The matrices over the same field.
    pub fn field(&self) -> &MatrixCategory {
        &self.field
    }
    fn objects(&self) -> usize {
        self.category.object_count()
    }
    /// A representation of this category and field with these data (not
    /// checked: the callers check it or prove it).
    fn value(&self, dims: Vec<usize>, maps: Vec<Matrix>) -> Representation {
        Representation {
            category: Arc::clone(&self.category),
            field: self.field.field(),
            dims,
            maps,
        }
    }
    /// [`Error::CategoryMismatch`] unless `m` is a representation of this
    /// category and field.
    fn owns(&self, m: &Representation) -> Result<()> {
        if m.field == self.field.field() && same(&m.category, &self.category) {
            Ok(())
        } else {
            Err(Error::CategoryMismatch)
        }
    }
    /// [`Self::owns`] for both ends of a morphism.
    fn owns_map(&self, phi: &RepMap) -> Result<()> {
        self.owns(&phi.source)?;
        self.owns(&phi.range)
    }
    /// [`Error::OutOfRange`] unless `c` is an object.
    fn object(&self, c: u32) -> Result<()> {
        if (c as usize) < self.objects() {
            Ok(())
        } else {
            Err(Error::OutOfRange {
                what: "object of the category",
                index: c as usize,
            })
        }
    }
    /// The morphisms `c → d`, in increasing order.
    fn hom(&self, c: u32, d: u32) -> Vec<u32> {
        self.category
            .leaving(c)
            .iter()
            .copied()
            .filter(|&g| self.category.cod(g) == d)
            .collect()
    }

    /// The representation with these dimensions and a matrix for every
    /// morphism, checked (see the module documentation):
    /// [`Error::WrongLength`] for the wrong number of dimensions or
    /// matrices, [`Error::NotADiagram`] for a matrix of the wrong shape,
    /// [`Error::NotWellDefined`] for an entry not below `p` or a failure of
    /// functoriality.
    pub fn representation(&self, dims: Vec<usize>, maps: Vec<Matrix>) -> Result<Representation> {
        let m = self.value(dims, maps);
        self.check(&m)?;
        Ok(m)
    }
    /// The representation with these dimensions and these matrices at the
    /// generators of the category (in the order of
    /// [`ValidatedFinCat::generating_set`]), extended to every morphism by
    /// products, and checked as [`Self::representation`] checks:
    /// [`Error::WrongLength`] for the wrong number of dimensions or
    /// generator matrices, [`Error::NotADiagram`] for a generator matrix of
    /// the wrong shape, [`Error::NotWellDefined`] for an entry not below `p`
    /// (all three before any product) or a failure of functoriality (a
    /// relation of the category that the matrices break).
    pub fn from_generators(
        &self,
        dims: Vec<usize>,
        generators: Vec<Matrix>,
    ) -> Result<Representation> {
        let cat = &*self.category;
        let set = cat.generating_set();
        if dims.len() != self.objects() {
            return Err(Error::WrongLength {
                what: "dimensions of a representation (one per object)",
                expected: self.objects(),
                actual: dims.len(),
            });
        }
        if generators.len() != set.len() {
            return Err(Error::WrongLength {
                what: "generator matrices of a representation (one per generator)",
                expected: set.len(),
                actual: generators.len(),
            });
        }
        for (&s, a) in set.iter().zip(&generators) {
            let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
            if a.rows() != dims[c] || a.cols() != dims[d] {
                return Err(Error::NotADiagram);
            }
            if !self.field.is_well_defined_morphism(a) {
                return Err(Error::NotWellDefined("matrix of a representation"));
            }
        }
        let mut maps: Vec<Option<Matrix>> = vec![None; cat.morphism_count()];
        let mut queue = Vec::new();
        for c in 0..self.objects() as u32 {
            maps[cat.identity(c) as usize] = Some(self.field.identity_morphism(&dims[c as usize]));
            queue.push(cat.identity(c));
        }
        while let Some(f) = queue.pop() {
            for (i, &s) in set.iter().enumerate() {
                if let Some(h) = cat.then(f, s) {
                    if maps[h as usize].is_none() {
                        let product = self.field.pre_compose(
                            maps[f as usize].as_ref().expect("assigned before queued"),
                            &generators[i],
                        )?;
                        maps[h as usize] = Some(product);
                        queue.push(h);
                    }
                }
            }
        }
        let maps = maps
            .into_iter()
            .map(|m| {
                m.ok_or(Error::UniversalPropertyFails(
                    "a morphism that is not a composite of generators",
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        self.representation(dims, maps)
    }
    /// The constant representation `F_p` (every map the identity): for a
    /// group, the trivial module.
    pub fn trivial(&self) -> Representation {
        let one = self.field.identity_morphism(&1);
        self.value(
            vec![1; self.objects()],
            vec![one; self.category.morphism_count()],
        )
    }
    /// The projective `P(c) = F_p[Hom(c, −)]` (see the module
    /// documentation; [`Error::OutOfRange`] unless `c` is an object).
    pub fn representable(&self, c: u32) -> Result<Representation> {
        self.object(c)?;
        let cat = &*self.category;
        let bases: Vec<Vec<u32>> = (0..self.objects() as u32).map(|d| self.hom(c, d)).collect();
        let maps = (0..cat.morphism_count() as u32)
            .map(|f| {
                let (d, e) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let mut entries = vec![0u32; bases[d].len() * bases[e].len()];
                for (i, &g) in bases[d].iter().enumerate() {
                    let h = cat.then(g, f).expect("g ends where f starts");
                    let j = bases[e].binary_search(&h).expect("g ; f leaves c");
                    entries[i * bases[e].len() + j] = 1;
                }
                self.field.matrix(bases[d].len(), bases[e].len(), entries)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims = bases.iter().map(Vec::len).collect();
        // Functorial: `g ; (f ; f') = (g ; f) ; f'`.
        self.proven(dims, maps)
    }
    /// The injective `I(c) = F_p[Hom(−, c)]^*` (see the module
    /// documentation; [`Error::OutOfRange`] unless `c` is an object).
    pub fn corepresentable_dual(&self, c: u32) -> Result<Representation> {
        self.object(c)?;
        let cat = &*self.category;
        let bases: Vec<Vec<u32>> = (0..self.objects() as u32).map(|d| self.hom(d, c)).collect();
        let maps = (0..cat.morphism_count() as u32)
            .map(|f| {
                let (d, e) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let mut entries = vec![0u32; bases[d].len() * bases[e].len()];
                for (j, &g2) in bases[e].iter().enumerate() {
                    // `δ_g ↦ Σ_{f ; g' = g} δ_{g'}`: entry `(f ; g', g')`.
                    let g = cat.then(f, g2).expect("f ends where g' starts");
                    let i = bases[d].binary_search(&g).expect("f ; g' arrives at c");
                    entries[i * bases[e].len() + j] = 1;
                }
                self.field.matrix(bases[d].len(), bases[e].len(), entries)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims = bases.iter().map(Vec::len).collect();
        // Functorial: `I(f ; f')` and `I(f) I(f')` both send `δ_g` to the
        // sum of `δ_{g''}` with `f ; f' ; g'' = g`.
        self.proven(dims, maps)
    }
    /// A representation whose functoriality holds by proof (stated at each
    /// call); debug builds check it.
    fn proven(&self, dims: Vec<usize>, maps: Vec<Matrix>) -> Result<Representation> {
        let m = self.value(dims, maps);
        if cfg!(debug_assertions) {
            self.check(&m)?;
        }
        Ok(m)
    }
    /// The checks of [`Self::representation`] (the value is of this
    /// category: the callers check it).
    fn check(&self, m: &Representation) -> Result<()> {
        let cat = &*self.category;
        let f = &self.field;
        if m.dims.len() != self.objects() {
            return Err(Error::WrongLength {
                what: "dimensions of a representation (one per object)",
                expected: self.objects(),
                actual: m.dims.len(),
            });
        }
        if m.maps.len() != cat.morphism_count() {
            return Err(Error::WrongLength {
                what: "matrices of a representation (one per morphism)",
                expected: cat.morphism_count(),
                actual: m.maps.len(),
            });
        }
        for (g, a) in m.maps.iter().enumerate() {
            let (c, d) = (cat.dom(g as u32) as usize, cat.cod(g as u32) as usize);
            if a.rows() != m.dims[c] || a.cols() != m.dims[d] {
                return Err(Error::NotADiagram);
            }
            if !f.is_well_defined_morphism(a) {
                return Err(Error::NotWellDefined("matrix of a representation"));
            }
        }
        for c in 0..self.objects() as u32 {
            if m.maps[cat.identity(c) as usize] != f.identity_morphism(&m.dims[c as usize]) {
                return Err(Error::NotWellDefined("representation (M(id) ≠ 1)"));
            }
        }
        for g in 0..cat.morphism_count() as u32 {
            for &s in cat.generating_set() {
                if let Some(h) = cat.then(g, s) {
                    let product = f.pre_compose(&m.maps[g as usize], &m.maps[s as usize])?;
                    if product != m.maps[h as usize] {
                        return Err(Error::NotWellDefined(
                            "representation (M(f ; g) ≠ M(f) · M(g))",
                        ));
                    }
                }
            }
        }
        Ok(())
    }
    /// The morphism with these components, checked:
    /// [`Error::CategoryMismatch`] for a representation of another
    /// category or field, [`Error::WrongLength`] unless there is one
    /// component per object, [`Error::NotADiagram`] for a wrong shape,
    /// [`Error::NotWellDefined`] for an entry not below `p` or a failure of
    /// naturality (at a generator). The representations are not checked
    /// again.
    pub fn morphism(
        &self,
        source: &Representation,
        range: &Representation,
        components: Vec<Matrix>,
    ) -> Result<RepMap> {
        self.owns(source)?;
        self.owns(range)?;
        let phi = RepMap {
            source: Arc::new(source.clone()),
            range: Arc::new(range.clone()),
            components,
        };
        self.check_map(&phi)?;
        Ok(phi)
    }
    /// The checks of [`Self::morphism`] after the ends (of this category:
    /// the callers check it).
    fn check_map(&self, phi: &RepMap) -> Result<()> {
        let cat = &*self.category;
        let f = &self.field;
        if phi.components.len() != self.objects() {
            return Err(Error::WrongLength {
                what: "components of a morphism of representations (one per object)",
                expected: self.objects(),
                actual: phi.components.len(),
            });
        }
        for (c, a) in phi.components.iter().enumerate() {
            if a.rows() != phi.source.dims[c] || a.cols() != phi.range.dims[c] {
                return Err(Error::NotADiagram);
            }
            if !f.is_well_defined_morphism(a) {
                return Err(Error::NotWellDefined(
                    "component of a morphism of representations",
                ));
            }
        }
        for &s in cat.generating_set() {
            let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
            let left = f.pre_compose(&phi.source.maps[s as usize], &phi.components[d])?;
            let right = f.pre_compose(&phi.components[c], &phi.range.maps[s as usize])?;
            if left != right {
                return Err(Error::NotWellDefined(
                    "morphism of representations (not natural)",
                ));
            }
        }
        Ok(())
    }
    /// A morphism whose naturality holds by proof (stated at each call);
    /// debug builds check it.
    fn proven_map(
        &self,
        source: Arc<Representation>,
        range: Arc<Representation>,
        components: Vec<Matrix>,
    ) -> Result<RepMap> {
        let phi = RepMap {
            source,
            range,
            components,
        };
        if cfg!(debug_assertions) {
            self.check(&phi.source)?;
            self.check(&phi.range)?;
            self.check_map(&phi)?;
        }
        Ok(phi)
    }
    /// The universal morphism of a cone given back by the caller, checked
    /// for naturality in every build ([`Error::NotWellDefined`] with
    /// `what`): its proof needs the cone to be the one this category built.
    fn universal_map(
        &self,
        source: Arc<Representation>,
        range: Arc<Representation>,
        components: Vec<Matrix>,
        what: &'static str,
    ) -> Result<RepMap> {
        let phi = RepMap {
            source,
            range,
            components,
        };
        match self.check_map(&phi) {
            Ok(()) => Ok(phi),
            Err(Error::NotWellDefined(_)) => Err(Error::NotWellDefined(what)),
            Err(e) => Err(e),
        }
    }
    /// The block-diagonal matrix of the blocks, in order.
    fn block_diagonal(&self, blocks: &[&Matrix]) -> Result<Matrix> {
        let rows: usize = blocks.iter().map(|b| b.rows()).sum();
        let cols: usize = blocks.iter().map(|b| b.cols()).sum();
        let mut entries = vec![0u32; rows * cols];
        let (mut r0, mut c0) = (0, 0);
        for b in blocks {
            for i in 0..b.rows() {
                for j in 0..b.cols() {
                    entries[(r0 + i) * cols + c0 + j] = b.entry(i, j);
                }
            }
            r0 += b.rows();
            c0 += b.cols();
        }
        self.field.matrix(rows, cols, entries)
    }
    /// The matrix with the given blocks side by side (equal numbers of
    /// rows `rows`).
    fn side_by_side(&self, rows: usize, blocks: &[Matrix]) -> Result<Matrix> {
        let cols: usize = blocks.iter().map(|b| b.cols()).sum();
        let mut entries = vec![0u32; rows * cols];
        let mut c0 = 0;
        for b in blocks {
            for i in 0..rows {
                for j in 0..b.cols() {
                    entries[i * cols + c0 + j] = b.entry(i, j);
                }
            }
            c0 += b.cols();
        }
        self.field.matrix(rows, cols, entries)
    }
    /// The matrix with the given blocks stacked (equal numbers of columns
    /// `cols`).
    fn stacked(&self, cols: usize, blocks: &[Matrix]) -> Result<Matrix> {
        let rows: usize = blocks.iter().map(|b| b.rows()).sum();
        let mut entries = Vec::with_capacity(rows * cols);
        for b in blocks {
            entries.extend_from_slice(b.entries());
        }
        self.field.matrix(rows, cols, entries)
    }
    /// The direct sum of representations, with block-diagonal matrices.
    fn sum_of(&self, summands: &[&Representation]) -> Result<Representation> {
        let dims = (0..self.objects())
            .map(|c| summands.iter().map(|m| m.dims[c]).sum())
            .collect();
        let maps = (0..self.category.morphism_count())
            .map(|f| {
                let blocks: Vec<&Matrix> = summands.iter().map(|m| &m.maps[f]).collect();
                self.block_diagonal(&blocks)
            })
            .collect::<Result<Vec<_>>>()?;
        // Functorial blockwise.
        self.proven(dims, maps)
    }

    /// The layout of the unknowns of `Hom(a, b)`: the entries of each `φ_c`,
    /// object after object, row after row.
    fn hom_system(&self, a: &Representation, b: &Representation) -> Result<(Vec<usize>, Matrix)> {
        let cat = &*self.category;
        let mut offsets = Vec::with_capacity(self.objects() + 1);
        let mut total = 0usize;
        for c in 0..self.objects() {
            offsets.push(total);
            total = total
                .checked_add(a.dims[c].checked_mul(b.dims[c]).ok_or(Error::TooLarge)?)
                .ok_or(Error::TooLarge)?;
        }
        offsets.push(total);
        // One equation per generator `s: c → d` and entry `(i, j')` of `M(s)
        // φ_d − φ_c N(s)` (`dim M(c) × dim N(d)`); the system is `x · E = 0`
        // with `x` the unknowns.
        let mut columns: Vec<Vec<(usize, u32)>> = Vec::new();
        let p = self.field.field();
        for &s in cat.generating_set() {
            let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
            let (ms, ns) = (&a.maps[s as usize], &b.maps[s as usize]);
            for i in 0..a.dims[c] {
                for j in 0..b.dims[d] {
                    let mut column = Vec::new();
                    for t in 0..a.dims[d] {
                        let x = ms.entry(i, t);
                        if x != 0 {
                            column.push((offsets[d] + t * b.dims[d] + j, x));
                        }
                    }
                    for t in 0..b.dims[c] {
                        let x = ns.entry(t, j);
                        if x != 0 {
                            column.push((offsets[c] + i * b.dims[c] + t, p.reduce(-i64::from(x))));
                        }
                    }
                    columns.push(column);
                }
            }
        }
        let cols = columns.len();
        let mut entries = vec![0u32; total.checked_mul(cols).ok_or(Error::TooLarge)?];
        for (j, column) in columns.iter().enumerate() {
            for &(row, x) in column {
                let e = &mut entries[row * cols + j];
                *e = p.reduce(i64::from(*e) + i64::from(x));
            }
        }
        Ok((offsets, self.field.matrix(total, cols, entries)?))
    }
    /// The basis of `Hom(a, b)`: its vectors of unknowns as the rows of a
    /// matrix (`H(a, b) × unknowns`), and the layout.
    fn hom_basis(&self, a: &Representation, b: &Representation) -> Result<(Vec<usize>, Matrix)> {
        let (offsets, system) = self.hom_system(a, b)?;
        let kernel = self.field.kernel(&system)?;
        Ok((offsets, single_leg(&kernel)?.clone()))
    }
    /// The unknowns of `φ` (its entries, object after object).
    fn flatten(&self, phi: &RepMap) -> Result<Matrix> {
        let entries: Vec<u32> = phi
            .components
            .iter()
            .flat_map(|m| m.entries().iter().copied())
            .collect();
        self.field.matrix(1, entries.len(), entries)
    }
    /// The morphism `a → b` with these unknowns.
    fn unflatten(
        &self,
        a: &Representation,
        b: &Representation,
        offsets: &[usize],
        x: &Matrix,
    ) -> Result<RepMap> {
        let components = (0..self.objects())
            .map(|c| {
                let part = x.entries()[offsets[c]..offsets[c + 1]].to_vec();
                self.field.matrix(a.dims[c], b.dims[c], part)
            })
            .collect::<Result<Vec<_>>>()?;
        // A combination of solutions of the naturality equations.
        self.proven_map(Arc::new(a.clone()), Arc::new(b.clone()), components)
    }
}

impl Category for Representations {
    type Object = Representation;
    type Morphism = RepMap;
    fn source(&self, f: &RepMap) -> Representation {
        (*f.source).clone()
    }
    fn range(&self, f: &RepMap) -> Representation {
        (*f.range).clone()
    }
    fn identity_morphism(&self, a: &Representation) -> RepMap {
        let a = Arc::new(a.clone());
        RepMap {
            components: a
                .dims
                .iter()
                .map(|d| self.field.identity_morphism(d))
                .collect(),
            source: Arc::clone(&a),
            range: a,
        }
    }
    fn pre_compose(&self, f: &RepMap, g: &RepMap) -> Result<RepMap> {
        self.owns_map(f)?;
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        self.owns(&g.range)?;
        let components = f
            .components
            .iter()
            .zip(&g.components)
            .map(|(a, b)| self.field.pre_compose(a, b))
            .collect::<Result<Vec<_>>>()?;
        // Natural: the squares of `f` and `g` side by side.
        Ok(RepMap {
            source: Arc::clone(&f.source),
            range: Arc::clone(&g.range),
            components,
        })
    }
    fn is_equal_for_morphisms(&self, f: &RepMap, g: &RepMap) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &Representation) -> bool {
        self.owns(a).is_ok() && self.check(a).is_ok()
    }
    fn is_well_defined_morphism(&self, f: &RepMap) -> bool {
        self.owns_map(f).is_ok()
            && self.check(&f.source).is_ok()
            && self.check(&f.range).is_ok()
            && self.check_map(f).is_ok()
    }
}

/// `Hom(M, N)` listed as the `p^{H(M, N)}` combinations of its basis, in
/// lexicographic order of the coordinates (the last fastest).
impl crate::category::FiniteHomSets for Representations {
    fn morphisms(
        &self,
        a: &Representation,
        b: &Representation,
        limit: usize,
    ) -> Result<Vec<RepMap>> {
        self.owns(a)?;
        self.owns(b)?;
        let (offsets, basis) = self.hom_basis(a, b)?;
        let n = basis.rows();
        let p = self.field.field().characteristic() as usize;
        let count = u32::try_from(n)
            .ok()
            .and_then(|e| p.checked_pow(e))
            .filter(|&c| c <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        let mut coordinates = vec![0u32; n];
        for _ in 0..count {
            let x = self.field.matrix(1, n, coordinates.clone())?;
            let flat = self.field.pre_compose(&x, &basis)?;
            out.push(self.unflatten(a, b, &offsets, &flat)?);
            for x in coordinates.iter_mut().rev() {
                *x += 1;
                if (*x as usize) < p {
                    break;
                }
                *x = 0;
            }
        }
        Ok(out)
    }
}

impl PreAdditive for Representations {
    fn zero_morphism(&self, a: &Representation, b: &Representation) -> Result<RepMap> {
        self.owns(a)?;
        self.owns(b)?;
        let components = a
            .dims
            .iter()
            .zip(&b.dims)
            .map(|(x, y)| self.field.zero_morphism(x, y))
            .collect::<Result<Vec<_>>>()?;
        Ok(RepMap {
            source: Arc::new(a.clone()),
            range: Arc::new(b.clone()),
            components,
        })
    }
    fn addition_for_morphisms(&self, f: &RepMap, g: &RepMap) -> Result<RepMap> {
        self.owns_map(f)?;
        if f.source != g.source || f.range != g.range {
            return Err(Error::NotParallel);
        }
        let components = f
            .components
            .iter()
            .zip(&g.components)
            .map(|(a, b)| self.field.addition_for_morphisms(a, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(RepMap {
            source: Arc::clone(&f.source),
            range: Arc::clone(&f.range),
            components,
        })
    }
    fn additive_inverse_for_morphisms(&self, f: &RepMap) -> Result<RepMap> {
        self.owns_map(f)?;
        let components = f
            .components
            .iter()
            .map(|a| self.field.additive_inverse_for_morphisms(a))
            .collect::<Result<Vec<_>>>()?;
        Ok(RepMap {
            source: Arc::clone(&f.source),
            range: Arc::clone(&f.range),
            components,
        })
    }
}

impl HasZeroObject for Representations {
    fn zero_object(&self) -> Result<Representation> {
        let zero = self.field.zero_morphism(&0, &0)?;
        Ok(self.value(
            vec![0; self.objects()],
            vec![zero; self.category.morphism_count()],
        ))
    }
    fn universal_morphism_into_zero_object(&self, a: &Representation) -> Result<RepMap> {
        self.zero_morphism(a, &self.zero_object()?)
    }
    fn universal_morphism_from_zero_object(&self, a: &Representation) -> Result<RepMap> {
        self.zero_morphism(&self.zero_object()?, a)
    }
}

impl HasDirectSums for Representations {
    fn direct_sum(&self, summands: &[Representation]) -> Result<BiproductOf<Self>> {
        for m in summands {
            self.owns(m)?;
        }
        let refs: Vec<&Representation> = summands.iter().collect();
        let sum = Arc::new(self.sum_of(&refs)?);
        let mut injections = Vec::with_capacity(summands.len());
        let mut projections = Vec::with_capacity(summands.len());
        let mut before = vec![0usize; self.objects()];
        for m in summands {
            let mut ins = Vec::with_capacity(self.objects());
            let mut outs = Vec::with_capacity(self.objects());
            for c in 0..self.objects() {
                let (n, total, at) = (m.dims[c], sum.dims[c], before[c]);
                let mut entries = vec![0u32; n * total];
                for i in 0..n {
                    entries[i * total + at + i] = 1;
                }
                let inj = self.field.matrix(n, total, entries)?;
                outs.push(inj.transpose());
                ins.push(inj);
                before[c] += n;
            }
            let m = Arc::new(m.clone());
            // The block inclusions and projections commute with the
            // block-diagonal maps.
            injections.push(self.proven_map(Arc::clone(&m), Arc::clone(&sum), ins)?);
            projections.push(self.proven_map(Arc::clone(&sum), m, outs)?);
        }
        Ok(Biproduct {
            vertex: (*sum).clone(),
            projections,
            injections,
        })
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Representation,
        tau: &[RepMap],
    ) -> Result<RepMap> {
        self.owns(&sum.vertex)?;
        self.owns(test)?;
        if tau.len() != sum.injections.len() {
            return Err(Error::WrongLength {
                what: "morphisms into a direct sum",
                expected: sum.injections.len(),
                actual: tau.len(),
            });
        }
        let mut total = self.zero_morphism(test, &sum.vertex)?;
        for (t, i) in tau.iter().zip(&sum.injections) {
            total = self.addition_for_morphisms(&total, &self.pre_compose(t, i)?)?;
        }
        Ok(total)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &Representation,
        tau: &[RepMap],
    ) -> Result<RepMap> {
        self.owns(&sum.vertex)?;
        self.owns(test)?;
        if tau.len() != sum.projections.len() {
            return Err(Error::WrongLength {
                what: "morphisms from a direct sum",
                expected: sum.projections.len(),
                actual: tau.len(),
            });
        }
        let mut total = self.zero_morphism(&sum.vertex, test)?;
        for (t, p) in tau.iter().zip(&sum.projections) {
            total = self.addition_for_morphisms(&total, &self.pre_compose(p, t)?)?;
        }
        Ok(total)
    }
}

impl HasKernels for Representations {
    fn kernel(&self, phi: &RepMap) -> Result<ConeOf<Self>> {
        self.owns_map(phi)?;
        let cat = &*self.category;
        let cones = phi
            .components
            .iter()
            .map(|m| self.field.kernel(m))
            .collect::<Result<Vec<_>>>()?;
        let maps = (0..cat.morphism_count() as u32)
            .map(|f| {
                let (c, d) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let through = self
                    .field
                    .pre_compose(single_leg(&cones[c])?, phi.source.map(f))?;
                self.field
                    .kernel_lift(&phi.components[d], &cones[d], &through)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims = cones.iter().map(|k| k.vertex).collect();
        // The kernel of the functor category, pointwise (module
        // documentation).
        let k = Arc::new(self.proven(dims, maps)?);
        let legs = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let iota = self.proven_map(Arc::clone(&k), Arc::clone(&phi.source), legs)?;
        Ok(Cone {
            vertex: (*k).clone(),
            legs: vec![iota],
        })
    }
    fn kernel_lift(&self, phi: &RepMap, kernel: &ConeOf<Self>, tau: &RepMap) -> Result<RepMap> {
        let iota = single_leg(kernel)?;
        self.owns_map(phi)?;
        self.owns_map(tau)?;
        self.owns_map(iota)?;
        self.owns(&kernel.vertex)?;
        if tau.range != phi.source || iota.range != phi.source {
            return Err(Error::NotADiagram);
        }
        let components = (0..self.objects())
            .map(|c| {
                let cone = Cone {
                    vertex: kernel.vertex.dims[c],
                    legs: vec![iota.components[c].clone()],
                };
                self.field
                    .kernel_lift(&phi.components[c], &cone, &tau.components[c])
            })
            .collect::<Result<Vec<_>>>()?;
        // Natural when `ι` is monic (followed by it, both sides of a
        // square are those of `tau`), as for the kernel this category
        // built; but the cone is the caller's, so the result is checked in
        // every build.
        self.universal_map(
            Arc::clone(&tau.source),
            Arc::new(kernel.vertex.clone()),
            components,
            "kernel cone (the lift is not natural: the leg is not monic)",
        )
    }
}

impl HasCokernels for Representations {
    fn cokernel(&self, phi: &RepMap) -> Result<ConeOf<Self>> {
        self.owns_map(phi)?;
        let cat = &*self.category;
        let cones = phi
            .components
            .iter()
            .map(|m| self.field.cokernel(m))
            .collect::<Result<Vec<_>>>()?;
        let maps = (0..cat.morphism_count() as u32)
            .map(|f| {
                let (c, d) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let onto = self
                    .field
                    .pre_compose(phi.range.map(f), single_leg(&cones[d])?)?;
                self.field
                    .cokernel_colift(&phi.components[c], &cones[c], &onto)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims = cones.iter().map(|k| k.vertex).collect();
        // The cokernel of the functor category, pointwise.
        let q = Arc::new(self.proven(dims, maps)?);
        let legs = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let projection = self.proven_map(Arc::clone(&phi.range), Arc::clone(&q), legs)?;
        Ok(Cone {
            vertex: (*q).clone(),
            legs: vec![projection],
        })
    }
    fn cokernel_colift(
        &self,
        phi: &RepMap,
        cokernel: &ConeOf<Self>,
        tau: &RepMap,
    ) -> Result<RepMap> {
        let q = single_leg(cokernel)?;
        self.owns_map(phi)?;
        self.owns_map(tau)?;
        self.owns_map(q)?;
        self.owns(&cokernel.vertex)?;
        if tau.source != phi.range || q.source != phi.range {
            return Err(Error::NotADiagram);
        }
        let components = (0..self.objects())
            .map(|c| {
                let cone = Cone {
                    vertex: cokernel.vertex.dims[c],
                    legs: vec![q.components[c].clone()],
                };
                self.field
                    .cokernel_colift(&phi.components[c], &cone, &tau.components[c])
            })
            .collect::<Result<Vec<_>>>()?;
        // Natural when `q` is epic (preceded by it, both sides of a square
        // are those of `tau`); the cocone is the caller's, so the result is
        // checked in every build.
        self.universal_map(
            Arc::new(cokernel.vertex.clone()),
            Arc::clone(&tau.range),
            components,
            "cokernel cocone (the colift is not natural: the leg is not epic)",
        )
    }
}

impl IsomorphismTests for Representations {
    fn is_monomorphism(&self, f: &RepMap) -> Result<bool> {
        self.owns_map(f)?;
        for m in &f.components {
            if !self.field.is_monomorphism(m)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn is_epimorphism(&self, f: &RepMap) -> Result<bool> {
        self.owns_map(f)?;
        for m in &f.components {
            if !self.field.is_epimorphism(m)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn is_isomorphism(&self, f: &RepMap) -> Result<bool> {
        Ok(self.is_monomorphism(f)? && self.is_epimorphism(f)?)
    }
    fn inverse(&self, f: &RepMap) -> Result<RepMap> {
        self.owns_map(f)?;
        let components = f
            .components
            .iter()
            .map(|m| self.field.inverse(m))
            .collect::<Result<Vec<_>>>()?;
        // The inverse of a natural isomorphism is natural.
        self.proven_map(Arc::clone(&f.range), Arc::clone(&f.source), components)
    }
}

impl HasHomomorphismStructure for Representations {
    type Values = MatrixCategory;
    fn hom_structure_category(&self) -> &MatrixCategory {
        &self.field
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn hom_structure_on_objects(&self, a: &Representation, b: &Representation) -> Result<usize> {
        self.owns(a)?;
        self.owns(b)?;
        Ok(self.hom_basis(a, b)?.1.rows())
    }
    fn hom_structure_on_morphisms(&self, alpha: &RepMap, beta: &RepMap) -> Result<Matrix> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        // `H(a, b) → H(a', b')` for `alpha: a' → a`, `beta: b → b'`.
        let (a, b) = (&*alpha.range, &*beta.source);
        let (a2, b2) = (&*alpha.source, &*beta.range);
        let (offsets, basis) = self.hom_basis(a, b)?;
        let (_, target) = self.hom_basis(a2, b2)?;
        let rows = (0..basis.rows())
            .map(|i| {
                let row = self.field.matrix(1, basis.cols(), basis.row(i).to_vec())?;
                let phi = self.unflatten(a, b, &offsets, &row)?;
                let image = self.pre_compose(&self.pre_compose(alpha, &phi)?, beta)?;
                self.field.lift(&self.flatten(&image)?, &target)?.ok_or(
                    Error::UniversalPropertyFails(
                        "a composite of morphisms of representations is not natural",
                    ),
                )
            })
            .collect::<Result<Vec<_>>>()?;
        self.stacked(target.rows(), &rows)
    }
    fn interpret_morphism(&self, f: &RepMap) -> Result<Matrix> {
        self.owns_map(f)?;
        let (_, basis) = self.hom_basis(&f.source, &f.range)?;
        self.field
            .lift(&self.flatten(f)?, &basis)?
            .ok_or(Error::NotWellDefined(
                "morphism of representations (not natural)",
            ))
    }
    fn interpret_as_morphism(
        &self,
        a: &Representation,
        b: &Representation,
        x: &Matrix,
    ) -> Result<RepMap> {
        self.owns(a)?;
        self.owns(b)?;
        let (offsets, basis) = self.hom_basis(a, b)?;
        if x.rows() != 1 || x.cols() != basis.rows() {
            return Err(Error::NotADiagram);
        }
        if !self.field.is_well_defined_morphism(x) {
            return Err(Error::NotWellDefined(
                "interpretation of a morphism (an entry not below p)",
            ));
        }
        let flat = self.field.pre_compose(x, &basis)?;
        self.unflatten(a, b, &offsets, &flat)
    }
}

impl HasLifts for Representations {
    fn lift(&self, alpha: &RepMap, beta: &RepMap) -> Result<Option<RepMap>> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        hom_structure::derived::lift(self, alpha, beta)
    }
    fn colift(&self, alpha: &RepMap, beta: &RepMap) -> Result<Option<RepMap>> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        hom_structure::derived::colift(self, alpha, beta)
    }
}

impl HasEnoughProjectives for Representations {
    /// `ε: ⊕_j P(c_j) → M` on greedy generators (module documentation).
    fn epimorphism_from_projective(&self, m: &Representation) -> Result<RepMap> {
        self.owns(m)?;
        let cat = &*self.category;
        let f = &self.field;
        // The subrepresentation generated so far, as spanning rows.
        let mut span: Vec<Vec<Vec<u32>>> = vec![Vec::new(); self.objects()];
        let rank = |rows: &[Vec<u32>], n: usize| -> Result<usize> {
            let entries: Vec<u32> = rows.concat();
            Ok(f.rank(&f.matrix(rows.len(), n, entries)?))
        };
        let mut generators: Vec<(u32, Vec<u32>)> = Vec::new();
        for c in 0..self.objects() as u32 {
            let n = m.dims[c as usize];
            for t in 0..n {
                let mut v = vec![0u32; n];
                v[t] = 1;
                let before = rank(&span[c as usize], n)?;
                let mut with = span[c as usize].clone();
                with.push(v.clone());
                if rank(&with, n)? == before {
                    continue;
                }
                let row = f.matrix(1, n, v.clone())?;
                for &g in cat.leaving(c) {
                    let image = f.pre_compose(&row, m.map(g))?;
                    span[cat.cod(g) as usize].push(image.entries().to_vec());
                }
                generators.push((c, v));
            }
        }
        let summands = generators
            .iter()
            .map(|&(c, _)| self.representable(c))
            .collect::<Result<Vec<_>>>()?;
        let refs: Vec<&Representation> = summands.iter().collect();
        let p = Arc::new(self.sum_of(&refs)?);
        let components = (0..self.objects() as u32)
            .map(|d| {
                let rows = generators
                    .iter()
                    .flat_map(|(c, v)| self.hom(*c, d).into_iter().map(move |g| (v.clone(), g)))
                    .map(|(v, g)| {
                        let row = f.matrix(1, v.len(), v)?;
                        f.pre_compose(&row, m.map(g))
                    })
                    .collect::<Result<Vec<_>>>()?;
                self.stacked(m.dims[d as usize], &rows)
            })
            .collect::<Result<Vec<_>>>()?;
        // Natural by Yoneda: `g ↦ v_j · M(g)` sends `g ; f` to `v_j M(g)
        // M(f)`.
        let epsilon = self.proven_map(p, Arc::new(m.clone()), components)?;
        if cfg!(debug_assertions) && !self.is_epimorphism(&epsilon)? {
            return Err(Error::UniversalPropertyFails(
                "the greedy generators do not generate",
            ));
        }
        Ok(epsilon)
    }
    fn projective_lift(&self, alpha: &RepMap, epi: &RepMap) -> Result<RepMap> {
        self.lift(alpha, epi)?.ok_or(Error::NoLift)
    }
}

impl HasEnoughInjectives for Representations {
    /// `η: M → ⊕_j I(c_j)` on greedy functionals (module documentation).
    fn monomorphism_into_injective(&self, m: &Representation) -> Result<RepMap> {
        self.owns(m)?;
        let f = &self.field;
        let mut functionals: Vec<(u32, usize)> = Vec::new();
        loop {
            let eta = self.coembedding(m, &functionals)?;
            let mut found = None;
            for (d, component) in eta.components.iter().enumerate() {
                let kernel = f.kernel(component)?;
                let iota = single_leg(&kernel)?;
                if iota.rows() > 0 {
                    let w = iota.row(0);
                    let t = w
                        .iter()
                        .position(|&x| x != 0)
                        .expect("a basis vector is nonzero");
                    found = Some((d as u32, t));
                    break;
                }
            }
            match found {
                Some(next) => functionals.push(next),
                None => return Ok(eta),
            }
        }
    }
    fn injective_colift(&self, alpha: &RepMap, mono: &RepMap) -> Result<RepMap> {
        self.colift(alpha, mono)?.ok_or(Error::NoLift)
    }
}

impl Representations {
    /// `η: M → ⊕_j I(c_j)` for the coordinate functionals `(c_j, t_j)`
    /// (`λ_j(x) = x_{t_j}` on `M(c_j)`).
    fn coembedding(&self, m: &Representation, functionals: &[(u32, usize)]) -> Result<RepMap> {
        let f = &self.field;
        let summands = functionals
            .iter()
            .map(|&(c, _)| self.corepresentable_dual(c))
            .collect::<Result<Vec<_>>>()?;
        let refs: Vec<&Representation> = summands.iter().collect();
        let i = Arc::new(self.sum_of(&refs)?);
        let components = (0..self.objects() as u32)
            .map(|d| {
                let n = m.dims[d as usize];
                let blocks = functionals
                    .iter()
                    .map(|&(c, t)| {
                        // Column `g ∈ Hom(d, c)`: column `t` of `M(g)`.
                        let hom = self.hom(d, c);
                        let mut entries = vec![0u32; n * hom.len()];
                        for (j, &g) in hom.iter().enumerate() {
                            for r in 0..n {
                                entries[r * hom.len() + j] = m.map(g).entry(r, t);
                            }
                        }
                        f.matrix(n, hom.len(), entries)
                    })
                    .collect::<Result<Vec<_>>>()?;
                self.side_by_side(n, &blocks)
            })
            .collect::<Result<Vec<_>>>()?;
        // Natural (module documentation).
        self.proven_map(Arc::new(m.clone()), i, components)
    }
}

/// The limit functor `Rep(C) → Vect`: `lim M = {(m_c) : m_c M(f) = m_d}`,
/// the kernel of `⊕_c M(c) → ⊕_{s: c → d} M(d)`, `(m) ↦ (m_c M(s) −
/// m_d)_s` over the generators (equations at the generators give them at
/// composites); for `BG`, the invariants `M^G`. It is right adjoint to the
/// constant functor, `Hom(F_p, M) ≅ lim M`, so left exact; its right
/// derived functors are `Ext^n(F_p, M)` (for `BG`, group cohomology).
#[derive(Clone, Debug)]
pub struct Limit {
    representations: Representations,
}

/// The colimit functor `Rep(C) → Vect`: the cokernel of `⊕_{s: c → d} M(c)
/// → ⊕_c M(c)`, `m ↦ m (at c) − m M(s) (at d)`; for `BG`, the coinvariants
/// `M_G`. Left adjoint to the constant functor, so right exact; for `BG`
/// its left derived functors are group homology.
#[derive(Clone, Debug)]
pub struct Colimit {
    representations: Representations,
}

impl Representations {
    pub fn limit_functor(&self) -> Limit {
        Limit {
            representations: self.clone(),
        }
    }
    pub fn colimit_functor(&self) -> Colimit {
        Colimit {
            representations: self.clone(),
        }
    }
    /// The matrix `⊕_c M(c) → ⊕_{s: c → d} M(d)` of the limit (rows the
    /// elements of `⊕ M(c)`, object after object).
    fn limit_system(&self, m: &Representation) -> Result<Matrix> {
        let cat = &*self.category;
        let f = &self.field;
        let total = m.dimension();
        let mut start = Vec::with_capacity(self.objects());
        let mut at = 0;
        for &d in &m.dims {
            start.push(at);
            at += d;
        }
        let blocks = cat
            .generating_set()
            .iter()
            .map(|&s| {
                let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
                let n = m.dims[d];
                let mut entries = vec![0u32; total * n];
                for i in 0..m.dims[c] {
                    for j in 0..n {
                        entries[(start[c] + i) * n + j] = m.map(s).entry(i, j);
                    }
                }
                for j in 0..n {
                    let e = &mut entries[(start[d] + j) * n + j];
                    *e = f.field().reduce(i64::from(*e) - 1);
                }
                f.matrix(total, n, entries)
            })
            .collect::<Result<Vec<_>>>()?;
        self.side_by_side(total, &blocks)
    }
    /// `⊕_c φ_c`.
    fn total(&self, phi: &RepMap) -> Result<Matrix> {
        let blocks: Vec<&Matrix> = phi.components.iter().collect();
        self.block_diagonal(&blocks)
    }
}

impl Functor for Limit {
    type Source = Representations;
    type Range = MatrixCategory;
    fn source_category(&self) -> &Representations {
        &self.representations
    }
    fn range_category(&self) -> &MatrixCategory {
        &self.representations.field
    }
    fn apply_object(&self, m: &Representation) -> Result<usize> {
        let r = &self.representations;
        r.owns(m)?;
        Ok(r.field.kernel(&r.limit_system(m)?)?.vertex)
    }
    fn apply_morphism(&self, phi: &RepMap) -> Result<Matrix> {
        let r = &self.representations;
        r.owns_map(phi)?;
        let (from, to) = (r.limit_system(&phi.source)?, r.limit_system(&phi.range)?);
        let (kf, kt) = (r.field.kernel(&from)?, r.field.kernel(&to)?);
        let through = r.field.pre_compose(single_leg(&kf)?, &r.total(phi)?)?;
        r.field.kernel_lift(&to, &kt, &through)
    }
}

impl Functor for Colimit {
    type Source = Representations;
    type Range = MatrixCategory;
    fn source_category(&self) -> &Representations {
        &self.representations
    }
    fn range_category(&self) -> &MatrixCategory {
        &self.representations.field
    }
    fn apply_object(&self, m: &Representation) -> Result<usize> {
        let r = &self.representations;
        r.owns(m)?;
        Ok(r.field.cokernel(&r.colimit_system(m)?)?.vertex)
    }
    fn apply_morphism(&self, phi: &RepMap) -> Result<Matrix> {
        let r = &self.representations;
        r.owns_map(phi)?;
        let (from, to) = (
            r.colimit_system(&phi.source)?,
            r.colimit_system(&phi.range)?,
        );
        let (qf, qt) = (r.field.cokernel(&from)?, r.field.cokernel(&to)?);
        let onto = r.field.pre_compose(&r.total(phi)?, single_leg(&qt)?)?;
        r.field.cokernel_colift(&from, &qf, &onto)
    }
}

impl Representations {
    /// The matrix `⊕_{s: c → d} M(c) → ⊕_c M(c)` of the colimit: the
    /// transpose of [`Self::limit_system`] for the dual representation, so
    /// built directly as the row `m ↦ (m at c) − (m M(s) at d)`.
    fn colimit_system(&self, m: &Representation) -> Result<Matrix> {
        let cat = &*self.category;
        let f = &self.field;
        let total = m.dimension();
        let mut start = Vec::with_capacity(self.objects());
        let mut at = 0;
        for &d in &m.dims {
            start.push(at);
            at += d;
        }
        let blocks = cat
            .generating_set()
            .iter()
            .map(|&s| {
                let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
                let n = m.dims[c];
                let mut entries = vec![0u32; n * total];
                for i in 0..n {
                    entries[i * total + start[c] + i] = 1;
                    for j in 0..m.dims[d] {
                        let e = &mut entries[i * total + start[d] + j];
                        *e = f
                            .field()
                            .reduce(i64::from(*e) - i64::from(m.map(s).entry(i, j)));
                    }
                }
                f.matrix(n, total, entries)
            })
            .collect::<Result<Vec<_>>>()?;
        self.stacked(total, &blocks)
    }
}
