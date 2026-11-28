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
//! A representation is shared, not copied, by its clones and by the
//! morphisms that start or end at it (its matrices sit behind an [`Arc`]),
//! and two clones compare equal by pointer before their matrices are
//! compared.
//!
//! **Storage.** A representation holds the matrices of the identities and
//! of the generators of `C`; the matrix of another morphism is computed
//! when it is first asked for ([`Representation::map`]) and kept. For a
//! sum of representables `⊕ P(c_j)` (or of their duals) it is built
//! directly (block diagonal); otherwise it is the product along a spanning
//! tree of the morphisms by the generators, fixed by the category: `M(f ;
//! s) = M(f) · M(s)`, with `f` found before `f ; s`. For a functor this is
//! its matrix, whatever the tree, as every morphism is a composite of
//! generators. A functor is determined by its generators' matrices, so two
//! representations are equal when those are. The constructions here need
//! only the generators' matrices (kernels, cokernels, sums, the systems of
//! hom-spaces, the limit and colimit), or the rows `e_t · M(g)` and columns
//! `M(g) · e_t` of a few vectors along the same trees (the covers and
//! hulls); the checks of functoriality and the Yoneda bases ask for every
//! matrix.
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
//! q_d`) at the generators, and at the other morphisms by products when
//! asked for (the induced maps form a functor, and `ι` is monic, so `K(f ;
//! s) = K(f) K(s)` is the one matrix with `K(f ; s) ι = ι M(f ; s)`; dually
//! for `q`, epic). The kernel lift at a generator is read off without a
//! solve: `ι_c · M(s)` lies in the row space of `ι_d`, whose rows (the
//! canonical basis of `ker φ_d`) are the identity at their free columns, so
//! the lift is `ι_c · M(s)` at those columns; dually the colift is `N(s) ·
//! q_d` at the free rows of `q_c`. These are the limits and colimits of the
//! functor category,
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
//! equations); `ε` and `η`. Two shortcuts hold by proof too: the Yoneda
//! bases of hom-spaces (below), and the maps induced on kernels and
//! cokernels read off at the free columns and rows. Release builds skip
//! their checks, debug builds run them (they check that `ε` is onto,
//! compare the Yoneda basis with the system's on small hom-spaces, and the
//! read-off maps with the checked lifts) and return their errors. So every
//! representation and every morphism of representations is a functor and
//! a natural map, by a check or by one of these proofs, and
//! [`Category::is_well_defined_object`] and
//! [`Category::is_well_defined_morphism`] check the category and the field
//! in every build and the rest (functoriality, naturality) in debug builds
//! only, as for [`crate::GSets`]. The public constructors
//! ([`Representations::representation`],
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
//! definition, so lifts and colifts come from those of matrices (as
//! [`crate::hom_structure::derived`] derives them, with each basis computed
//! once).
//!
//! *The canonical basis without the system.* The canonical basis of the
//! solutions `W` (unknowns `x_0, …, x_{U−1}`) depends on `W` alone: its
//! free columns are the positions `j` that are the last nonzero entry of
//! some vector of `W` (column `j` of the system is a combination of the
//! columns before it exactly when a solution ends at `j`), and the basis
//! vector of the free column `j` is the one vector of `W` that is `1` at
//! `j` and `0` at the other free columns (`W` projects isomorphically onto
//! the free coordinates). So any basis of `W`, brought to reduced echelon
//! form from the right (pivots taken from the last column down, each
//! eliminated from every other row), gives the same vectors, in the order
//! of their pivots. When `M = ⊕_j P(c_j)` was built as a sum of
//! representables, Yoneda gives a basis of `Hom(M, N)` at once: for each
//! `j` and each unit vector `e_t` of `N(c_j)`, `g ↦ e_t · N(g)` on the
//! `j`-th summand (the row of `g` in `M(d)`) and `0` on the others; when
//! `N = ⊕_j I(c_j)`, dually, for each `j` and coordinate `t` of `M(c_j)`,
//! `m ↦ (g ↦ (m · M(g))_t)` into the `j`-th summand. Vectors of different
//! summands have disjoint supports (rows, or columns, of the `φ_d`), so
//! the reduction runs summand by summand. These replace the elimination of
//! the system, of `Σ_s dim M(c) dim N(d)` equations, for the projectives
//! and injectives of the resolutions (debug builds compare the two bases
//! on small hom-spaces). `H(α, β)` is computed for all basis vectors at
//! once, object by object (`α_c · φ_c · β_c`), and its coordinates are the
//! entries at the free columns of the target, checked by one product.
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
//! The span at each object is kept in echelon form, and closed under the
//! generators' matrices when a generator is added (a vector new to the span
//! at `c` sends its images `v · M(s)` to the spans at the targets of the
//! generators `s` out of `c`): every morphism is a composite of generators,
//! so this closure is the subrepresentation generated, the same subspace
//! the `v_j · M(g)` span, and each test is one reduction. The components
//! of `ε` are the rows `e_{t_j} · M(g)`, computed along the tree for all the
//! generators at an object at once.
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
//! after at most `dim M` functionals with `η` monic. As kernels never grow,
//! an object whose kernel is zero stays so, and the search for the first
//! `d` resumes where the last one stopped; only the columns of `η` are
//! kept between the steps (the columns `M(g) · e_t` of the new functional,
//! along the tree of the morphisms into `c`: `M(s ; g) e_t = M(s) · M(g)
//! e_t`), and `η` and its range are built once, at the end.
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
};
use crate::category::{Category, same};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::hom_structure::HasHomomorphismStructure;
use crate::limits::{Cone, ConeOf, IsomorphismTests, defined, single_leg};
use crate::matrices::{Matrix, MatrixCategory, PrimeField};
use crate::resolutions::{HasEnoughInjectives, HasEnoughProjectives};
use crate::structure::HasLifts;
use caylex_bsgs::PermutationGroup;
use caylex_fincat::ValidatedFinCat;
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

/// The category of representations of a finite category over `F_p` (see
/// the module documentation).
#[derive(Clone, Debug)]
pub struct Representations {
    category: Arc<ValidatedFinCat>,
    field: MatrixCategory,
    trees: Arc<Trees>,
}

/// Spanning trees of the morphisms by the generators, from the identities
/// and the generators (the roots): `forward[h] = (f, s)` with `h = f ; s`,
/// `backward[h] = (s, g)` with `h = s ; g`, and `order`, `backward_order`
/// the other morphisms in the order found, each after its parent (a
/// breadth-first search).
#[derive(Debug)]
struct Trees {
    forward: Vec<(u32, u32)>,
    order: Vec<u32>,
    backward: Vec<(u32, u32)>,
    backward_order: Vec<u32>,
}

/// The parent of a root.
const ROOT: (u32, u32) = (u32::MAX, u32::MAX);

/// The parents and the order of one tree of [`Trees`].
type Tree = (Vec<(u32, u32)>, Vec<u32>);

impl Trees {
    fn new(cat: &ValidatedFinCat) -> Result<Self> {
        let m = cat.morphism_count();
        let mut roots: Vec<u32> = (0..cat.object_count() as u32)
            .map(|c| cat.identity(c))
            .collect();
        roots.extend(
            cat.generating_set()
                .iter()
                .copied()
                .filter(|&s| !cat.is_identity(s)),
        );
        let search = |forward: bool| -> Result<Tree> {
            let mut parent = vec![None; m];
            for &r in &roots {
                parent[r as usize] = Some(ROOT);
            }
            let mut queue = roots.clone();
            let mut order = Vec::new();
            let mut at = 0;
            while at < queue.len() {
                let f = queue[at];
                at += 1;
                for &s in cat.generating_set() {
                    let h = if forward {
                        cat.then(f, s)
                    } else {
                        cat.then(s, f)
                    };
                    if let Some(h) = h {
                        if parent[h as usize].is_none() {
                            parent[h as usize] = Some(if forward { (f, s) } else { (s, f) });
                            order.push(h);
                            queue.push(h);
                        }
                    }
                }
            }
            let parent = parent
                .into_iter()
                .map(|p| {
                    p.ok_or(Error::UniversalPropertyFails(
                        "a morphism that is not a composite of generators",
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok((parent, order))
        };
        let (forward, order) = search(true)?;
        let (backward, backward_order) = search(false)?;
        Ok(Self {
            forward,
            order,
            backward,
            backward_order,
        })
    }
}

/// The morphisms `c → d` of `cat`, in increasing order.
fn hom_of(cat: &ValidatedFinCat, c: u32, d: u32) -> Vec<u32> {
    cat.leaving(c)
        .iter()
        .copied()
        .filter(|&g| cat.cod(g) == d)
        .collect()
}

/// `P(c)(f)`: the row of `g: c → dom f` has its `1` at `g ; f`.
fn representable_matrix(cat: &ValidatedFinCat, field: &MatrixCategory, c: u32, f: u32) -> Matrix {
    let (from, to) = (hom_of(cat, c, cat.dom(f)), hom_of(cat, c, cat.cod(f)));
    let mut entries = vec![0u32; from.len() * to.len()];
    for (i, &g) in from.iter().enumerate() {
        let h = cat.then(g, f).expect("g ends where f starts");
        let j = to.binary_search(&h).expect("g ; f leaves c");
        entries[i * to.len() + j] = 1;
    }
    field
        .matrix(from.len(), to.len(), entries)
        .expect("entries 0 and 1")
}

/// `I(c)(f)`: `δ_g ↦ Σ_{f ; g' = g} δ_{g'}`, entry `(f ; g', g')`.
fn dual_matrix(cat: &ValidatedFinCat, field: &MatrixCategory, c: u32, f: u32) -> Matrix {
    let (from, to) = (hom_of(cat, cat.dom(f), c), hom_of(cat, cat.cod(f), c));
    let mut entries = vec![0u32; from.len() * to.len()];
    for (j, &g2) in to.iter().enumerate() {
        let g = cat.then(f, g2).expect("f ends where g' starts");
        let i = from.binary_search(&g).expect("f ; g' arrives at c");
        entries[i * to.len() + j] = 1;
    }
    field
        .matrix(from.len(), to.len(), entries)
        .expect("entries 0 and 1")
}

/// The block-diagonal matrix of the blocks, in order.
fn block_diagonal(field: &MatrixCategory, blocks: &[&Matrix]) -> Result<Matrix> {
    let rows: usize = blocks.iter().map(|b| b.rows()).sum();
    let cols: usize = blocks.iter().map(|b| b.cols()).sum();
    let mut entries = vec![0u32; rows.checked_mul(cols).ok_or(Error::TooLarge)?];
    let (mut r0, mut c0) = (0, 0);
    for b in blocks {
        for i in 0..b.rows() {
            entries[(r0 + i) * cols + c0..(r0 + i) * cols + c0 + b.cols()]
                .copy_from_slice(b.row(i));
        }
        r0 += b.rows();
        c0 += b.cols();
    }
    field.matrix(rows, cols, entries)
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
    data: Arc<RepData>,
}

struct RepData {
    category: Arc<ValidatedFinCat>,
    field: MatrixCategory,
    trees: Arc<Trees>,
    dims: Vec<usize>,
    /// Set for the identities and the generators; the others when first
    /// asked for (module documentation, *Storage*).
    maps: Vec<OnceLock<Matrix>>,
    /// How it was built, when that gives its hom-spaces by Yoneda and its
    /// matrices directly (not part of its value: equal representations may
    /// differ here).
    shape: Shape,
}

impl RepData {
    /// `M(f)` for a sum of representables or of their duals, directly.
    fn direct(&self, objects: &[u32], dual: bool, f: u32) -> Matrix {
        let cat = &*self.category;
        let mut built: Vec<Option<Matrix>> = vec![None; cat.object_count()];
        for &c in objects {
            if built[c as usize].is_none() {
                built[c as usize] = Some(if dual {
                    dual_matrix(cat, &self.field, c, f)
                } else {
                    representable_matrix(cat, &self.field, c, f)
                });
            }
        }
        let blocks: Vec<&Matrix> = objects
            .iter()
            .map(|&c| built[c as usize].as_ref().expect("built above"))
            .collect();
        block_diagonal(&self.field, &blocks).expect("the sum is not too large: it exists")
    }
}

/// See [`RepData::shape`].
#[derive(Clone, Debug, PartialEq)]
enum Shape {
    Plain,
    /// `⊕_j P(c_j)`, exactly as [`Representations::sum_of`] lays out the
    /// representables `P(c_j)` of these objects.
    Free(Vec<u32>),
    /// `⊕_j I(c_j)`, likewise.
    Cofree(Vec<u32>),
}

/// Equal when of the same category and field, with the same matrices at the
/// generators (a functor is determined by them).
impl PartialEq for Representation {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (&*self.data, &*other.data);
        Arc::ptr_eq(&self.data, &other.data)
            || (a.dims == b.dims
                && a.field == b.field
                && same(&a.category, &b.category)
                && a.category
                    .generating_set()
                    .iter()
                    .all(|&s| self.map(s) == other.map(s)))
    }
}

/// The dimensions and the matrices of the generators.
impl std::fmt::Debug for Representation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let generators: Vec<&Matrix> = self
            .data
            .category
            .generating_set()
            .iter()
            .map(|&s| self.map(s))
            .collect();
        f.debug_struct("Representation")
            .field("p", &self.data.field.field().characteristic())
            .field("dims", &self.data.dims)
            .field("generators", &generators)
            .finish_non_exhaustive()
    }
}

impl Representation {
    /// `dim M(c)` for each object.
    pub fn dims(&self) -> &[usize] {
        &self.data.dims
    }
    /// `M(f)` (computed when first asked for, see the module
    /// documentation).
    ///
    /// # Panics
    ///
    /// If `f` is not a morphism of the category (as slice indexing does).
    pub fn map(&self, f: u32) -> &Matrix {
        let data = &*self.data;
        if let Some(m) = data.maps[f as usize].get() {
            return m;
        }
        match &data.shape {
            Shape::Free(objects) => {
                data.maps[f as usize].get_or_init(|| data.direct(objects, false, f))
            }
            Shape::Cofree(objects) => {
                data.maps[f as usize].get_or_init(|| data.direct(objects, true, f))
            }
            Shape::Plain => {
                // The ancestors not yet computed, then down the tree.
                let mut chain = vec![f];
                loop {
                    let (parent, _) = data.trees.forward[*chain.last().expect("nonempty") as usize];
                    if data.maps[parent as usize].get().is_some() {
                        break;
                    }
                    chain.push(parent);
                }
                for &h in chain.iter().rev() {
                    let (parent, s) = data.trees.forward[h as usize];
                    let m = data
                        .field
                        .pre_compose(
                            data.maps[parent as usize].get().expect("computed first"),
                            data.maps[s as usize].get().expect("a generator"),
                        )
                        .expect("the shapes of a functor compose");
                    // Another thread may have set it: the same matrix.
                    let _ = data.maps[h as usize].set(m);
                }
                data.maps[f as usize].get().expect("set above")
            }
        }
    }
    /// The total dimension `Σ_c dim M(c)`.
    pub fn dimension(&self) -> usize {
        self.data.dims.iter().sum()
    }
    fn shape(&self) -> &Shape {
        &self.data.shape
    }
}

/// A morphism of representations: `components[c] = φ_c`.
#[derive(Clone, Debug, PartialEq)]
pub struct RepMap {
    source: Representation,
    range: Representation,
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

/// The canonical basis of `Hom(a, b)` (see the module documentation).
struct HomBasis {
    /// The unknowns of `φ_c` start at `offsets[c]` (entries row after row);
    /// `offsets[objects]` is their number `U`.
    offsets: Vec<usize>,
    /// The basis vectors as rows (`H(a, b) × U`).
    basis: Matrix,
    /// The free column of each row, increasing: the basis is the identity
    /// there, so these entries of a solution are its coordinates.
    pivots: Vec<usize>,
}

/// `a · b` in `F_p`.
fn mul(p: PrimeField, a: u32, b: u32) -> u32 {
    (u64::from(a) * u64::from(b) % u64::from(p.characteristic())) as u32
}

/// `y += x · v` in `F_p`, entrywise.
fn add_multiple(p: PrimeField, y: &mut [u32], x: u32, v: &[u32]) {
    if p.characteristic() == 2 {
        // `x = 1`.
        for (a, &b) in y.iter_mut().zip(v) {
            *a ^= b;
        }
        return;
    }
    let q = u64::from(p.characteristic());
    for (a, &b) in y.iter_mut().zip(v) {
        if b != 0 {
            *a = ((u64::from(*a) + u64::from(x) * u64::from(b)) % q) as u32;
        }
    }
}

/// The row vector `v · m`. (The products of [`MatrixCategory`] first
/// repack `m`, which costs as much as this product when `v` is one row.) For
/// `p < 2^16` the sums are reduced once: each term is below `2^32` and there
/// are fewer than `2^32` of them.
fn row_times(p: PrimeField, v: &[u32], m: &Matrix) -> Vec<u32> {
    let q = u64::from(p.characteristic());
    if q == 2 || q >= 1 << 16 {
        let mut out = vec![0u32; m.cols()];
        for (i, &x) in v.iter().enumerate() {
            if x != 0 {
                add_multiple(p, &mut out, x, m.row(i));
            }
        }
        return out;
    }
    let mut sums = vec![0u64; m.cols()];
    for (i, &x) in v.iter().enumerate() {
        if x != 0 {
            for (a, &b) in sums.iter_mut().zip(m.row(i)) {
                *a += u64::from(x) * u64::from(b);
            }
        }
    }
    sums.into_iter().map(|a| (a % q) as u32).collect()
}

/// The column vector `m · v`, reduced as in [`row_times`].
fn times_column(p: PrimeField, m: &Matrix, v: &[u32]) -> Vec<u32> {
    let q = u64::from(p.characteristic());
    (0..m.rows())
        .map(|r| {
            let row = m.row(r).iter().zip(v);
            if q >= 1 << 16 {
                row.fold(0u64, |s, (&a, &b)| (s + u64::from(a) * u64::from(b)) % q) as u32
            } else {
                (row.map(|(&a, &b)| u64::from(a) * u64::from(b)).sum::<u64>() % q) as u32
            }
        })
        .collect()
}

/// The position of the last nonzero entry of a vector of a canonical basis
/// (its free column: the basis is `1` there and zero past it).
fn last_nonzero(v: &[u32]) -> usize {
    v.iter()
        .rposition(|&x| x != 0)
        .expect("a basis vector is nonzero")
}

/// Bring the rows (independent vectors of length `len`) to reduced echelon
/// form from the right: for each column from the last down, the first row
/// not yet used that is nonzero there is scaled to `1` there and eliminated
/// from every other row. Returns `(pivot column, row)` for every row. The
/// rows not yet used are zero past the current column (their entries at
/// later pivots were eliminated, and no unused row is nonzero at a later
/// column without a pivot), so each row ends at its pivot and is zero at
/// the other pivots.
fn reduce_from_the_right(p: PrimeField, rows: &mut [Vec<u32>], len: usize) -> Vec<(usize, usize)> {
    let mut used = vec![false; rows.len()];
    let mut pivots = Vec::with_capacity(rows.len());
    for col in (0..len).rev() {
        if pivots.len() == rows.len() {
            break;
        }
        let Some(r) = (0..rows.len()).find(|&r| !used[r] && rows[r][col] != 0) else {
            continue;
        };
        used[r] = true;
        let s = p.inv(rows[r][col]);
        if s != 1 {
            for x in rows[r][..=col].iter_mut() {
                *x = mul(p, *x, s);
            }
        }
        let pivot_row = std::mem::take(&mut rows[r]);
        for (i, row) in rows.iter_mut().enumerate() {
            if i != r && row[col] != 0 {
                let x = p.neg(row[col]);
                add_multiple(p, &mut row[..=col], x, &pivot_row[..=col]);
            }
        }
        rows[r] = pivot_row;
        pivots.push((col, r));
    }
    pivots
}

/// An echelon basis of a subspace of `F_p^n`, grown a vector at a time:
/// rows with distinct pivots (their first nonzero entry, `1`), in increasing
/// order of pivot. Reducing a vector by the rows in that order zeroes it at
/// every pivot (a row is zero before its pivot, so later rows do not undo
/// earlier ones), and the result is zero exactly when the vector lies in
/// the span (a nonzero combination of the rows is nonzero at the least
/// pivot among its terms).
struct Span {
    field: PrimeField,
    rows: Vec<(usize, Vec<u32>)>,
}

impl Span {
    fn new(field: PrimeField) -> Self {
        Self {
            field,
            rows: Vec::new(),
        }
    }
    fn reduce(&self, v: &mut [u32]) {
        for (pivot, row) in &self.rows {
            let x = v[*pivot];
            if x != 0 {
                add_multiple(
                    self.field,
                    &mut v[*pivot..],
                    self.field.neg(x),
                    &row[*pivot..],
                );
            }
        }
    }
    fn contains_unit(&self, n: usize, t: usize) -> bool {
        let mut v = vec![0u32; n];
        v[t] = 1;
        self.reduce(&mut v);
        v.iter().all(|&x| x == 0)
    }
    /// Whether `v` was new to the span (it is added then).
    fn insert(&mut self, v: &[u32]) -> bool {
        let mut w = v.to_vec();
        self.reduce(&mut w);
        let Some(pivot) = w.iter().position(|&x| x != 0) else {
            return false;
        };
        let s = self.field.inv(w[pivot]);
        if s != 1 {
            for x in w[pivot..].iter_mut() {
                *x = mul(self.field, *x, s);
            }
        }
        let at = self.rows.partition_point(|(q, _)| *q < pivot);
        self.rows.insert(at, (pivot, w));
        true
    }
}

impl Representations {
    /// The representations of `category` over `F_p`
    /// ([`Error::NotWellDefined`] unless `p` is a prime, as for
    /// [`MatrixCategory::new`]).
    pub fn new(category: Arc<ValidatedFinCat>, p: u32) -> Result<Self> {
        let field = MatrixCategory::new(p)?;
        let trees = Arc::new(Trees::new(&category)?);
        Ok(Self {
            category,
            field,
            trees,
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
    /// checked: the callers check it or prove it), every matrix given.
    fn value(&self, dims: Vec<usize>, maps: Vec<Matrix>, shape: Shape) -> Representation {
        self.store(dims, maps.into_iter().map(Some).collect(), shape)
    }
    /// The representation with these matrices at the generators (in the
    /// order of [`ValidatedFinCat::generating_set`]) and the identities, the
    /// others computed when asked for.
    fn generated(&self, dims: Vec<usize>, generators: Vec<Matrix>, shape: Shape) -> Representation {
        let cat = &*self.category;
        let mut maps: Vec<Option<Matrix>> = vec![None; cat.morphism_count()];
        for c in 0..self.objects() as u32 {
            maps[cat.identity(c) as usize] = Some(self.field.identity_morphism(&dims[c as usize]));
        }
        for (&s, m) in cat.generating_set().iter().zip(generators) {
            maps[s as usize] = Some(m);
        }
        self.store(dims, maps, shape)
    }
    fn store(&self, dims: Vec<usize>, maps: Vec<Option<Matrix>>, shape: Shape) -> Representation {
        let maps = maps
            .into_iter()
            .map(|m| {
                let cell = OnceLock::new();
                if let Some(m) = m {
                    let _ = cell.set(m);
                }
                cell
            })
            .collect();
        Representation {
            data: Arc::new(RepData {
                category: Arc::clone(&self.category),
                field: self.field,
                trees: Arc::clone(&self.trees),
                dims,
                maps,
                shape,
            }),
        }
    }
    /// [`Error::CategoryMismatch`] unless `m` is a representation of this
    /// category and field.
    fn owns(&self, m: &Representation) -> Result<()> {
        if m.data.field == self.field && same(&m.data.category, &self.category) {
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
        hom_of(&self.category, c, d)
    }

    /// The representation with these dimensions and a matrix for every
    /// morphism, checked (see the module documentation):
    /// [`Error::WrongLength`] for the wrong number of dimensions or
    /// matrices, [`Error::NotADiagram`] for a matrix of the wrong shape,
    /// [`Error::NotWellDefined`] for an entry not below `p` or a failure of
    /// functoriality.
    pub fn representation(&self, dims: Vec<usize>, maps: Vec<Matrix>) -> Result<Representation> {
        let m = self.value(dims, maps, Shape::Plain);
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
        // The other matrices along the tree; the check asks for all of them.
        let m = self.generated(dims, generators, Shape::Plain);
        self.check(&m)?;
        Ok(m)
    }
    /// The constant representation `F_p` (every map the identity): for a
    /// group, the trivial module.
    pub fn trivial(&self) -> Representation {
        let one = self.field.identity_morphism(&1);
        self.value(
            vec![1; self.objects()],
            vec![one; self.category.morphism_count()],
            Shape::Plain,
        )
    }
    /// The projective `P(c) = F_p[Hom(c, −)]` (see the module
    /// documentation; [`Error::OutOfRange`] unless `c` is an object).
    pub fn representable(&self, c: u32) -> Result<Representation> {
        self.object(c)?;
        let cat = &*self.category;
        let dims = (0..self.objects() as u32)
            .map(|d| self.hom(c, d).len())
            .collect();
        let generators = cat
            .generating_set()
            .iter()
            .map(|&s| representable_matrix(cat, &self.field, c, s))
            .collect();
        // Functorial: `g ; (f ; f') = (g ; f) ; f'`.
        self.proven(dims, generators, Shape::Free(vec![c]))
    }
    /// The injective `I(c) = F_p[Hom(−, c)]^*` (see the module
    /// documentation; [`Error::OutOfRange`] unless `c` is an object).
    pub fn corepresentable_dual(&self, c: u32) -> Result<Representation> {
        self.object(c)?;
        let cat = &*self.category;
        let dims = (0..self.objects() as u32)
            .map(|d| self.hom(d, c).len())
            .collect();
        let generators = cat
            .generating_set()
            .iter()
            .map(|&s| dual_matrix(cat, &self.field, c, s))
            .collect();
        // Functorial: `I(f ; f')` and `I(f) I(f')` both send `δ_g` to the
        // sum of `δ_{g''}` with `f ; f' ; g'' = g`.
        self.proven(dims, generators, Shape::Cofree(vec![c]))
    }
    /// `⊕_j P(c_j)` (or, with `dual`, `⊕_j I(c_j)`), each summand built
    /// once per object.
    fn sum_of_objects(&self, objects: &[u32], dual: bool) -> Result<Representation> {
        let mut built: Vec<Option<Representation>> = vec![None; self.objects()];
        for &c in objects {
            if built[c as usize].is_none() {
                built[c as usize] = Some(if dual {
                    self.corepresentable_dual(c)?
                } else {
                    self.representable(c)?
                });
            }
        }
        let summands: Vec<&Representation> = objects
            .iter()
            .map(|&c| built[c as usize].as_ref().expect("built above"))
            .collect();
        // Shaped `Free(objects)` (or `Cofree`) by `sum_of`.
        self.sum_of(&summands)
    }
    /// A representation with these matrices at the generators whose
    /// functoriality holds by proof (stated at each call); debug builds
    /// check it (asking for every matrix).
    fn proven(
        &self,
        dims: Vec<usize>,
        generators: Vec<Matrix>,
        shape: Shape,
    ) -> Result<Representation> {
        let m = self.generated(dims, generators, shape);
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
        if m.dims().len() != self.objects() {
            return Err(Error::WrongLength {
                what: "dimensions of a representation (one per object)",
                expected: self.objects(),
                actual: m.dims().len(),
            });
        }
        if m.data.maps.len() != cat.morphism_count() {
            return Err(Error::WrongLength {
                what: "matrices of a representation (one per morphism)",
                expected: cat.morphism_count(),
                actual: m.data.maps.len(),
            });
        }
        for g in 0..cat.morphism_count() {
            let a = m.map(g as u32);
            let (c, d) = (cat.dom(g as u32) as usize, cat.cod(g as u32) as usize);
            if a.rows() != m.dims()[c] || a.cols() != m.dims()[d] {
                return Err(Error::NotADiagram);
            }
            if !f.is_well_defined_morphism(a) {
                return Err(Error::NotWellDefined("matrix of a representation"));
            }
        }
        for c in 0..self.objects() as u32 {
            if *m.map(cat.identity(c)) != f.identity_morphism(&m.dims()[c as usize]) {
                return Err(Error::NotWellDefined("representation (M(id) ≠ 1)"));
            }
        }
        for g in 0..cat.morphism_count() as u32 {
            for &s in cat.generating_set() {
                if let Some(h) = cat.then(g, s) {
                    let product = f.pre_compose(m.map(g), m.map(s))?;
                    if product != *m.map(h) {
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
            source: source.clone(),
            range: range.clone(),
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
            if a.rows() != phi.source.dims()[c] || a.cols() != phi.range.dims()[c] {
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
            let left = f.pre_compose(phi.source.map(s), &phi.components[d])?;
            let right = f.pre_compose(&phi.components[c], phi.range.map(s))?;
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
        source: Representation,
        range: Representation,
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
        source: Representation,
        range: Representation,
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
        block_diagonal(&self.field, blocks)
    }
    /// The matrix with the given blocks side by side (equal numbers of
    /// rows `rows`).
    fn side_by_side(&self, rows: usize, blocks: &[Matrix]) -> Result<Matrix> {
        let cols: usize = blocks.iter().map(|b| b.cols()).sum();
        let mut entries = vec![0u32; rows * cols];
        let mut c0 = 0;
        for b in blocks {
            for i in 0..rows {
                entries[i * cols + c0..i * cols + c0 + b.cols()].copy_from_slice(b.row(i));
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
            .map(|c| summands.iter().map(|m| m.dims()[c]).sum())
            .collect();
        let generators = self
            .category
            .generating_set()
            .iter()
            .map(|&s| {
                let blocks: Vec<&Matrix> = summands.iter().map(|m| m.map(s)).collect();
                self.block_diagonal(&blocks)
            })
            .collect::<Result<Vec<_>>>()?;
        // Functorial blockwise. A sum of sums of representables (or of
        // their duals) is the sum of all of them, as a block-diagonal
        // matrix of block-diagonal matrices is block diagonal.
        let shape = if summands.is_empty() {
            Shape::Plain
        } else if summands.iter().all(|m| matches!(m.shape(), Shape::Free(_))) {
            Shape::Free(
                summands
                    .iter()
                    .flat_map(|m| match m.shape() {
                        Shape::Free(objects) => objects.clone(),
                        _ => Vec::new(),
                    })
                    .collect(),
            )
        } else if summands
            .iter()
            .all(|m| matches!(m.shape(), Shape::Cofree(_)))
        {
            Shape::Cofree(
                summands
                    .iter()
                    .flat_map(|m| match m.shape() {
                        Shape::Cofree(objects) => objects.clone(),
                        _ => Vec::new(),
                    })
                    .collect(),
            )
        } else {
            Shape::Plain
        };
        self.proven(dims, generators, shape)
    }

    /// The offsets of the unknowns of `Hom(a, b)`: the entries of each
    /// `φ_c`, object after object, row after row.
    fn hom_offsets(&self, a: &Representation, b: &Representation) -> Result<Vec<usize>> {
        let mut offsets = Vec::with_capacity(self.objects() + 1);
        let mut total = 0usize;
        for c in 0..self.objects() {
            offsets.push(total);
            total = total
                .checked_add(
                    a.dims()[c]
                        .checked_mul(b.dims()[c])
                        .ok_or(Error::TooLarge)?,
                )
                .ok_or(Error::TooLarge)?;
        }
        offsets.push(total);
        Ok(offsets)
    }
    /// The linear system of `Hom(a, b)`, laid out by [`Self::hom_offsets`].
    fn hom_system(&self, a: &Representation, b: &Representation) -> Result<(Vec<usize>, Matrix)> {
        let cat = &*self.category;
        let offsets = self.hom_offsets(a, b)?;
        let total = offsets[self.objects()];
        // One equation per generator `s: c → d` and entry `(i, j')` of `M(s)
        // φ_d − φ_c N(s)` (`dim M(c) × dim N(d)`); the system is `x · E = 0`
        // with `x` the unknowns.
        let mut columns: Vec<Vec<(usize, u32)>> = Vec::new();
        let p = self.field.field();
        let (ad, bd) = (a.dims(), b.dims());
        for &s in cat.generating_set() {
            let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
            let (ms, ns) = (a.map(s), b.map(s));
            for i in 0..ad[c] {
                for j in 0..bd[d] {
                    let mut column = Vec::new();
                    for t in 0..ad[d] {
                        let x = ms.entry(i, t);
                        if x != 0 {
                            column.push((offsets[d] + t * bd[d] + j, x));
                        }
                    }
                    for t in 0..bd[c] {
                        let x = ns.entry(t, j);
                        if x != 0 {
                            column.push((offsets[c] + i * bd[c] + t, p.reduce(-i64::from(x))));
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
    /// The canonical basis of `Hom(a, b)` from its linear system.
    fn hom_basis_by_system(&self, a: &Representation, b: &Representation) -> Result<HomBasis> {
        let (offsets, system) = self.hom_system(a, b)?;
        let kernel = self.field.kernel(&system)?;
        let basis = single_leg(&kernel)?.clone();
        // A row is `1` at its free column and zero past it (the pivot
        // columns past it are zero, as the RREF is), so its free column is
        // its last nonzero entry.
        let pivots = (0..basis.rows())
            .map(|i| last_nonzero(basis.row(i)))
            .collect();
        Ok(HomBasis {
            offsets,
            basis,
            pivots,
        })
    }
    /// The canonical basis of `Hom(a, b)` (see the module documentation):
    /// by Yoneda when `a` is a sum of representables or `b` one of their
    /// duals, else from the system.
    fn hom_basis(&self, a: &Representation, b: &Representation) -> Result<HomBasis> {
        let yoneda = match (a.shape(), b.shape()) {
            (Shape::Free(objects), _) => Some(self.hom_basis_by_yoneda(a, b, objects, false)?),
            (_, Shape::Cofree(objects)) => Some(self.hom_basis_by_yoneda(a, b, objects, true)?),
            _ => None,
        };
        let Some(basis) = yoneda else {
            return self.hom_basis_by_system(a, b);
        };
        if cfg!(debug_assertions) {
            // The two bases agree (module documentation); compared where the
            // system is small.
            let unknowns = basis.offsets[self.objects()];
            if unknowns <= 400 {
                let other = self.hom_basis_by_system(a, b)?;
                if other.basis != basis.basis || other.pivots != basis.pivots {
                    return Err(Error::UniversalPropertyFails(
                        "the Yoneda basis of a hom-space is not the canonical one",
                    ));
                }
            }
        }
        Ok(basis)
    }
    /// The canonical basis of `Hom(a, b)` for `a = ⊕_j P(c_j)` (or, with
    /// `dual`, for `b = ⊕_j I(c_j)`), the `c_j` being `objects`: the Yoneda
    /// vectors of each summand, reduced from the right, merged in the order
    /// of their pivots (module documentation).
    fn hom_basis_by_yoneda(
        &self,
        a: &Representation,
        b: &Representation,
        objects: &[u32],
        dual: bool,
    ) -> Result<HomBasis> {
        let offsets = self.hom_offsets(a, b)?;
        let total = offsets[self.objects()];
        let p = self.field.field();
        // The rows (or columns, dually) that earlier summands take at each
        // object.
        let mut before = vec![0usize; self.objects()];
        // `(pivot, summand, values)` for every basis vector, and the
        // positions of each summand's unknowns.
        let mut vectors: Vec<(usize, usize, Vec<u32>)> = Vec::new();
        let mut supports: Vec<Vec<usize>> = Vec::with_capacity(objects.len());
        for (j, &c) in objects.iter().enumerate() {
            // The positions of this summand's unknowns, increasing, and its
            // vectors there.
            let n = if dual { a.dims() } else { b.dims() }[c as usize];
            let mut positions = Vec::new();
            let mut rows: Vec<Vec<u32>> = vec![Vec::new(); n];
            for d in 0..self.objects() {
                let bd = b.dims()[d];
                if dual {
                    // Column `before[d] + i` of `φ_d` is `δ_g` for the `i`-th
                    // `g: d → c`; `φ_d(e_r)` there is `(e_r · M(g))_t`.
                    let homs = self.hom(d as u32, c);
                    for r in 0..a.dims()[d] {
                        for (i, &g) in homs.iter().enumerate() {
                            positions.push(offsets[d] + r * bd + before[d] + i);
                            let m = a.map(g);
                            for (t, row) in rows.iter_mut().enumerate() {
                                row.push(m.entry(r, t));
                            }
                        }
                    }
                    before[d] += homs.len();
                } else {
                    // Row `before[d] + i` of `φ_d` is the `i`-th `g: c → d`,
                    // sent to `e_t · N(g)`.
                    let homs = self.hom(c, d as u32);
                    for (i, &g) in homs.iter().enumerate() {
                        let start = offsets[d] + (before[d] + i) * bd;
                        positions.extend(start..start + bd);
                        let m = b.map(g);
                        for (t, row) in rows.iter_mut().enumerate() {
                            row.extend_from_slice(m.row(t));
                        }
                    }
                    before[d] += homs.len();
                }
            }
            let len = positions.len();
            let pivots = reduce_from_the_right(p, &mut rows, len);
            if pivots.len() != n {
                return Err(Error::UniversalPropertyFails(
                    "the Yoneda vectors of a hom-space are not independent",
                ));
            }
            for (col, r) in pivots {
                vectors.push((positions[col], j, std::mem::take(&mut rows[r])));
            }
            supports.push(positions);
        }
        vectors.sort_by_key(|v| v.0);
        let h = vectors.len();
        let mut entries = vec![0u32; h.checked_mul(total).ok_or(Error::TooLarge)?];
        for (i, (_, j, values)) in vectors.iter().enumerate() {
            let row = &mut entries[i * total..(i + 1) * total];
            for (&at, &x) in supports[*j].iter().zip(values) {
                row[at] = x;
            }
        }
        Ok(HomBasis {
            offsets,
            basis: self.field.matrix(h, total, entries)?,
            pivots: vectors.iter().map(|v| v.0).collect(),
        })
    }
    /// `H(a, b)`: by Yoneda, `Σ_j dim b(c_j)` for `a = ⊕_j P(c_j)` and `Σ_j
    /// dim a(c_j)` for `b = ⊕_j I(c_j)`; else the number of basis vectors.
    fn hom_dimension(&self, a: &Representation, b: &Representation) -> Result<usize> {
        let count = match (a.shape(), b.shape()) {
            (Shape::Free(objects), _) => objects.iter().map(|&c| b.dims()[c as usize]).sum(),
            (_, Shape::Cofree(objects)) => objects.iter().map(|&c| a.dims()[c as usize]).sum(),
            _ => return Ok(self.hom_basis_by_system(a, b)?.basis.rows()),
        };
        if cfg!(debug_assertions) && count != self.hom_basis(a, b)?.basis.rows() {
            return Err(Error::UniversalPropertyFails(
                "the Yoneda dimension of a hom-space",
            ));
        }
        Ok(count)
    }
    /// The coordinates `ν(φ)` of a morphism in a basis of its hom-space: its
    /// entries at the free columns, checked to reproduce it
    /// ([`Error::NotWellDefined`] if it is not natural).
    fn coordinates(&self, basis: &HomBasis, phi: &RepMap) -> Result<Matrix> {
        let flat = self.flatten(phi)?;
        let x = flat.entries();
        let y = self.field.matrix(
            1,
            basis.pivots.len(),
            basis.pivots.iter().map(|&j| x[j]).collect(),
        )?;
        if self.field.pre_compose(&y, &basis.basis)? != flat {
            return Err(Error::NotWellDefined(
                "morphism of representations (not natural)",
            ));
        }
        Ok(y)
    }
    /// The matrix of `φ ↦ α ; φ ; β` from the basis `from` of `Hom(a, b)`
    /// to the coordinates in the basis `to` of `Hom(a2, b2)`, for `α: a2 →
    /// a` and `β: b → b2` (`None` for identities): for every basis vector at
    /// once, `α_c · φ_c · β_c` object by object (the blocks `φ_c` of all
    /// vectors stacked for `β_c`, then side by side for `α_c`), and the
    /// coordinates at the free columns of `to`, checked by one product.
    #[allow(clippy::too_many_arguments)]
    fn transport(
        &self,
        from: &HomBasis,
        (a, b): (&Representation, &Representation),
        to: &HomBasis,
        (a2, b2): (&Representation, &Representation),
        alpha: Option<&RepMap>,
        beta: Option<&RepMap>,
    ) -> Result<Matrix> {
        let f = &self.field;
        let h = from.basis.rows();
        let total = to.offsets[self.objects()];
        let mut image = vec![0u32; h.checked_mul(total).ok_or(Error::TooLarge)?];
        for c in 0..self.objects() {
            let (ac, bc) = (a.dims()[c], b.dims()[c]);
            let (a2c, b2c) = (a2.dims()[c], b2.dims()[c]);
            if h == 0 || ac * bc == 0 || a2c * b2c == 0 {
                continue;
            }
            let (start, end) = (from.offsets[c], from.offsets[c + 1]);
            let mut blocks = Vec::with_capacity(h * ac * bc);
            for i in 0..h {
                blocks.extend_from_slice(&from.basis.row(i)[start..end]);
            }
            // Rows `(i, r)`: row `r` of `φ^{(i)}_c`, then of `φ^{(i)}_c ; β_c`.
            let mut y = f.matrix(h * ac, bc, blocks)?;
            if let Some(beta) = beta {
                y = f.pre_compose(&y, &beta.components[c])?;
            }
            let at = to.offsets[c];
            match alpha {
                Some(alpha) => {
                    // `[Y_0 | … | Y_{h−1}]`, then `α_c ·` it.
                    let width = h * b2c;
                    let mut side = vec![0u32; ac * width];
                    for i in 0..h {
                        for r in 0..ac {
                            side[r * width + i * b2c..r * width + (i + 1) * b2c]
                                .copy_from_slice(y.row(i * ac + r));
                        }
                    }
                    let z = f.pre_compose(&alpha.components[c], &f.matrix(ac, width, side)?)?;
                    for i in 0..h {
                        for r in 0..a2c {
                            let out = i * total + at + r * b2c;
                            image[out..out + b2c]
                                .copy_from_slice(&z.row(r)[i * b2c..(i + 1) * b2c]);
                        }
                    }
                }
                None => {
                    for i in 0..h {
                        let out = i * total + at;
                        image[out..out + ac * b2c]
                            .copy_from_slice(&y.entries()[i * ac * b2c..(i + 1) * ac * b2c]);
                    }
                }
            }
        }
        let image = f.matrix(h, total, image)?;
        let k = to.pivots.len();
        let mut coordinates = Vec::with_capacity(h * k);
        for i in 0..h {
            let row = image.row(i);
            coordinates.extend(to.pivots.iter().map(|&j| row[j]));
        }
        let coordinates = f.matrix(h, k, coordinates)?;
        if f.pre_compose(&coordinates, &to.basis)? != image {
            return Err(Error::UniversalPropertyFails(
                "a composite of morphisms of representations is not natural",
            ));
        }
        Ok(coordinates)
    }
    /// `a · M(s)`. For a sum of representables, every row of `M(s)` has
    /// one `1` (the row of `g` at `g ; s`), so the product adds the columns
    /// of `a` into their images, without a matrix product.
    fn times_generator(&self, a: &Matrix, m: &Representation, s: u32) -> Result<Matrix> {
        let ms = m.map(s);
        if !matches!(m.shape(), Shape::Free(_)) || a.cols() != ms.rows() {
            return self.field.pre_compose(a, ms);
        }
        let p = self.field.field();
        let image: Vec<usize> = (0..ms.rows())
            .map(|r| {
                ms.row(r)
                    .iter()
                    .position(|&x| x != 0)
                    .expect("a row of a representable's matrix has a 1")
            })
            .collect();
        let cols = ms.cols();
        let mut out = vec![0u32; a.rows() * cols];
        for (i, o) in out.chunks_exact_mut(cols.max(1)).enumerate().take(a.rows()) {
            for (r, &x) in a.row(i).iter().enumerate() {
                if x != 0 {
                    let e = &mut o[image[r]];
                    *e = p.add(*e, x);
                }
            }
        }
        self.field.matrix(a.rows(), cols, out)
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
                self.field.matrix(a.dims()[c], b.dims()[c], part)
            })
            .collect::<Result<Vec<_>>>()?;
        // A combination of solutions of the naturality equations.
        self.proven_map(a.clone(), b.clone(), components)
    }
}

impl Category for Representations {
    type Object = Representation;
    type Morphism = RepMap;
    fn source(&self, f: &RepMap) -> Representation {
        f.source.clone()
    }
    fn range(&self, f: &RepMap) -> Representation {
        f.range.clone()
    }
    fn identity_morphism(&self, a: &Representation) -> RepMap {
        RepMap {
            components: a
                .dims()
                .iter()
                .map(|d| self.field.identity_morphism(d))
                .collect(),
            source: a.clone(),
            range: a.clone(),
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
            source: f.source.clone(),
            range: g.range.clone(),
            components,
        })
    }
    fn is_equal_for_morphisms(&self, f: &RepMap, g: &RepMap) -> bool {
        f == g
    }
    /// The category and field in every build; functoriality in debug builds
    /// only (every representation is a functor by a check or a proof: see
    /// the module documentation).
    fn is_well_defined_object(&self, a: &Representation) -> bool {
        self.owns(a).is_ok() && (!cfg!(debug_assertions) || self.check(a).is_ok())
    }
    /// The category and field of both ends in every build; functoriality
    /// and naturality in debug builds only (module documentation).
    fn is_well_defined_morphism(&self, f: &RepMap) -> bool {
        self.owns_map(f).is_ok()
            && (!cfg!(debug_assertions)
                || (self.check(&f.source).is_ok()
                    && self.check(&f.range).is_ok()
                    && self.check_map(f).is_ok()))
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
        let hom = self.hom_basis(a, b)?;
        let n = hom.basis.rows();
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
            let flat = self.field.pre_compose(&x, &hom.basis)?;
            out.push(self.unflatten(a, b, &hom.offsets, &flat)?);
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
            .dims()
            .iter()
            .zip(b.dims())
            .map(|(x, y)| self.field.zero_morphism(x, y))
            .collect::<Result<Vec<_>>>()?;
        Ok(RepMap {
            source: a.clone(),
            range: b.clone(),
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
            source: f.source.clone(),
            range: f.range.clone(),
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
            source: f.source.clone(),
            range: f.range.clone(),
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
            Shape::Plain,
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
        let sum = self.sum_of(&refs)?;
        let mut injections = Vec::with_capacity(summands.len());
        let mut projections = Vec::with_capacity(summands.len());
        let mut before = vec![0usize; self.objects()];
        for m in summands {
            let mut ins = Vec::with_capacity(self.objects());
            let mut outs = Vec::with_capacity(self.objects());
            for (c, at) in before.iter_mut().enumerate() {
                let (n, total) = (m.dims()[c], sum.dims()[c]);
                let mut entries = vec![0u32; n * total];
                for i in 0..n {
                    entries[i * total + *at + i] = 1;
                }
                let inj = self.field.matrix(n, total, entries)?;
                outs.push(inj.transpose());
                ins.push(inj);
                *at += n;
            }
            // The block inclusions and projections commute with the
            // block-diagonal maps.
            injections.push(self.proven_map(m.clone(), sum.clone(), ins)?);
            projections.push(self.proven_map(sum.clone(), m.clone(), outs)?);
        }
        Ok(Biproduct {
            vertex: sum,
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
        // The free column of each basis vector of each kernel.
        let free = cones
            .iter()
            .map(|k| {
                let iota = single_leg(k)?;
                Ok((0..iota.rows())
                    .map(|v| last_nonzero(iota.row(v)))
                    .collect())
            })
            .collect::<Result<Vec<Vec<usize>>>>()?;
        // `K(s)` at the generators, the other matrices by products when
        // asked for: `K` is a functor (module documentation), so `K(f ; s)
        // = K(f) K(s)`, the only matrix with `K(f ; s) ι = ι M(f ; s)` (`ι`
        // is monic).
        let generators = cat
            .generating_set()
            .iter()
            .map(|&f| {
                let (c, d) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let through = self.times_generator(single_leg(&cones[c])?, &phi.source, f)?;
                // `through` lies in the row space of `ι_d` (it is killed by
                // `φ_d`), whose canonical basis is the identity at its free
                // columns: the lift is `through` there. Debug builds compare
                // it with the checked kernel lift.
                let pivots = &free[d];
                let mut entries = Vec::with_capacity(through.rows() * pivots.len());
                for i in 0..through.rows() {
                    let row = through.row(i);
                    entries.extend(pivots.iter().map(|&j| row[j]));
                }
                let lift = self.field.matrix(through.rows(), pivots.len(), entries)?;
                if cfg!(debug_assertions)
                    && lift
                        != self
                            .field
                            .kernel_lift(&phi.components[d], &cones[d], &through)?
                {
                    return Err(Error::UniversalPropertyFails(
                        "the map induced on a kernel, read off at the free columns",
                    ));
                }
                Ok(lift)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims: Vec<usize> = cones.iter().map(|k| k.vertex).collect();
        // The kernel of the functor category, pointwise (module
        // documentation).
        let k = self.proven(dims, generators, Shape::Plain)?;
        let legs = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let iota = self.proven_map(k.clone(), phi.source.clone(), legs)?;
        Ok(Cone {
            vertex: k,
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
                    vertex: kernel.vertex.dims()[c],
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
            tau.source.clone(),
            kernel.vertex.clone(),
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
        // The free row of each basis vector (column) of each projection.
        let free = cones
            .iter()
            .map(|k| {
                let qt = single_leg(k)?.transpose();
                Ok((0..qt.rows()).map(|v| last_nonzero(qt.row(v))).collect())
            })
            .collect::<Result<Vec<Vec<usize>>>>()?;
        // `Q(s)` at the generators, the others by products when asked for
        // (`q` is epic).
        let generators = cat
            .generating_set()
            .iter()
            .map(|&f| {
                let (c, d) = (cat.dom(f) as usize, cat.cod(f) as usize);
                let onto = self
                    .field
                    .pre_compose(phi.range.map(f), single_leg(&cones[d])?)?;
                // `onto` kills the image of `φ_c`, so it factors through
                // `q_c`, whose columns are the canonical basis, the identity
                // at its free rows: the colift is `onto` at those rows.
                // Debug builds compare it with the checked colift.
                let mut entries = Vec::with_capacity(free[c].len() * onto.cols());
                for &j in &free[c] {
                    entries.extend_from_slice(onto.row(j));
                }
                let colift = self.field.matrix(free[c].len(), onto.cols(), entries)?;
                if cfg!(debug_assertions)
                    && colift
                        != self
                            .field
                            .cokernel_colift(&phi.components[c], &cones[c], &onto)?
                {
                    return Err(Error::UniversalPropertyFails(
                        "the map induced on a cokernel, read off at the free rows",
                    ));
                }
                Ok(colift)
            })
            .collect::<Result<Vec<_>>>()?;
        let dims: Vec<usize> = cones.iter().map(|k| k.vertex).collect();
        // The cokernel of the functor category, pointwise.
        let q = self.proven(dims, generators, Shape::Plain)?;
        let legs = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let projection = self.proven_map(phi.range.clone(), q.clone(), legs)?;
        Ok(Cone {
            vertex: q,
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
                    vertex: cokernel.vertex.dims()[c],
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
            cokernel.vertex.clone(),
            tau.range.clone(),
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
        self.proven_map(f.range.clone(), f.source.clone(), components)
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
        self.hom_dimension(a, b)
    }
    fn hom_structure_on_morphisms(&self, alpha: &RepMap, beta: &RepMap) -> Result<Matrix> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        // `H(a, b) → H(a', b')` for `alpha: a' → a`, `beta: b → b'`.
        let (a, b) = (&alpha.range, &beta.source);
        let (a2, b2) = (&alpha.source, &beta.range);
        let from = self.hom_basis(a, b)?;
        let to = self.hom_basis(a2, b2)?;
        self.transport(&from, (a, b), &to, (a2, b2), Some(alpha), Some(beta))
    }
    fn interpret_morphism(&self, f: &RepMap) -> Result<Matrix> {
        self.owns_map(f)?;
        let basis = self.hom_basis(&f.source, &f.range)?;
        self.coordinates(&basis, f)
    }
    fn interpret_as_morphism(
        &self,
        a: &Representation,
        b: &Representation,
        x: &Matrix,
    ) -> Result<RepMap> {
        self.owns(a)?;
        self.owns(b)?;
        let hom = self.hom_basis(a, b)?;
        if x.rows() != 1 || x.cols() != hom.basis.rows() {
            return Err(Error::NotADiagram);
        }
        if !self.field.is_well_defined_morphism(x) {
            return Err(Error::NotWellDefined(
                "interpretation of a morphism (an entry not below p)",
            ));
        }
        let flat = self.field.pre_compose(x, &hom.basis)?;
        self.unflatten(a, b, &hom.offsets, &flat)
    }
}

/// The lifts and colifts of [`crate::hom_structure::derived`], with each
/// hom-space's basis computed once: the same matrices `ν(α)` and `H(id,
/// β)` (or `H(β, id)`) go to the same lift of matrices, so the results are
/// those of the derivation.
impl HasLifts for Representations {
    /// `l` with `l ; beta = alpha`: the lift of `ν(alpha)` along `H(id_A,
    /// beta): H(A, B) → H(A, C)`, interpreted.
    fn lift(&self, alpha: &RepMap, beta: &RepMap) -> Result<Option<RepMap>> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        defined(self, [alpha, beta])?;
        if alpha.range != beta.range {
            return Err(Error::NotADiagram);
        }
        let (a, b, c) = (&alpha.source, &beta.source, &beta.range);
        let from = self.hom_basis(a, b)?;
        let to = self.hom_basis(a, c)?;
        let along = self.transport(&from, (a, b), &to, (a, c), None, Some(beta))?;
        let nu = self.coordinates(&to, alpha)?;
        self.field
            .lift(&nu, &along)?
            .map(|x| {
                let flat = self.field.pre_compose(&x, &from.basis)?;
                self.unflatten(a, b, &from.offsets, &flat)
            })
            .transpose()
    }
    /// `l` with `beta ; l = alpha`: the lift of `ν(alpha)` along `H(beta,
    /// id_C): H(B, C) → H(A, C)`, interpreted.
    fn colift(&self, alpha: &RepMap, beta: &RepMap) -> Result<Option<RepMap>> {
        self.owns_map(alpha)?;
        self.owns_map(beta)?;
        defined(self, [alpha, beta])?;
        if alpha.source != beta.source {
            return Err(Error::NotADiagram);
        }
        let (a, b, c) = (&beta.source, &beta.range, &alpha.range);
        let from = self.hom_basis(b, c)?;
        let to = self.hom_basis(a, c)?;
        let along = self.transport(&from, (b, c), &to, (a, c), Some(beta), None)?;
        let nu = self.coordinates(&to, alpha)?;
        self.field
            .lift(&nu, &along)?
            .map(|x| {
                let flat = self.field.pre_compose(&x, &from.basis)?;
                self.unflatten(b, c, &from.offsets, &flat)
            })
            .transpose()
    }
}

impl HasEnoughProjectives for Representations {
    /// `ε: ⊕_j P(c_j) → M` on greedy generators (module documentation).
    fn epimorphism_from_projective(&self, m: &Representation) -> Result<RepMap> {
        self.owns(m)?;
        let cat = &*self.category;
        let field = self.field.field();
        // The subrepresentation generated so far, in echelon form at each
        // object, closed under the generators' matrices.
        let mut spans: Vec<Span> = (0..self.objects()).map(|_| Span::new(field)).collect();
        let mut generators: Vec<(u32, usize)> = Vec::new();
        for c in 0..self.objects() as u32 {
            let n = m.dims()[c as usize];
            for t in 0..n {
                if spans[c as usize].contains_unit(n, t) {
                    continue;
                }
                let mut unit = vec![0u32; n];
                unit[t] = 1;
                spans[c as usize].insert(&unit);
                let mut new = vec![(c, unit)];
                while let Some((d, v)) = new.pop() {
                    for &s in cat.generators_leaving(d) {
                        let image = row_times(field, &v, m.map(s));
                        let e = cat.cod(s);
                        if spans[e as usize].insert(&image) {
                            new.push((e, image));
                        }
                    }
                }
                generators.push((c, t));
            }
        }
        // The rows `e_t · M(g)` for the generators `(c, t)` at each object
        // `c` and every `g` out of `c`, along the tree: `R(f ; s) = R(f) ·
        // M(s)`.
        let mut rows: Vec<Option<Matrix>> = vec![None; cat.morphism_count()];
        for c in 0..self.objects() as u32 {
            let ts: Vec<usize> = generators
                .iter()
                .filter(|&&(d, _)| d == c)
                .map(|&(_, t)| t)
                .collect();
            if ts.is_empty() {
                continue;
            }
            for &g in cat.leaving(c) {
                if self.trees.forward[g as usize] == ROOT {
                    let matrix = m.map(g);
                    let mut entries = Vec::with_capacity(ts.len() * matrix.cols());
                    for &t in &ts {
                        entries.extend_from_slice(matrix.row(t));
                    }
                    rows[g as usize] = Some(self.field.matrix(ts.len(), matrix.cols(), entries)?);
                }
            }
        }
        for &h in &self.trees.order {
            let (f, s) = self.trees.forward[h as usize];
            if let Some(parent) = &rows[f as usize] {
                rows[h as usize] = Some(self.field.pre_compose(parent, m.map(s))?);
            }
        }
        let objects: Vec<u32> = generators.iter().map(|&(c, _)| c).collect();
        let p = self.sum_of_objects(&objects, false)?;
        let components = (0..self.objects() as u32)
            .map(|d| {
                let n = m.dims()[d as usize];
                let mut entries = Vec::with_capacity(p.dims()[d as usize] * n);
                // The generators at each object are consecutive, by `t`.
                let mut index = 0;
                let mut last = u32::MAX;
                for &(c, _) in &generators {
                    if c != last {
                        index = 0;
                        last = c;
                    }
                    for g in self.hom(c, d) {
                        let r = rows[g as usize].as_ref().expect("computed above");
                        entries.extend_from_slice(r.row(index));
                    }
                    index += 1;
                }
                self.field.matrix(p.dims()[d as usize], n, entries)
            })
            .collect::<Result<Vec<_>>>()?;
        // Natural by Yoneda: `g ↦ v_j · M(g)` sends `g ; f` to `v_j M(g)
        // M(f)`.
        let epsilon = self.proven_map(p, m.clone(), components)?;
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
        let cat = &*self.category;
        let objects = self.objects();
        // The columns of `η_d` so far: `columns[d][r]` is row `r`.
        let mut columns: Vec<Vec<Vec<u32>>> = (0..objects)
            .map(|d| vec![Vec::new(); m.dims()[d]])
            .collect();
        let mut width = vec![0usize; objects];
        let mut functionals: Vec<u32> = Vec::new();
        // Objects before `first` have a zero kernel, and keep it.
        let mut first = 0;
        loop {
            let mut found = None;
            while first < objects {
                let n = m.dims()[first];
                if n > 0 {
                    let eta = f.matrix(n, width[first], columns[first].concat())?;
                    let kernel = f.kernel(&eta)?;
                    let iota = single_leg(&kernel)?;
                    if iota.rows() > 0 {
                        let t = iota
                            .row(0)
                            .iter()
                            .position(|&x| x != 0)
                            .expect("a basis vector is nonzero");
                        found = Some((first as u32, t));
                        break;
                    }
                }
                first += 1;
            }
            let Some((c, t)) = found else { break };
            functionals.push(c);
            // Column `g ∈ Hom(d, c)` of `η_d`: `M(g) · e_t`, along the tree
            // of the morphisms into `c` (`M(s ; g) e_t = M(s) · M(g) e_t`).
            let mut images: Vec<Option<Vec<u32>>> = vec![None; cat.morphism_count()];
            for &g in cat.arriving(c) {
                if self.trees.backward[g as usize] == ROOT {
                    let matrix = m.map(g);
                    images[g as usize] =
                        Some((0..matrix.rows()).map(|r| matrix.entry(r, t)).collect());
                }
            }
            for &h in &self.trees.backward_order {
                let (s, g) = self.trees.backward[h as usize];
                if let Some(image) = &images[g as usize] {
                    images[h as usize] = Some(times_column(f.field(), m.map(s), image));
                }
            }
            for (d, rows) in columns.iter_mut().enumerate() {
                let homs = self.hom(d as u32, c);
                for (r, row) in rows.iter_mut().enumerate() {
                    row.extend(
                        homs.iter()
                            .map(|&g| images[g as usize].as_ref().expect("computed above")[r]),
                    );
                }
                width[d] += homs.len();
            }
        }
        let i = self.sum_of_objects(&functionals, true)?;
        let components = (0..objects)
            .map(|d| f.matrix(m.dims()[d], width[d], columns[d].concat()))
            .collect::<Result<Vec<_>>>()?;
        // Natural (module documentation).
        self.proven_map(m.clone(), i, components)
    }
    fn injective_colift(&self, alpha: &RepMap, mono: &RepMap) -> Result<RepMap> {
        self.colift(alpha, mono)?.ok_or(Error::NoLift)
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
        for &d in m.dims() {
            start.push(at);
            at += d;
        }
        let blocks = cat
            .generating_set()
            .iter()
            .map(|&s| {
                let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
                let n = m.dims()[d];
                let mut entries = vec![0u32; total * n];
                for i in 0..m.dims()[c] {
                    entries[(start[c] + i) * n..(start[c] + i + 1) * n]
                        .copy_from_slice(m.map(s).row(i));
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
        for &d in m.dims() {
            start.push(at);
            at += d;
        }
        let blocks = cat
            .generating_set()
            .iter()
            .map(|&s| {
                let (c, d) = (cat.dom(s) as usize, cat.cod(s) as usize);
                let n = m.dims()[c];
                let mut entries = vec![0u32; n * total];
                for i in 0..n {
                    entries[i * total + start[c] + i] = 1;
                    for j in 0..m.dims()[d] {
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
