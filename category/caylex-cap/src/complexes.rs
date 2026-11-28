//! Bounded chain complexes over an abelian category (CAP's
//! `ComplexesCategoriesForCAP` and the homology functor, from my knowledge
//! of it): the category of complexes in a window of degrees, its additive
//! and abelian structure (computed degreewise), the homology functors, the
//! connecting morphism of a short exact sequence, and the long exact
//! sequence of homology; and, in [`windows`] and [`homotopy`], moving
//! complexes between windows (zero padding, restriction, shifts), the
//! truncations, the mapping cone with its triangle, and chain homotopies.
//!
//! **Complexes.** Homological grading: a complex in the window `[lowest,
//! lowest + length)` is a family of objects `C_k` with differentials `d_k:
//! C_k → C_{k−1}` such that `d_{k+1} ; d_k = 0` (diagrammatic order), the
//! objects outside the window zero. [`ChainComplexes`] is the full
//! subcategory of the complexes concentrated in the window. A chain map `f:
//! C → D` is a family `f_k: C_k → D_k` with `d_k ; f_{k−1} = f_k ; d'_k`;
//! where `k − 1` or `k` is outside the window, both sides are maps from or
//! into a zero object, so only the inner degrees are checked. The degrees
//! of a window are `i64`s ([`ChainComplexes::new`] refuses a window past
//! `i64::MAX`).
//!
//! **Values and their category.** A complex records the category and the
//! window it was built in; it is checked when built
//! ([`ChainComplexes::complex`]), or built by one of the constructions
//! below, whose checks hold by proof. A chain map is checked when built
//! ([`ChainComplexes::chain_map`]) between two complexes of one window, or
//! built by a construction. Every operation refuses a complex or a chain
//! map of another category or window ([`Error::CategoryMismatch`]): an
//! equal category (compared first by pointer, as the complexes of one
//! window share it) and the same lowest degree and length. So the source
//! and range of a new chain map, being complexes of the window, are not
//! checked again: only its components are. Equality of complexes compares
//! the window, the objects, and the differentials with
//! [`Category::is_equal_for_morphisms`] (the morphisms of `C` have no
//! `PartialEq`).
//!
//! **Abelian structure, degreewise.** Sums, negatives, zero maps, the zero
//! complex and direct sums are degreewise (the differential of `C ⊕ D` is
//! `d ⊕ d'`). The kernel of `f: C → D` has `K_k = ker f_k`, `ι_k: K_k →
//! C_k`, and the differential induced on kernels: `ι_k ; d_k` factors
//! through `ι_{k−1}`, as `ι_k ; d_k ; f_{k−1} = ι_k ; f_k ; d'_k = 0`, so
//! `d^K_k` is the kernel lift, with `d^K_k ; ι_{k−1} = ι_k ; d_k`. Then
//! `d^K ; d^K = 0` (followed by the monomorphism `ι`, it is `ι ; d ; d =
//! 0`), and `ι` is a chain map. It is a kernel in complexes: a chain map
//! `τ: T → C` with `τ ; f = 0` factors degreewise as `τ_k = u_k ; ι_k`,
//! uniquely; and `u` is a chain map, as `d^T_k ; u_{k−1}` and `u_k ;
//! d^K_k`, followed by the monomorphism `ι_{k−1}`, are both `d^T_k ;
//! τ_{k−1} = τ_k ; d_k`. Dually for cokernels: `d^Q_k` is the colift of
//! `d'_k ; q_{k−1}` through `q_k` (`f_k ; d'_k ; q_{k−1} = d_k ; f_{k−1} ;
//! q_{k−1} = 0`), and the factorizations are chain maps as `q` is an
//! epimorphism.
//!
//! **Constructions whose checks hold by proof.** The zero complex, zero
//! maps, sums, negatives and composites of chain maps, and the complexes
//! and chain maps of direct sums, kernels and cokernels are complexes and
//! chain maps by the proofs at each of them (here and at the functions).
//! Release builds skip their checks; debug builds run them as
//! [`ChainComplexes::complex`] and [`ChainComplexes::chain_map`] do, the
//! source and range included, and return their errors (README, rule 5;
//! `docs/optimization-2026-11-27.md` §2.2). Two constructions are not
//! checked in either build, as in fa69d4b: identities, and the listed chain
//! maps of [`FiniteHomSets::morphisms`], whose components are listed
//! morphisms and pass the very test that defines a chain map. The universal
//! morphisms (kernel lift, cokernel colift, into and from a direct sum)
//! take a cone given back by the caller, so their results are checked
//! chain maps.
//!
//! **Homology.** `H_k(C) = ker d_k / im d_{k+1}`, as
//! [`crate::additive::derived::homology`] computes it: the cycles `ι: Z_k
//! → C_k` (the kernel of `d_k`), the boundaries `b: C_{k+1} → Z_k` (the
//! kernel lift of `d_{k+1}`, with `b ; ι = d_{k+1}`), and the cokernel `q:
//! Z_k → H_k` of `b`. That function first checks that `d_{k+1} ; d_k = 0`,
//! which holds in a complex of the window (and at the ends, where one map
//! is zero); release builds take the same three steps without the check,
//! debug builds call it. For a chain map `f: C → D`, `H_k(f)` is induced
//! in two steps: `ι ; f_k` lifts into the cycles `Z_k(D)` (it is killed by
//! `d'_k`, as `ι ; f_k ; d'_k = ι ; d_k ; f_{k−1} = 0`), to `z: Z_k(C) →
//! Z_k(D)` with `z ; ι' = ι ; f_k`; and `z ; q'` colifts through `q` (it
//! kills the boundaries: `b ; z = f_{k+1} ; b'`, as both followed by the
//! monomorphism `ι'` are `d_{k+1} ; f_k = f_{k+1} ; d'_{k+1}`, and `b' ;
//! q' = 0`).
//!
//! **The connecting morphism** of a short exact sequence `0 → A –f→ B –g→ C
//! → 0` of complexes (exact in each degree), `δ_k: H_k(C) → H_{k−1}(A)`, by
//! the snake lemma's recipe: with `ι: Z_k(C) → C_k` the cycles,
//!
//! 1. lift `ι` along the epimorphism `g_k`: `u: Z_k(C) → B_k`, `u ; g_k =
//!    ι`;
//! 2. `u ; d^B_k` is killed by `g_{k−1}` (`u ; d^B_k ; g_{k−1} = u ; g_k ;
//!    d^C_k = ι ; d^C_k = 0`), so it lifts along `f_{k−1}`, which is a
//!    kernel of `g_{k−1}` (a monomorphism, and the sequence is exact at
//!    `B_{k−1}`): `w: Z_k(C) → A_{k−1}`, `w ; f_{k−1} = u ; d^B_k`, unique;
//! 3. `w` is a cycle (`w ; d^A_{k−1} ; f_{k−2} = w ; f_{k−1} ; d^B_{k−1} =
//!    u ; d^B_k ; d^B_{k−1} = 0` and `f_{k−2}` is monic; at the lowest
//!    degree every map is a cycle), so it lifts into `Z_{k−1}(A)`: `w'`,
//!    with `w' ; ι_A = w`;
//! 4. `w' ; q_A: Z_k(C) → H_{k−1}(A)` kills the boundaries `b: C_{k+1} →
//!    Z_k(C)`, and colifts through `Z_k(C) → H_k(C)`.
//!
//! *Step 4 (proof).* As `b ; u ; g_k = b ; ι = d^C_{k+1}` and `g_{k+1} ;
//! d^C_{k+1} = d^B_{k+1} ; g_k`, the map `g_{k+1} ; b ; u − d^B_{k+1}:
//! B_{k+1} → B_k` is killed by `g_k`, so it is `v ; f_k` for some `v:
//! B_{k+1} → A_k` (`f_k` is a kernel of `g_k`). Followed by `d^B_k`, it gives `g_{k+1} ; b ; u ; d^B_k = v ; f_k ;
//! d^B_k = v ; d^A_k ; f_{k−1}`, so `g_{k+1} ; b ; w = v ; d^A_k`
//! (`f_{k−1}` is monic), and `g_{k+1} ; b ; w' = v ; b_A` (both followed by
//! `ι_A`), with `b_A: A_k → Z_{k−1}(A)` the boundaries of `A`. Then
//! `g_{k+1} ; b ; w' ; q_A = v ; b_A ; q_A = 0`, and `g_{k+1}` is an
//! epimorphism. (At the highest degree `b` is zero.) The colift checks
//! this again and reports [`Error::NotACone`] if it failed.
//!
//! *The choice of `u` (proof).* Two lifts `u`, `ũ` differ by `u − ũ = v ;
//! f_k` for some `v: Z_k(C) → A_k` (as `(u − ũ) ; g_k = 0`), so their maps
//! of step 2 have `(w − w̃) ; f_{k−1} = v ; f_k ; d^B_k = v ; d^A_k ;
//! f_{k−1}`, that is `w − w̃ = v ; d^A_k`, and those of step 3 `w' − w̃' = v
//! ; b_A`, which `q_A` kills: both choices give the same map `Z_k(C) →
//! H_{k−1}(A)`, hence the same colift. (The map does depend on the kernels
//! and cokernels chosen for the cycles and the homology: it is a morphism
//! between the computed homology objects.)
//!
//! Step 1 needs a lift along an epimorphism, which exists when `Z_k(C)` is
//! projective (every object of [`crate::MatrixCategory`] is, as vector
//! spaces split). When there is none, `δ_k` is computed through the
//! pullback instead (below). The lift of step 2 exists by exactness; if
//! [`HasLifts::lift`] finds none, it is wrong
//! ([`Error::UniversalPropertyFails`]).
//!
//! *Through the pullback (proof).* Let `P` be the pullback of `ι: Z_k(C) →
//! C_k` and `g_k`, computed as the kernel of `[ι, −g_k]: Z_k(C) ⊕ B_k →
//! C_k`, with legs `p_Z` and `p_B` (`p_Z ; ι = p_B ; g_k`). Steps 2 and 3
//! with `u = p_B` give `w': P → Z_{k−1}(A)` (`p_B ; d^B_k` is killed by
//! `g_{k−1}`, as `p_B ; g_k = p_Z ; ι` is a cycle), and `t = w' ; q_A: P →
//! H_{k−1}(A)`. The map `e = p_Z ; q_C: P → H_k(C)` is an epimorphism (a
//! pullback of the epimorphism `g_k`, followed by one), so a cokernel of its
//! kernel, and `δ_k` is the colift of `t` along `e` ([`HasLifts::colift`]),
//! provided `t` kills the kernel of `e`. That holds by an element chase,
//! valid in any abelian category (Freyd–Mitchell embedding: the diagram
//! lies in a small abelian subcategory, embedded exactly and faithfully in
//! modules): if `(z, b) ∈ P` has `e(z, b) = 0`, then `z = d c'` for some
//! `c' ∈ C_{k+1}`, `c' = g b'` (`g_{k+1}` is onto), and `g(b − d b') = z −
//! d g b' = 0`, so `b − d b' = f a''` with `a'' ∈ A_k`; then `d b = d f a''
//! = f d a''`, so `w'(z, b) = d a''` is a boundary and `t(z, b) = 0`. The
//! result is the same map as through a lift `u` when there is one: `s =
//! ⟨id, u⟩: Z_k(C) → P` has `s ; p_Z = id` and `s ; p_B = u`, so `q_C ; δ_k
//! = s ; e ; δ_k = s ; t` is the map the lift gives, and both are colifts of
//! it along the epimorphism `q_C`. So `δ_k` needs no projective object,
//! only kernels, direct sums and colifts along epimorphisms.
//!
//! **The long exact sequence.** [`ChainComplexes::long_exact_sequence`]
//! lists `… → H_k(A) → H_k(B) → H_k(C) –δ→ H_{k−1}(A) → …` from the highest
//! degree down, each homology computed once.
//! [`ChainComplexes::check_long_exact_sequence`] checks it exact at every
//! inner term ([`crate::additive::derived::is_exact`]) and at both ends:
//! outside the window the complexes are zero, so `H_{top+1}(C) = 0` and
//! `H_{lowest−1}(A) = 0`, and the sequence is `0 → H_top(A) → …` and `… →
//! H_lowest(C) → 0`.
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
    derived,
};
use crate::category::{Category, FiniteHomSets, same};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::limits::{Cone, ConeOf, IsomorphismTests, single_leg};
use crate::structure::HasLifts;
use std::fmt;
use std::sync::Arc;

pub mod homotopy;
pub mod windows;

/// The category of chain complexes over `C` in the window of degrees
/// `[lowest, lowest + length)`.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainComplexes<C> {
    category: Arc<C>,
    lowest: i64,
    length: usize,
}

/// A chain complex of a window: `objects[k]` in degree `lowest + k`,
/// `differentials[k]: objects[k + 1] → objects[k]`, with the category and
/// the lowest degree of its window (see the module documentation).
#[derive(Clone)]
pub struct ChainComplex<C: Category> {
    category: Arc<C>,
    lowest: i64,
    objects: Vec<C::Object>,
    differentials: Vec<C::Morphism>,
}

impl<C: Category> ChainComplex<C> {
    /// The object of window position `k` (degree `lowest + k`), or `None`
    /// past the window.
    pub fn object(&self, k: usize) -> Option<&C::Object> {
        self.objects.get(k)
    }
    /// The objects, one per degree of the window, the lowest first.
    pub fn objects(&self) -> &[C::Object] {
        &self.objects
    }
    /// `differentials[k]: objects[k + 1] → objects[k]` (the differential
    /// out of degree `lowest + k + 1`).
    pub fn differentials(&self) -> &[C::Morphism] {
        &self.differentials
    }
    /// The lowest degree of the window the complex belongs to.
    pub fn lowest_degree(&self) -> i64 {
        self.lowest
    }
}

impl<C: Category> fmt::Debug for ChainComplex<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChainComplex")
            .field("lowest", &self.lowest)
            .field("objects", &self.objects)
            .field("differentials", &self.differentials)
            .finish()
    }
}

/// The same window (lowest degree, length, equal category), objects and
/// differentials.
impl<C: Category + PartialEq> PartialEq for ChainComplex<C> {
    fn eq(&self, other: &Self) -> bool {
        self.lowest == other.lowest
            && self.objects == other.objects
            && same(&self.category, &other.category)
            && self.differentials.len() == other.differentials.len()
            && self
                .differentials
                .iter()
                .zip(&other.differentials)
                .all(|(d, e)| self.category.is_equal_for_morphisms(d, e))
    }
}

/// A chain map: `components[k]: source.objects[k] → range.objects[k]`,
/// between two complexes of one window.
#[derive(Clone)]
pub struct ChainMap<C: Category> {
    source: ChainComplex<C>,
    range: ChainComplex<C>,
    components: Vec<C::Morphism>,
}

impl<C: Category> ChainMap<C> {
    pub fn source(&self) -> &ChainComplex<C> {
        &self.source
    }
    pub fn range(&self) -> &ChainComplex<C> {
        &self.range
    }
    /// One component per degree of the window, the lowest first.
    pub fn components(&self) -> &[C::Morphism] {
        &self.components
    }
}

impl<C: Category> fmt::Debug for ChainMap<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChainMap")
            .field("source", &self.source)
            .field("range", &self.range)
            .field("components", &self.components)
            .finish()
    }
}

/// [`Error::OutOfRange`] for an empty window, or one whose highest degree
/// `lowest + length − 1` is past `i64::MAX`.
fn check_window(lowest: i64, length: usize) -> Result<()> {
    if length == 0 {
        return Err(Error::OutOfRange {
            what: "length of a window of degrees",
            index: 0,
        });
    }
    let highest = i64::try_from(length - 1)
        .ok()
        .and_then(|l| lowest.checked_add(l));
    if highest.is_none() {
        return Err(Error::OutOfRange {
            what: "length of a window of degrees (its highest degree is past i64::MAX)",
            index: length,
        });
    }
    Ok(())
}

impl<C: PreAdditive + Clone + PartialEq> ChainComplexes<C> {
    /// Complexes over `category` in degrees `lowest .. lowest + length`
    /// ([`Error::OutOfRange`] for an empty window, or one whose highest
    /// degree `lowest + length − 1` is past `i64::MAX`).
    pub fn new(category: C, lowest: i64, length: usize) -> Result<Self> {
        check_window(lowest, length)?;
        Ok(Self {
            category: Arc::new(category),
            lowest,
            length,
        })
    }
    pub fn category(&self) -> &C {
        &self.category
    }
    pub fn lowest_degree(&self) -> i64 {
        self.lowest
    }
    pub fn length(&self) -> usize {
        self.length
    }
    /// The window position of a degree ([`Error::OutOfRange`] outside: the
    /// index is how far below the lowest degree it is, or its position,
    /// the length or more).
    fn position(&self, degree: i64) -> Result<usize> {
        let offset = i128::from(degree) - i128::from(self.lowest);
        let index = usize::try_from(offset.unsigned_abs()).unwrap_or(usize::MAX);
        if offset < 0 {
            return Err(Error::OutOfRange {
                what: "degree below the window (index: the lowest degree minus the degree)",
                index,
            });
        }
        if index >= self.length {
            return Err(Error::OutOfRange {
                what: "degree past the window (index: the degree minus the lowest degree)",
                index,
            });
        }
        Ok(index)
    }
    /// [`Error::CategoryMismatch`] unless `x` is a complex of this window
    /// and category.
    fn admit(&self, x: &ChainComplex<C>) -> Result<()> {
        if x.lowest == self.lowest
            && x.objects.len() == self.length
            && same(&x.category, &self.category)
        {
            Ok(())
        } else {
            Err(Error::CategoryMismatch)
        }
    }
    /// [`Self::admit`] for the source and range of a chain map.
    fn admit_map(&self, f: &ChainMap<C>) -> Result<()> {
        self.admit(&f.source)?;
        self.admit(&f.range)
    }

    /// The complex with these objects (one per degree of the window) and
    /// differentials (`differentials[k]: objects[k + 1] → objects[k]`),
    /// checked: [`Error::WrongLength`] for a wrong number of objects or
    /// differentials, [`Error::NotWellDefined`] for an object or a
    /// differential that is not well defined, [`Error::NotADiagram`] for a
    /// differential with the wrong ends, [`Error::NotWellDefined`] unless
    /// `d ; d = 0`.
    pub fn complex(
        &self,
        objects: Vec<C::Object>,
        differentials: Vec<C::Morphism>,
    ) -> Result<ChainComplex<C>> {
        let complex = self.assemble(objects, differentials);
        self.check_complex(&complex)?;
        Ok(complex)
    }
    fn assemble(
        &self,
        objects: Vec<C::Object>,
        differentials: Vec<C::Morphism>,
    ) -> ChainComplex<C> {
        ChainComplex {
            category: Arc::clone(&self.category),
            lowest: self.lowest,
            objects,
            differentials,
        }
    }
    /// A complex built by a construction whose checks hold by proof (stated
    /// at each call); debug builds check it as [`Self::complex`] does.
    fn proven_complex(
        &self,
        objects: Vec<C::Object>,
        differentials: Vec<C::Morphism>,
    ) -> Result<ChainComplex<C>> {
        let complex = self.assemble(objects, differentials);
        if cfg!(debug_assertions) {
            self.check_complex(&complex)?;
        }
        Ok(complex)
    }
    fn check_complex(&self, x: &ChainComplex<C>) -> Result<()> {
        let c = &*self.category;
        if x.objects.len() != self.length {
            return Err(Error::WrongLength {
                what: "objects of a complex (one per degree of the window)",
                expected: self.length,
                actual: x.objects.len(),
            });
        }
        if x.differentials.len() != self.length - 1 {
            return Err(Error::WrongLength {
                what: "differentials of a complex (one fewer than the degrees)",
                expected: self.length - 1,
                actual: x.differentials.len(),
            });
        }
        if x.objects.iter().any(|a| !c.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined("object of a complex"));
        }
        for (k, d) in x.differentials.iter().enumerate() {
            if !c.is_well_defined_morphism(d) {
                return Err(Error::NotWellDefined("differential of a complex"));
            }
            if c.source(d) != x.objects[k + 1] || c.range(d) != x.objects[k] {
                return Err(Error::NotADiagram);
            }
        }
        for pair in x.differentials.windows(2) {
            // `pair[1]: C_{k+2} → C_{k+1}`, then `pair[0]: C_{k+1} → C_k`.
            if !c.is_zero_for_morphisms(&c.pre_compose(&pair[1], &pair[0])?)? {
                return Err(Error::NotWellDefined("complex (d ; d ≠ 0)"));
            }
        }
        Ok(())
    }
    /// The chain map with these components between two complexes of the
    /// window, checked: [`Error::CategoryMismatch`] for a complex of
    /// another window or category, [`Error::WrongLength`] unless there is
    /// one component per degree, [`Error::NotWellDefined`] for a component
    /// that is not well defined, [`Error::NotADiagram`] for one with the
    /// wrong ends, and [`Error::NotWellDefined`] unless the components
    /// commute with the differentials. The complexes themselves are not
    /// checked again (see the module documentation).
    pub fn chain_map(
        &self,
        source: &ChainComplex<C>,
        range: &ChainComplex<C>,
        components: Vec<C::Morphism>,
    ) -> Result<ChainMap<C>> {
        self.admit(source)?;
        self.admit(range)?;
        let f = ChainMap {
            source: source.clone(),
            range: range.clone(),
            components,
        };
        self.check_components(&f)?;
        Ok(f)
    }
    fn check_components(&self, f: &ChainMap<C>) -> Result<()> {
        let c = &*self.category;
        if f.components.len() != self.length {
            return Err(Error::WrongLength {
                what: "components of a chain map",
                expected: self.length,
                actual: f.components.len(),
            });
        }
        for (k, m) in f.components.iter().enumerate() {
            if !c.is_well_defined_morphism(m) {
                return Err(Error::NotWellDefined("component of a chain map"));
            }
            if c.source(m) != f.source.objects[k] || c.range(m) != f.range.objects[k] {
                return Err(Error::NotADiagram);
            }
        }
        for k in 0..self.length - 1 {
            // `d_{k+1} ; f_k = f_{k+1} ; d'_{k+1}` as maps `C_{k+1} → D_k`.
            let left = c.pre_compose(&f.source.differentials[k], &f.components[k])?;
            let right = c.pre_compose(&f.components[k + 1], &f.range.differentials[k])?;
            if !c.is_equal_for_morphisms(&left, &right) {
                return Err(Error::NotWellDefined(
                    "chain map (it does not commute with the differentials)",
                ));
            }
        }
        Ok(())
    }
    /// Everything about a chain map of the window: its source, its range,
    /// and its components.
    fn check_map(&self, f: &ChainMap<C>) -> Result<()> {
        self.check_complex(&f.source)?;
        self.check_complex(&f.range)?;
        self.check_components(f)
    }
    /// A chain map built degreewise between complexes of the window, whose
    /// checks hold by proof (stated at each call); debug builds check it
    /// all, the complexes included.
    fn proven_map(
        &self,
        source: ChainComplex<C>,
        range: ChainComplex<C>,
        components: Vec<C::Morphism>,
    ) -> Result<ChainMap<C>> {
        let f = ChainMap {
            source,
            range,
            components,
        };
        if cfg!(debug_assertions) {
            self.admit_map(&f)?;
            self.check_map(&f)?;
        }
        Ok(f)
    }
}

impl<C: PreAdditive + Clone + PartialEq> Category for ChainComplexes<C> {
    type Object = ChainComplex<C>;
    type Morphism = ChainMap<C>;
    fn source(&self, f: &ChainMap<C>) -> ChainComplex<C> {
        f.source.clone()
    }
    fn range(&self, f: &ChainMap<C>) -> ChainComplex<C> {
        f.range.clone()
    }
    fn identity_morphism(&self, a: &ChainComplex<C>) -> ChainMap<C> {
        ChainMap {
            source: a.clone(),
            range: a.clone(),
            components: a
                .objects
                .iter()
                .map(|o| self.category.identity_morphism(o))
                .collect(),
        }
    }
    /// Degreewise; a chain map, as `d ; f ; g = f ; d' ; g = f ; g ; d''`
    /// ([`Error::CategoryMismatch`] for a map of another window or
    /// category, then [`Error::NotComposable`]).
    fn pre_compose(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        let components = f
            .components
            .iter()
            .zip(&g.components)
            .map(|(a, b)| self.category.pre_compose(a, b))
            .collect::<Result<Vec<_>>>()?;
        self.proven_map(f.source.clone(), g.range.clone(), components)
    }
    /// The same components, source and range. The components are compared
    /// first: listed maps of one hom-set share their ends, so the
    /// comparison usually ends there (the order does not change the
    /// result, a conjunction of comparisons).
    fn is_equal_for_morphisms(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> bool {
        f.components.len() == g.components.len()
            && f.components
                .iter()
                .zip(&g.components)
                .all(|(a, b)| self.category.is_equal_for_morphisms(a, b))
            && f.source == g.source
            && f.range == g.range
    }
    /// A complex of this window and category, checked in full as
    /// [`ChainComplexes::complex`] checks it.
    fn is_well_defined_object(&self, a: &ChainComplex<C>) -> bool {
        self.admit(a).is_ok() && self.check_complex(a).is_ok()
    }
    /// A chain map between complexes of this window and category whose
    /// components are well defined, have the right ends and commute with
    /// the differentials, as [`ChainComplexes::chain_map`] checks it. The
    /// source and range are objects of the category, checked when built
    /// (as [`Copresheaves`](crate::Copresheaves) does with its `C`-sets);
    /// [`Category::is_well_defined_object`] checks them again.
    fn is_well_defined_morphism(&self, f: &ChainMap<C>) -> bool {
        self.admit_map(f).is_ok() && self.check_components(f).is_ok()
    }
}

/// Where the search of [`FiniteHomSets::morphisms`] stands at one window
/// position.
enum Cursor {
    /// At position 0, every listed component, from this one on.
    Every(usize),
    /// The components found to follow the previous one, from this one on.
    Known(usize),
    /// A scan of the listed components, from this one on, with those found
    /// so far to follow the previous one.
    Scan(usize, Vec<usize>),
}

/// The value in `slot`, computed on first use.
fn cached<M>(slot: &mut Option<M>, compute: impl FnOnce() -> Result<M>) -> Result<&M> {
    let value = match slot.take() {
        Some(value) => value,
        None => compute()?,
    };
    Ok(slot.insert(value))
}

impl<C: FiniteHomSets + PreAdditive + Clone + PartialEq> FiniteHomSets for ChainComplexes<C> {
    /// The families of listed components that commute with the
    /// differentials, the lowest degree slowest; [`Error::LimitExceeded`] if
    /// a hom-set or the families are more than `limit`,
    /// [`Error::CategoryMismatch`] for a complex of another window or
    /// category.
    ///
    /// A depth-first search over the positions, on an explicit stack (so a
    /// long window does not overflow the call stack). The family is extended
    /// at position `k ≥ 1` by the listed `f_k` with `d_k ; f_{k−1} = f_k ;
    /// d'_k`. Both sides are computed once for each listed morphism (when
    /// first needed), and the components found to follow `f_{k−1}` are
    /// recorded on the first scan for it and read back later. A scan runs
    /// in listing order, descending at each match as the search without
    /// records does; so the families come out in the same order, and the
    /// operations of the category are those of that search, less the
    /// repeated ones (the same composites of the same morphisms, and the
    /// comparisons of a scan already made).
    fn morphisms(
        &self,
        a: &ChainComplex<C>,
        b: &ChainComplex<C>,
        limit: usize,
    ) -> Result<Vec<ChainMap<C>>> {
        self.admit(a)?;
        self.admit(b)?;
        let c = &*self.category;
        let homs = a
            .objects
            .iter()
            .zip(&b.objects)
            .map(|(x, y)| c.morphisms(x, y, limit))
            .collect::<Result<Vec<_>>>()?;
        let n = homs.len();
        let slots = |hom: &Vec<C::Morphism>| vec![None; hom.len()];
        // `before[k][i] = d_{k+1} ; homs[k][i]`, `after[k][j] = homs[k][j]
        // ; d'_k` (for `k ≥ 1`), and `follows[k][i]` the positions `j` in
        // `homs[k + 1]` with `after[k + 1][j] = before[k][i]`.
        let mut before: Vec<Vec<Option<C::Morphism>>> = homs[..n - 1].iter().map(slots).collect();
        let mut after: Vec<Vec<Option<C::Morphism>>> = homs.iter().map(slots).collect();
        let mut follows: Vec<Vec<Option<Vec<usize>>>> = homs[..n - 1]
            .iter()
            .map(|hom| vec![None; hom.len()])
            .collect();
        let mut out = Vec::new();
        // `chosen[k]`: the position in `homs[k]` of the component chosen at
        // position `k`; one cursor per position from `0` to `chosen.len()`.
        let mut chosen: Vec<usize> = Vec::with_capacity(n);
        let mut stack = vec![Cursor::Every(0)];
        while let Some(k) = stack.len().checked_sub(1) {
            let next = match &mut stack[k] {
                Cursor::Every(at) => {
                    let j = *at;
                    *at += 1;
                    (j < homs[0].len()).then_some(j)
                }
                Cursor::Known(at) => {
                    let listed = follows[k - 1][chosen[k - 1]].as_deref().unwrap_or(&[]);
                    let j = listed.get(*at).copied();
                    *at += 1;
                    j
                }
                Cursor::Scan(at, found) => {
                    let i = chosen[k - 1];
                    let mut hit = None;
                    while *at < homs[k].len() {
                        let j = *at;
                        *at += 1;
                        // `d_k ; f_{k−1} = f_k ; d'_k` (window positions).
                        let left = cached(&mut before[k - 1][i], || {
                            c.pre_compose(&a.differentials[k - 1], &homs[k - 1][i])
                        })?;
                        let right = cached(&mut after[k][j], || {
                            c.pre_compose(&homs[k][j], &b.differentials[k - 1])
                        })?;
                        if c.is_equal_for_morphisms(left, right) {
                            found.push(j);
                            hit = Some(j);
                            break;
                        }
                    }
                    if hit.is_none() {
                        follows[k - 1][i] = Some(std::mem::take(found));
                    }
                    hit
                }
            };
            match next {
                None => {
                    stack.pop();
                    chosen.pop();
                }
                Some(j) if k + 1 == n => {
                    if out.len() == limit {
                        return Err(Error::LimitExceeded { limit });
                    }
                    let components = chosen
                        .iter()
                        .chain(std::iter::once(&j))
                        .zip(&homs)
                        .map(|(&i, hom)| hom[i].clone())
                        .collect();
                    // Listed components that commute with the differentials.
                    out.push(ChainMap {
                        source: a.clone(),
                        range: b.clone(),
                        components,
                    });
                }
                Some(j) => {
                    chosen.push(j);
                    stack.push(if follows[k][j].is_some() {
                        Cursor::Known(0)
                    } else {
                        Cursor::Scan(0, Vec::new())
                    });
                }
            }
        }
        Ok(out)
    }
}

impl<C: PreAdditive + Clone + PartialEq> PreAdditive for ChainComplexes<C> {
    /// Degreewise; a chain map, as `d ; 0 = 0 = 0 ; d'`.
    fn zero_morphism(&self, a: &ChainComplex<C>, b: &ChainComplex<C>) -> Result<ChainMap<C>> {
        self.admit(a)?;
        self.admit(b)?;
        let components = a
            .objects
            .iter()
            .zip(&b.objects)
            .map(|(x, y)| self.category.zero_morphism(x, y))
            .collect::<Result<Vec<_>>>()?;
        self.proven_map(a.clone(), b.clone(), components)
    }
    /// Degreewise; a chain map, as composition is bilinear: `d ; (f + g) =
    /// d ; f + d ; g = f ; d' + g ; d' = (f + g) ; d'`.
    fn addition_for_morphisms(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        if f.source != g.source || f.range != g.range {
            return Err(Error::NotParallel);
        }
        let components = f
            .components
            .iter()
            .zip(&g.components)
            .map(|(a, b)| self.category.addition_for_morphisms(a, b))
            .collect::<Result<Vec<_>>>()?;
        self.proven_map(f.source.clone(), f.range.clone(), components)
    }
    /// Degreewise; a chain map by bilinearity, as for the sum.
    fn additive_inverse_for_morphisms(&self, f: &ChainMap<C>) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        let components = f
            .components
            .iter()
            .map(|a| self.category.additive_inverse_for_morphisms(a))
            .collect::<Result<Vec<_>>>()?;
        self.proven_map(f.source.clone(), f.range.clone(), components)
    }
}

impl<C: PreAdditive + HasZeroObject + Clone + PartialEq> HasZeroObject for ChainComplexes<C> {
    /// The zero object in each degree, with zero differentials (`0 ; 0 =
    /// 0`).
    fn zero_object(&self) -> Result<ChainComplex<C>> {
        let z = self.category.zero_object()?;
        let d = self.category.zero_morphism(&z, &z)?;
        self.proven_complex(vec![z; self.length], vec![d; self.length - 1])
    }
    fn universal_morphism_into_zero_object(&self, a: &ChainComplex<C>) -> Result<ChainMap<C>> {
        let z = self.zero_object()?;
        self.zero_morphism(a, &z)
    }
    fn universal_morphism_from_zero_object(&self, a: &ChainComplex<C>) -> Result<ChainMap<C>> {
        let z = self.zero_object()?;
        self.zero_morphism(&z, a)
    }
}

/// Degreewise direct sums, the differential `d ⊕ d'`: `D_k = ⊕_i d^i_k`, the
/// morphism with `D_k ; π_i = π_i ; d^i_k`
/// ([`HasDirectSums::direct_sum_functorial`]). So the projections are chain
/// maps; `D ; D = 0`, as `D_{k+1} ; D_k ; π_i = π_i ; d^i_{k+1} ; d^i_k = 0`
/// and the projections are jointly monic (`Σ π_i ; ι_i = id`); and the
/// injections are chain maps, as `ι_i ; D_k ; π_j = ι_i ; π_j ; d^j_k =
/// d^i_k ; ι_i ; π_j` (both `δ_ij d^i_k`). The biproduct equations hold in
/// each degree.
impl<C: HasDirectSums + Clone + PartialEq> HasDirectSums for ChainComplexes<C> {
    fn direct_sum(&self, summands: &[ChainComplex<C>]) -> Result<BiproductOf<Self>> {
        for s in summands {
            self.admit(s)?;
        }
        let c = &*self.category;
        let sums = (0..self.length)
            .map(|k| {
                c.direct_sum(
                    &summands
                        .iter()
                        .map(|s| s.objects[k].clone())
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Result<Vec<_>>>()?;
        let differentials = (0..self.length - 1)
            .map(|k| {
                let ds: Vec<_> = summands
                    .iter()
                    .map(|s| s.differentials[k].clone())
                    .collect();
                c.direct_sum_functorial(&sums[k + 1], &ds, &sums[k])
            })
            .collect::<Result<Vec<_>>>()?;
        let vertex = self.proven_complex(
            sums.iter().map(|b| b.vertex.clone()).collect(),
            differentials,
        )?;
        let mut projections = Vec::with_capacity(summands.len());
        let mut injections = Vec::with_capacity(summands.len());
        for (i, s) in summands.iter().enumerate() {
            let p = sums.iter().map(|b| b.projections[i].clone()).collect();
            let j = sums.iter().map(|b| b.injections[i].clone()).collect();
            projections.push(self.proven_map(vertex.clone(), s.clone(), p)?);
            injections.push(self.proven_map(s.clone(), vertex.clone(), j)?);
        }
        Ok(Biproduct {
            vertex,
            projections,
            injections,
        })
    }
    /// Degreewise ([`Error::NotACone`] unless each `tau_i` goes from `test`
    /// to summand `i`), checked as a chain map.
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &ChainComplex<C>,
        tau: &[ChainMap<C>],
    ) -> Result<ChainMap<C>> {
        self.admit_biproduct(sum)?;
        self.admit(test)?;
        self.test_family(&sum.projections, tau, |p, t| {
            t.source == *test && t.range == p.range
        })?;
        let c = &*self.category;
        let components = (0..self.length)
            .map(|k| {
                let degree_sum = self.degree_biproduct(sum, k);
                let taus: Vec<_> = tau.iter().map(|t| t.components[k].clone()).collect();
                c.universal_morphism_into_direct_sum(&degree_sum, &test.objects[k], &taus)
            })
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(test, &sum.vertex, components)
    }
    /// Degreewise ([`Error::NotACone`] unless each `tau_i` goes from
    /// summand `i` to `test`), checked as a chain map.
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &ChainComplex<C>,
        tau: &[ChainMap<C>],
    ) -> Result<ChainMap<C>> {
        self.admit_biproduct(sum)?;
        self.admit(test)?;
        self.test_family(&sum.injections, tau, |i, t| {
            t.range == *test && t.source == i.source
        })?;
        let c = &*self.category;
        let components = (0..self.length)
            .map(|k| {
                let degree_sum = self.degree_biproduct(sum, k);
                let taus: Vec<_> = tau.iter().map(|t| t.components[k].clone()).collect();
                c.universal_morphism_from_direct_sum(&degree_sum, &test.objects[k], &taus)
            })
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(&sum.vertex, test, components)
    }
}

impl<C: PreAdditive + Clone + PartialEq> ChainComplexes<C> {
    /// [`Self::admit`] for the vertex and the maps of a biproduct.
    fn admit_biproduct(&self, sum: &BiproductOf<Self>) -> Result<()> {
        self.admit(&sum.vertex)?;
        sum.projections
            .iter()
            .chain(&sum.injections)
            .try_for_each(|m| self.admit_map(m))
    }
    /// [`Error::WrongLength`] unless there is one test map per leg,
    /// [`Error::CategoryMismatch`] for a map of another window,
    /// [`Error::NotACone`] unless `fits(leg, map)` for each.
    fn test_family(
        &self,
        legs: &[ChainMap<C>],
        tau: &[ChainMap<C>],
        fits: impl Fn(&ChainMap<C>, &ChainMap<C>) -> bool,
    ) -> Result<()> {
        if legs.len() != tau.len() {
            return Err(Error::WrongLength {
                what: "test morphisms (one per summand)",
                expected: legs.len(),
                actual: tau.len(),
            });
        }
        for (leg, t) in legs.iter().zip(tau) {
            self.admit_map(t)?;
            if !fits(leg, t) {
                return Err(Error::NotACone);
            }
        }
        Ok(())
    }
    /// The biproduct in degree `k` of a biproduct of complexes.
    fn degree_biproduct(&self, sum: &BiproductOf<Self>, k: usize) -> BiproductOf<C> {
        Biproduct {
            vertex: sum.vertex.objects[k].clone(),
            projections: sum
                .projections
                .iter()
                .map(|p| p.components[k].clone())
                .collect(),
            injections: sum
                .injections
                .iter()
                .map(|p| p.components[k].clone())
                .collect(),
        }
    }
}

/// Degreewise kernels with the induced differential (see the module
/// documentation for the proofs).
impl<C: HasKernels + Clone + PartialEq> HasKernels for ChainComplexes<C> {
    fn kernel(&self, f: &ChainMap<C>) -> Result<ConeOf<Self>> {
        self.admit_map(f)?;
        let c = &*self.category;
        let cones = f
            .components
            .iter()
            .map(|m| c.kernel(m))
            .collect::<Result<Vec<_>>>()?;
        let embeddings = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let differentials = (0..self.length - 1)
            .map(|k| {
                // `ι_{k+1} ; d_{k+1}` lifted through `ι_k = ker f_k`.
                let through = c.pre_compose(&embeddings[k + 1], &f.source.differentials[k])?;
                c.kernel_lift(&f.components[k], &cones[k], &through)
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex, and `ι` a chain map (module documentation).
        let vertex =
            self.proven_complex(cones.into_iter().map(|k| k.vertex).collect(), differentials)?;
        let leg = self.proven_map(vertex.clone(), f.source.clone(), embeddings)?;
        Ok(Cone {
            vertex,
            legs: vec![leg],
        })
    }
    /// Degreewise, checked as a chain map: [`Error::NotACone`] unless `tau`
    /// goes into the source of `f` (then the errors of the degreewise
    /// lifts), [`Error::NotWellDefined`] unless the cone's leg goes from its
    /// vertex into the source of `f`.
    fn kernel_lift(
        &self,
        f: &ChainMap<C>,
        kernel: &ConeOf<Self>,
        tau: &ChainMap<C>,
    ) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        self.admit_map(tau)?;
        let embedding = single_leg(kernel)?;
        self.admit_map(embedding)?;
        if embedding.source != kernel.vertex || embedding.range != f.source {
            return Err(Error::NotWellDefined("kernel cone"));
        }
        if tau.range != f.source {
            return Err(Error::NotACone);
        }
        let c = &*self.category;
        let components = (0..self.length)
            .map(|k| {
                let cone = Cone {
                    vertex: kernel.vertex.objects[k].clone(),
                    legs: vec![embedding.components[k].clone()],
                };
                c.kernel_lift(&f.components[k], &cone, &tau.components[k])
            })
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(&tau.source, &kernel.vertex, components)
    }
}

/// Degreewise cokernels with the induced differential (the dual of the
/// kernels).
impl<C: HasCokernels + Clone + PartialEq> HasCokernels for ChainComplexes<C> {
    fn cokernel(&self, f: &ChainMap<C>) -> Result<ConeOf<Self>> {
        self.admit_map(f)?;
        let c = &*self.category;
        let cones = f
            .components
            .iter()
            .map(|m| c.cokernel(m))
            .collect::<Result<Vec<_>>>()?;
        let projections = cones
            .iter()
            .map(|k| single_leg(k).cloned())
            .collect::<Result<Vec<_>>>()?;
        let differentials = (0..self.length - 1)
            .map(|k| {
                // `d'_{k+1} ; q_k` colifted through `q_{k+1} = coker f_{k+1}`.
                let through = c.pre_compose(&f.range.differentials[k], &projections[k])?;
                c.cokernel_colift(&f.components[k + 1], &cones[k + 1], &through)
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex, and `q` a chain map (module documentation).
        let vertex =
            self.proven_complex(cones.into_iter().map(|k| k.vertex).collect(), differentials)?;
        let leg = self.proven_map(f.range.clone(), vertex.clone(), projections)?;
        Ok(Cone {
            vertex,
            legs: vec![leg],
        })
    }
    /// The dual of [`HasKernels::kernel_lift`]: [`Error::NotACone`] unless
    /// `tau` goes out of the range of `f`, [`Error::NotWellDefined`] unless
    /// the cocone's leg goes from the range of `f` to its vertex.
    fn cokernel_colift(
        &self,
        f: &ChainMap<C>,
        cokernel: &ConeOf<Self>,
        tau: &ChainMap<C>,
    ) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        self.admit_map(tau)?;
        let projection = single_leg(cokernel)?;
        self.admit_map(projection)?;
        if projection.range != cokernel.vertex || projection.source != f.range {
            return Err(Error::NotWellDefined("cokernel cocone"));
        }
        if tau.source != f.range {
            return Err(Error::NotACone);
        }
        let c = &*self.category;
        let components = (0..self.length)
            .map(|k| {
                let cone = Cone {
                    vertex: cokernel.vertex.objects[k].clone(),
                    legs: vec![projection.components[k].clone()],
                };
                c.cokernel_colift(&f.components[k], &cone, &tau.components[k])
            })
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(&cokernel.vertex, &tau.range, components)
    }
}

/// What the homology of one degree consists of.
struct DegreeHomology<C: Category> {
    /// `d_k: C_k → C_{k−1}` (into the zero object below the window).
    outgoing: C::Morphism,
    /// The cycles `Z_k = ker d_k`, a one-leg cone.
    cycles: ConeOf<C>,
    /// `b: C_{k+1} → Z_k`, the incoming differential lifted.
    boundaries: C::Morphism,
    /// `Z_k → H_k`, a one-leg cone.
    homology: ConeOf<C>,
}

/// The homology of one complex, each degree computed on first use.
struct Homologies<'a, C: Category> {
    complex: &'a ChainComplex<C>,
    degrees: Vec<Option<DegreeHomology<C>>>,
}

impl<C: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq> ChainComplexes<C> {
    /// The differentials into and out of window position `k`, with zero
    /// maps from and to the zero object past the window.
    fn around(&self, x: &ChainComplex<C>, k: usize) -> Result<(C::Morphism, C::Morphism)> {
        let c = &*self.category;
        let z = c.zero_object()?;
        let incoming = if k + 1 < self.length {
            x.differentials[k].clone()
        } else {
            c.zero_morphism(&z, &x.objects[k])?
        };
        let outgoing = if k > 0 {
            x.differentials[k - 1].clone()
        } else {
            c.zero_morphism(&x.objects[k], &z)?
        };
        Ok((incoming, outgoing))
    }
    /// The homology at window position `k` of a complex of the window.
    fn degree_homology(&self, x: &ChainComplex<C>, k: usize) -> Result<DegreeHomology<C>> {
        let (incoming, outgoing) = self.around(x, k)?;
        let c = &*self.category;
        // `incoming ; outgoing = 0` in a complex of the window (module
        // documentation): release builds take the steps of `homology`
        // without testing it again.
        let h = if cfg!(debug_assertions) {
            derived::homology(c, &incoming, &outgoing)?
        } else {
            derived::homology_of_complex(c, &incoming, &outgoing)?
        };
        Ok(DegreeHomology {
            outgoing,
            cycles: h.kernel,
            boundaries: h.lift,
            homology: h.cokernel,
        })
    }
    /// `H_degree(x)` ([`Error::CategoryMismatch`] for a complex of another
    /// window or category, [`Error::OutOfRange`] for a degree outside the
    /// window).
    pub fn homology_object(&self, x: &ChainComplex<C>, degree: i64) -> Result<C::Object> {
        self.admit(x)?;
        let k = self.position(degree)?;
        Ok(self.degree_homology(x, k)?.homology.vertex)
    }
    /// `H_degree(f)` (see the module documentation; the errors of
    /// [`Self::homology_object`]).
    pub fn homology_morphism(&self, f: &ChainMap<C>, degree: i64) -> Result<C::Morphism> {
        self.admit_map(f)?;
        let k = self.position(degree)?;
        let (hx, hy) = (
            self.degree_homology(&f.source, k)?,
            self.degree_homology(&f.range, k)?,
        );
        self.induced(&hx, &hy, &f.components[k])
    }
    /// The morphism `H_k(x) → H_k(y)` induced by the component `f_k`.
    fn induced(
        &self,
        hx: &DegreeHomology<C>,
        hy: &DegreeHomology<C>,
        component: &C::Morphism,
    ) -> Result<C::Morphism> {
        let through = self
            .category
            .pre_compose(single_leg(&hx.cycles)?, component)?;
        self.on_classes(&through, hy, hx)
    }
    /// The morphism of homology classes `H(from) → H(to)` induced by `m:
    /// Z(from) → X` with `m ; d^X = 0` for the complex `X` of `to`: `m`
    /// lifted into the cycles `Z(to)`, projected to `H(to)`, and colifted
    /// along the boundaries of `from` (which `m` must send to boundaries).
    /// [`Self::induced`] and the last steps of the connecting morphism.
    fn on_classes(
        &self,
        m: &C::Morphism,
        to: &DegreeHomology<C>,
        from: &DegreeHomology<C>,
    ) -> Result<C::Morphism> {
        let c = &*self.category;
        let cycle = c.kernel_lift(&to.outgoing, &to.cycles, m)?;
        let onto = c.pre_compose(&cycle, single_leg(&to.homology)?)?;
        c.cokernel_colift(&from.boundaries, &from.homology, &onto)
    }
    /// The homology functor `H_degree: complexes → C` ([`Error::OutOfRange`]
    /// for a degree outside the window).
    pub fn homology_functor(&self, degree: i64) -> Result<Homology<C>> {
        self.position(degree)?;
        Ok(Homology {
            complexes: self.clone(),
            degree,
        })
    }
}

impl<'a, C: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq> Homologies<'a, C> {
    fn new(complex: &'a ChainComplex<C>) -> Self {
        Self {
            complex,
            degrees: complex.objects.iter().map(|_| None).collect(),
        }
    }
    /// The homology at window position `k`, computed once.
    fn at(&mut self, ch: &ChainComplexes<C>, k: usize) -> Result<&DegreeHomology<C>> {
        let complex = self.complex;
        cached(&mut self.degrees[k], || ch.degree_homology(complex, k))
    }
}

impl<
    C: HasKernels
        + HasCokernels
        + HasZeroObject
        + HasDirectSums
        + HasLifts
        + IsomorphismTests
        + Clone
        + PartialEq,
> ChainComplexes<C>
{
    /// Checks that `0 → A –f→ B –g→ C → 0` is exact in every degree:
    /// [`Error::CategoryMismatch`] for a map of another window or category,
    /// [`Error::NotComposable`] unless `f` ends where `g` starts, and
    /// [`Error::NotWellDefined`] unless each `f_k` is monic, each `g_k`
    /// epic, and the sequence exact at each `B_k`.
    fn check_short_exact(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<()> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        let c = &*self.category;
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        for k in 0..self.length {
            let (fk, gk) = (&f.components[k], &g.components[k]);
            if !c.is_monomorphism(fk)? || !c.is_epimorphism(gk)? || !derived::is_exact(c, fk, gk)? {
                return Err(Error::NotWellDefined("short exact sequence of complexes"));
            }
        }
        Ok(())
    }
    /// Step 2 of the connecting morphism at window position `k ≥ 1`: `w: T →
    /// A_{k−1}` with `w ; f_{k−1} = u ; d^B_k`, for `u: T → B_k` with `u ;
    /// g_k` a cycle (so `u ; d^B_k` is killed by `g_{k−1}`).
    fn lift_along_f(&self, f: &ChainMap<C>, k: usize, u: &C::Morphism) -> Result<C::Morphism> {
        let c = &*self.category;
        let ud = c.pre_compose(u, &f.range.differentials[k - 1])?;
        c.lift(&ud, &f.components[k - 1])?
            .ok_or(Error::UniversalPropertyFails(
                "no lift along f_{k−1}, a kernel of g_{k−1}, of a map that g_{k−1} kills",
            ))
    }
    /// `δ` at window position `k ≥ 1` (see the module documentation): by
    /// the lift of the cycles along `g_k` if there is one, else through the
    /// pullback of the cycles and `g_k`.
    fn connecting_at(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
        k: usize,
        hc: &DegreeHomology<C>,
        ha: &DegreeHomology<C>,
    ) -> Result<C::Morphism> {
        let c = &*self.category;
        let iota = single_leg(&hc.cycles)?;
        // 1. `u ; g_k = ι`.
        if let Some(u) = c.lift(iota, &g.components[k])? {
            // 2–4.
            let w = self.lift_along_f(f, k, &u)?;
            return self.on_classes(&w, ha, hc);
        }
        // The pullback `P` of `ι` and `g_k`: the kernel of `[ι, −g_k]: Z ⊕
        // B_k → C_k`, with `p_Z ; ι = p_B ; g_k`.
        let (z, b) = (c.source(iota), f.range.objects[k].clone());
        let sum = c.direct_sum(&[z, b])?;
        let minus_g = c.additive_inverse_for_morphisms(&g.components[k])?;
        let difference =
            c.universal_morphism_from_direct_sum(&sum, &c.range(iota), &[iota.clone(), minus_g])?;
        let kernel = c.kernel(&difference)?;
        let into_sum = single_leg(&kernel)?;
        let p_z = c.pre_compose(into_sum, &sum.projections[0])?;
        let p_b = c.pre_compose(into_sum, &sum.projections[1])?;
        // 2–3 with `u = p_B`: `w ; f_{k−1} = p_B ; d^B_k`, a cycle of `A`.
        let w = self.lift_along_f(f, k, &p_b)?;
        let cycle = c.kernel_lift(&ha.outgoing, &ha.cycles, &w)?;
        let class = c.pre_compose(&cycle, single_leg(&ha.homology)?)?;
        // 4. Through the epimorphism `p_Z ; q_C: P → H_k(C)`.
        let onto = c.pre_compose(&p_z, single_leg(&hc.homology)?)?;
        c.colift(&class, &onto)?
            .ok_or(Error::UniversalPropertyFails(
                "the connecting map from the pullback does not factor through H_k(C)",
            ))
    }
    /// The connecting morphism `δ_degree: H_degree(C) → H_{degree−1}(A)` of a
    /// short exact sequence `0 → A –f→ B –g→ C → 0` (see the module
    /// documentation). At the lowest degree, `H_{lowest−1}(A) = 0` (the
    /// complexes are zero below the window) and `δ` is the zero map into
    /// the zero object. The errors: [`Error::CategoryMismatch`], then
    /// [`Error::OutOfRange`] for a degree outside the window, then those of
    /// the check of short exactness ([`Error::NotComposable`],
    /// [`Error::NotWellDefined`]), then [`Error::UniversalPropertyFails`]
    /// if a lift or colift that exists by exactness is not found (a wrong
    /// [`HasLifts`]). No projective object is needed.
    pub fn connecting_morphism(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
        degree: i64,
    ) -> Result<C::Morphism> {
        self.admit_map(f)?;
        self.admit_map(g)?;
        let k = self.position(degree)?;
        self.check_short_exact(f, g)?;
        let c = &*self.category;
        let hc = self.degree_homology(&g.range, k)?;
        if k == 0 {
            let z = c.zero_object()?;
            return c.zero_morphism(&hc.homology.vertex, &z);
        }
        let ha = self.degree_homology(&f.source, k - 1)?;
        self.connecting_at(f, g, k, &hc, &ha)
    }
    /// The long exact sequence of homology of `0 → A –f→ B –g→ C → 0`, from
    /// the highest degree down: `H_k(f), H_k(g), δ_k, H_{k−1}(f), …,
    /// H_lowest(f), H_lowest(g)`, each map followed by the next (`range` of
    /// one the `source` of the next); `3 · length − 1` maps. The sequence
    /// is checked short exact once, and the homology of each complex in
    /// each degree computed once (in the order of first use of computing
    /// each map on its own, so the results and errors are the same).
    pub fn long_exact_sequence(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
    ) -> Result<Vec<C::Morphism>> {
        self.check_short_exact(f, g)?;
        let (mut ha, mut hb, mut hc) = (
            Homologies::new(&f.source),
            Homologies::new(&f.range),
            Homologies::new(&g.range),
        );
        let mut out = Vec::with_capacity(3 * self.length);
        for k in (0..self.length).rev() {
            out.push(self.induced(ha.at(self, k)?, hb.at(self, k)?, &f.components[k])?);
            out.push(self.induced(hb.at(self, k)?, hc.at(self, k)?, &g.components[k])?);
            if k > 0 {
                let hc_k = hc.at(self, k)?;
                out.push(self.connecting_at(f, g, k, hc_k, ha.at(self, k - 1)?)?);
            }
        }
        Ok(out)
    }
    /// Checks that the long exact sequence is exact at every inner term and
    /// at both ends (`H_top(f)` monic and `H_lowest(g)` epic, as the
    /// homology outside the window is zero): [`Error::AxiomFails`] naming
    /// the first failure, after the errors of
    /// [`Self::long_exact_sequence`]. The sequence is exact by the snake
    /// lemma; a failure means a computation is wrong.
    pub fn check_long_exact_sequence(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<()> {
        let c = &*self.category;
        let maps = self.long_exact_sequence(f, g)?;
        for pair in maps.windows(2) {
            if c.range(&pair[0]) != c.source(&pair[1]) {
                return Err(Error::AxiomFails(
                    "the long exact sequence does not compose",
                ));
            }
            if !derived::is_exact(c, &pair[0], &pair[1])? {
                return Err(Error::AxiomFails("the long exact sequence is not exact"));
            }
        }
        if let (Some(first), Some(last)) = (maps.first(), maps.last()) {
            if !c.is_monomorphism(first)? {
                return Err(Error::AxiomFails("H_top(f) is not monic"));
            }
            if !c.is_epimorphism(last)? {
                return Err(Error::AxiomFails("H_lowest(g) is not epic"));
            }
        }
        Ok(())
    }
}

/// The homology functor `H_k` of [`ChainComplexes`].
#[derive(Clone, Debug)]
pub struct Homology<C> {
    complexes: ChainComplexes<C>,
    degree: i64,
}

impl<C: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq> Functor for Homology<C> {
    type Source = ChainComplexes<C>;
    type Range = C;
    fn source_category(&self) -> &ChainComplexes<C> {
        &self.complexes
    }
    fn range_category(&self) -> &C {
        &self.complexes.category
    }
    fn apply_object(&self, a: &ChainComplex<C>) -> Result<C::Object> {
        self.complexes.homology_object(a, self.degree)
    }
    fn apply_morphism(&self, f: &ChainMap<C>) -> Result<C::Morphism> {
        self.complexes.homology_morphism(f, self.degree)
    }
}
