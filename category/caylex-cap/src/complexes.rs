//! Bounded chain complexes over an abelian category (CAP's
//! `ComplexesCategoriesForCAP` and the homology functor, from my knowledge
//! of it): the category of complexes in a window of degrees, its additive
//! and abelian structure (computed degreewise), the homology functors, the
//! connecting morphism of a short exact sequence, and the long exact
//! sequence of homology.
//!
//! **Complexes.** Homological grading: a complex in the window `[lowest,
//! lowest + length)` is a family of objects `C_k` with differentials `d_k:
//! C_k → C_{k−1}` such that `d_{k+1} ; d_k = 0` (diagrammatic order), the
//! objects outside the window zero. A chain map `f: C → D` is a family
//! `f_k: C_k → D_k` with `d_k ; f_{k−1} = f_k ; d'_k`. Objects carry their
//! category so that equality of complexes compares the differentials with
//! [`Category::is_equal_for_morphisms`].
//!
//! **Abelian structure, degreewise.** Sums, negatives, zero maps, the zero
//! complex and direct sums are degreewise (the differential of `C ⊕ D` is
//! `d ⊕ d'`). The kernel of `f` has `K_k = ker f_k` and the differential
//! induced on kernels: `ι_k ; d_k` factors through `ι_{k−1}`, as `ι_k ; d_k ;
//! f_{k−1} = ι_k ; f_k ; d'_k = 0`, so it is the kernel lift. Dually for
//! cokernels (the colift of `d'_k ; q_{k−1}` through `q_k`). Both are
//! universal degreewise, hence in complexes: a chain map into `D` killed by
//! `f` factors degreewise through the kernels, and the factorization is a
//! chain map by uniqueness of lifts into monomorphisms.
//!
//! **Homology.** `H_k(C) = ker d_k / im d_{k+1}`, by
//! [`crate::additive::derived::homology`]. For a chain map `f`, `H_k(f)` is
//! induced in two steps: `ι ; f_k` lifts into the cycles `Z_k(D)` (it is
//! killed by `d'_k`), and the lifted map followed by `Z_k(D) → H_k(D)`
//! colifts through `Z_k(C) → H_k(C)` (it kills the boundaries, as `b ; z =
//! f_{k+1} ; b'` and `b' ; q' = 0`).
//!
//! **The connecting morphism** of a short exact sequence `0 → A –f→ B –g→ C
//! → 0` of complexes (exact in each degree), `δ_k: H_k(C) → H_{k−1}(A)`, by
//! the snake lemma's recipe: with `ι: Z_k(C) → C_k` the cycles,
//!
//! 1. lift `ι` along the epimorphism `g_k`: `u: Z_k(C) → B_k`, `u ; g_k = ι`;
//! 2. `u ; d_k^B` is killed by `g_{k−1}` (`u ; d ; g = u ; g ; d = ι ; d =
//!    0`), so it lifts along the monomorphism `f_{k−1}` (its kernel): `w:
//!    Z_k(C) → A_{k−1}`;
//! 3. `w` is a cycle (`w ; d ; f = w ; f ; d = u ; d ; d = 0` and `f` is
//!    monic), so it lifts into `Z_{k−1}(A)`;
//! 4. followed by `Z_{k−1}(A) → H_{k−1}(A)`, it kills the boundaries of
//!    `C` (a theorem of the snake lemma; the colift checks it and reports
//!    [`Error::NotACone`] otherwise), and colifts through `Z_k(C) →
//!    H_k(C)`.
//!
//! The result does not depend on the choice of `u` (two choices differ by
//! a map into `f(A_k)`, whose image in `H_{k−1}(A)` is a boundary). Step 1
//! needs a lift along an epimorphism, which exists when `Z_k(C)` is
//! projective (every object of [`crate::MatrixCategory`] is, as vector
//! spaces split); [`Error::NoLift`] otherwise. [`ChainComplexes::long_exact_sequence`]
//! lists `… → H_k(A) → H_k(B) → H_k(C) –δ→ H_{k−1}(A) → …`, and
//! [`ChainComplexes::check_long_exact_sequence`] checks it exact at every
//! inner term ([`crate::additive::derived::is_exact`]).
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
    derived,
};
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::limits::{Cone, ConeOf, IsomorphismTests, single_leg};
use crate::structure::HasLifts;
use std::fmt;

/// The category of chain complexes over `C` in the window of degrees
/// `[lowest, lowest + length)`.
#[derive(Clone, Debug, PartialEq)]
pub struct ChainComplexes<C> {
    category: C,
    lowest: i64,
    length: usize,
}

/// A chain complex: `objects[k]` in degree `lowest + k`, `differentials[k]:
/// objects[k + 1] → objects[k]`.
#[derive(Clone)]
pub struct ChainComplex<C: Category> {
    category: C,
    objects: Vec<C::Object>,
    differentials: Vec<C::Morphism>,
}

impl<C: Category> ChainComplex<C> {
    /// The object of window position `k` (degree `lowest + k`).
    pub fn object(&self, k: usize) -> &C::Object {
        &self.objects[k]
    }
    pub fn objects(&self) -> &[C::Object] {
        &self.objects
    }
    /// `differentials[k]: objects[k + 1] → objects[k]`.
    pub fn differentials(&self) -> &[C::Morphism] {
        &self.differentials
    }
}

impl<C: Category> fmt::Debug for ChainComplex<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChainComplex")
            .field("objects", &self.objects)
            .field("differentials", &self.differentials)
            .finish()
    }
}

impl<C: Category> PartialEq for ChainComplex<C> {
    fn eq(&self, other: &Self) -> bool {
        self.objects == other.objects
            && self.differentials.len() == other.differentials.len()
            && self
                .differentials
                .iter()
                .zip(&other.differentials)
                .all(|(d, e)| self.category.is_equal_for_morphisms(d, e))
    }
}

/// A chain map: `components[k]: source.objects[k] → range.objects[k]`.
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

impl<C: PreAdditive + Clone> ChainComplexes<C> {
    /// Complexes over `category` in degrees `lowest .. lowest + length`
    /// ([`Error::OutOfRange`] for an empty window).
    pub fn new(category: C, lowest: i64, length: usize) -> Result<Self> {
        if length == 0 {
            return Err(Error::OutOfRange {
                what: "length of a window of degrees",
                index: 0,
            });
        }
        Ok(Self {
            category,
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
    /// The window position of a degree ([`Error::OutOfRange`] outside).
    fn position(&self, degree: i64) -> Result<usize> {
        degree
            .checked_sub(self.lowest)
            .and_then(|k| usize::try_from(k).ok())
            .filter(|&k| k < self.length)
            .ok_or(Error::OutOfRange {
                what: "degree outside the window",
                index: degree.unsigned_abs() as usize,
            })
    }

    /// The complex with these objects (one per degree of the window) and
    /// differentials (`differentials[k]: objects[k + 1] → objects[k]`),
    /// checked: [`Error::WrongLength`], [`Error::NotADiagram`] for a
    /// differential with the wrong ends, [`Error::NotWellDefined`] unless
    /// `d ; d = 0`.
    pub fn complex(
        &self,
        objects: Vec<C::Object>,
        differentials: Vec<C::Morphism>,
    ) -> Result<ChainComplex<C>> {
        let complex = ChainComplex {
            category: self.category.clone(),
            objects,
            differentials,
        };
        self.check_complex(&complex)?;
        Ok(complex)
    }
    fn check_complex(&self, x: &ChainComplex<C>) -> Result<()> {
        let c = &self.category;
        if x.objects.len() != self.length || x.differentials.len() + 1 != self.length {
            return Err(Error::WrongLength {
                what: "objects and differentials of a complex",
                expected: self.length,
                actual: x.objects.len(),
            });
        }
        if x.objects.iter().any(|a| !c.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined("object of a complex"));
        }
        for (k, d) in x.differentials.iter().enumerate() {
            if !c.is_well_defined_morphism(d)
                || c.source(d) != x.objects[k + 1]
                || c.range(d) != x.objects[k]
            {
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
    /// The chain map with these components, checked
    /// ([`Error::NotWellDefined`] unless it commutes with the
    /// differentials).
    pub fn chain_map(
        &self,
        source: &ChainComplex<C>,
        range: &ChainComplex<C>,
        components: Vec<C::Morphism>,
    ) -> Result<ChainMap<C>> {
        let f = ChainMap {
            source: source.clone(),
            range: range.clone(),
            components,
        };
        self.check_map(&f)?;
        Ok(f)
    }
    fn check_map(&self, f: &ChainMap<C>) -> Result<()> {
        let c = &self.category;
        self.check_complex(&f.source)?;
        self.check_complex(&f.range)?;
        if f.components.len() != self.length {
            return Err(Error::WrongLength {
                what: "components of a chain map",
                expected: self.length,
                actual: f.components.len(),
            });
        }
        for (k, m) in f.components.iter().enumerate() {
            if !c.is_well_defined_morphism(m)
                || c.source(m) != f.source.objects[k]
                || c.range(m) != f.range.objects[k]
            {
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
    /// A chain map built degreewise, whose commuting holds by proof (debug
    /// builds check it).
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
            self.check_map(&f)?;
        }
        Ok(f)
    }
}

impl<C: PreAdditive + Clone> Category for ChainComplexes<C> {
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
    fn pre_compose(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<ChainMap<C>> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        let components = f
            .components
            .iter()
            .zip(&g.components)
            .map(|(a, b)| self.category.pre_compose(a, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(ChainMap {
            source: f.source.clone(),
            range: g.range.clone(),
            components,
        })
    }
    fn is_equal_for_morphisms(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> bool {
        f.source == g.source
            && f.range == g.range
            && f.components
                .iter()
                .zip(&g.components)
                .all(|(a, b)| self.category.is_equal_for_morphisms(a, b))
    }
    fn is_well_defined_object(&self, a: &ChainComplex<C>) -> bool {
        self.check_complex(a).is_ok()
    }
    fn is_well_defined_morphism(&self, f: &ChainMap<C>) -> bool {
        self.check_map(f).is_ok()
    }
}

impl<C: FiniteHomSets + PreAdditive + Clone> FiniteHomSets for ChainComplexes<C> {
    /// The families of listed components that commute with the
    /// differentials, the lowest degree slowest; [`Error::LimitExceeded`] if
    /// a hom-set or the families are more than `limit`.
    fn morphisms(
        &self,
        a: &ChainComplex<C>,
        b: &ChainComplex<C>,
        limit: usize,
    ) -> Result<Vec<ChainMap<C>>> {
        let c = &self.category;
        let homs = a
            .objects
            .iter()
            .zip(&b.objects)
            .map(|(x, y)| c.morphisms(x, y, limit))
            .collect::<Result<Vec<_>>>()?;
        let mut out = Vec::new();
        let mut chosen: Vec<C::Morphism> = Vec::with_capacity(self.length);
        fn descend<C: PreAdditive + Clone>(
            cc: &ChainComplexes<C>,
            a: &ChainComplex<C>,
            b: &ChainComplex<C>,
            homs: &[Vec<C::Morphism>],
            chosen: &mut Vec<C::Morphism>,
            out: &mut Vec<ChainMap<C>>,
            limit: usize,
        ) -> Result<()> {
            let k = chosen.len();
            if k == homs.len() {
                if out.len() == limit {
                    return Err(Error::LimitExceeded { limit });
                }
                out.push(ChainMap {
                    source: a.clone(),
                    range: b.clone(),
                    components: chosen.clone(),
                });
                return Ok(());
            }
            let c = &cc.category;
            for f in &homs[k] {
                if k > 0 {
                    // `d_k ; f_{k−1} = f_k ; d'_k` (window positions).
                    let left = c.pre_compose(&a.differentials[k - 1], &chosen[k - 1])?;
                    let right = c.pre_compose(f, &b.differentials[k - 1])?;
                    if !c.is_equal_for_morphisms(&left, &right) {
                        continue;
                    }
                }
                chosen.push(f.clone());
                descend(cc, a, b, homs, chosen, out, limit)?;
                chosen.pop();
            }
            Ok(())
        }
        descend(self, a, b, &homs, &mut chosen, &mut out, limit)?;
        Ok(out)
    }
}

impl<C: PreAdditive + Clone> PreAdditive for ChainComplexes<C> {
    fn zero_morphism(&self, a: &ChainComplex<C>, b: &ChainComplex<C>) -> Result<ChainMap<C>> {
        let components = a
            .objects
            .iter()
            .zip(&b.objects)
            .map(|(x, y)| self.category.zero_morphism(x, y))
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(a, b, components)
    }
    fn addition_for_morphisms(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<ChainMap<C>> {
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
    fn additive_inverse_for_morphisms(&self, f: &ChainMap<C>) -> Result<ChainMap<C>> {
        let components = f
            .components
            .iter()
            .map(|a| self.category.additive_inverse_for_morphisms(a))
            .collect::<Result<Vec<_>>>()?;
        self.proven_map(f.source.clone(), f.range.clone(), components)
    }
}

impl<C: PreAdditive + HasZeroObject + Clone> HasZeroObject for ChainComplexes<C> {
    fn zero_object(&self) -> Result<ChainComplex<C>> {
        let z = self.category.zero_object()?;
        let d = self.category.zero_morphism(&z, &z)?;
        self.complex(vec![z; self.length], vec![d; self.length - 1])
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

/// Degreewise direct sums, the differential `d ⊕ d'`.
impl<C: HasDirectSums + Clone> HasDirectSums for ChainComplexes<C> {
    fn direct_sum(&self, summands: &[ChainComplex<C>]) -> Result<BiproductOf<Self>> {
        let c = &self.category;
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
        let vertex = self.complex(
            sums.iter().map(|b| b.vertex.clone()).collect(),
            differentials,
        )?;
        let mut projections = Vec::with_capacity(summands.len());
        let mut injections = Vec::with_capacity(summands.len());
        for (i, s) in summands.iter().enumerate() {
            let p = sums.iter().map(|b| b.projections[i].clone()).collect();
            let j = sums.iter().map(|b| b.injections[i].clone()).collect();
            projections.push(self.chain_map(&vertex, s, p)?);
            injections.push(self.chain_map(s, &vertex, j)?);
        }
        Ok(Biproduct {
            vertex,
            projections,
            injections,
        })
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &ChainComplex<C>,
        tau: &[ChainMap<C>],
    ) -> Result<ChainMap<C>> {
        let c = &self.category;
        let components = (0..self.length)
            .map(|k| {
                let degree_sum = self.degree_biproduct(sum, k);
                let taus: Vec<_> = tau.iter().map(|t| t.components[k].clone()).collect();
                c.universal_morphism_into_direct_sum(&degree_sum, &test.objects[k], &taus)
            })
            .collect::<Result<Vec<_>>>()?;
        self.chain_map(test, &sum.vertex, components)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &ChainComplex<C>,
        tau: &[ChainMap<C>],
    ) -> Result<ChainMap<C>> {
        let c = &self.category;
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

impl<C: PreAdditive + Clone> ChainComplexes<C> {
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
/// documentation).
impl<C: HasKernels + Clone> HasKernels for ChainComplexes<C> {
    fn kernel(&self, f: &ChainMap<C>) -> Result<ConeOf<Self>> {
        let c = &self.category;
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
        let vertex = self.complex(
            cones.iter().map(|k| k.vertex.clone()).collect(),
            differentials,
        )?;
        let leg = self.chain_map(&vertex, &f.source, embeddings)?;
        Ok(Cone {
            vertex,
            legs: vec![leg],
        })
    }
    fn kernel_lift(
        &self,
        f: &ChainMap<C>,
        kernel: &ConeOf<Self>,
        tau: &ChainMap<C>,
    ) -> Result<ChainMap<C>> {
        let c = &self.category;
        let embedding = single_leg(kernel)?;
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

/// Degreewise cokernels with the induced differential.
impl<C: HasCokernels + Clone> HasCokernels for ChainComplexes<C> {
    fn cokernel(&self, f: &ChainMap<C>) -> Result<ConeOf<Self>> {
        let c = &self.category;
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
        let vertex = self.complex(
            cones.iter().map(|k| k.vertex.clone()).collect(),
            differentials,
        )?;
        let leg = self.chain_map(&f.range, &vertex, projections)?;
        Ok(Cone {
            vertex,
            legs: vec![leg],
        })
    }
    fn cokernel_colift(
        &self,
        f: &ChainMap<C>,
        cokernel: &ConeOf<Self>,
        tau: &ChainMap<C>,
    ) -> Result<ChainMap<C>> {
        let c = &self.category;
        let projection = single_leg(cokernel)?;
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

impl<C: HasKernels + HasCokernels + HasZeroObject + Clone> ChainComplexes<C> {
    /// The differentials into and out of window position `k`, with zero
    /// maps from and to the zero object past the window.
    fn around(&self, x: &ChainComplex<C>, k: usize) -> Result<(C::Morphism, C::Morphism)> {
        let c = &self.category;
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
    fn degree_homology(&self, x: &ChainComplex<C>, k: usize) -> Result<DegreeHomology<C>> {
        let (incoming, outgoing) = self.around(x, k)?;
        let h = derived::homology(&self.category, &incoming, &outgoing)?;
        Ok(DegreeHomology {
            outgoing,
            cycles: h.kernel,
            boundaries: h.lift,
            homology: h.cokernel,
        })
    }
    /// `H_degree(x)`.
    pub fn homology_object(&self, x: &ChainComplex<C>, degree: i64) -> Result<C::Object> {
        let k = self.position(degree)?;
        Ok(self.degree_homology(x, k)?.homology.vertex)
    }
    /// `H_degree(f)` (see the module documentation).
    pub fn homology_morphism(&self, f: &ChainMap<C>, degree: i64) -> Result<C::Morphism> {
        let k = self.position(degree)?;
        let c = &self.category;
        let (hx, hy) = (
            self.degree_homology(&f.source, k)?,
            self.degree_homology(&f.range, k)?,
        );
        let through = c.pre_compose(single_leg(&hx.cycles)?, &f.components[k])?;
        let z = c.kernel_lift(&hy.outgoing, &hy.cycles, &through)?;
        let onto = c.pre_compose(&z, single_leg(&hy.homology)?)?;
        c.cokernel_colift(&hx.boundaries, &hx.homology, &onto)
    }
    /// The homology functor `H_degree: complexes → C`.
    pub fn homology_functor(&self, degree: i64) -> Result<Homology<C>> {
        self.position(degree)?;
        Ok(Homology {
            complexes: self.clone(),
            degree,
        })
    }
}

impl<C: HasKernels + HasCokernels + HasZeroObject + HasLifts + IsomorphismTests + Clone>
    ChainComplexes<C>
{
    /// Checks that `0 → A –f→ B –g→ C → 0` is exact in every degree: `f_k`
    /// monic, `g_k` epic, exact at `B_k` ([`Error::NotWellDefined`]
    /// otherwise).
    fn check_short_exact(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<()> {
        let c = &self.category;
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
    /// The connecting morphism `δ_degree: H_degree(C) → H_{degree−1}(A)` of a
    /// short exact sequence `0 → A –f→ B –g→ C → 0` (see the module
    /// documentation). Below the window, `H_{lowest−1}(A) = 0` and `δ` is
    /// zero.
    pub fn connecting_morphism(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
        degree: i64,
    ) -> Result<C::Morphism> {
        self.check_short_exact(f, g)?;
        let k = self.position(degree)?;
        let c = &self.category;
        let hc = self.degree_homology(&g.range, k)?;
        if k == 0 {
            let z = c.zero_object()?;
            return c.zero_morphism(&hc.homology.vertex, &z);
        }
        let iota = single_leg(&hc.cycles)?;
        // 1. `u ; g_k = ι`.
        let u = c.lift(iota, &g.components[k])?.ok_or(Error::NoLift)?;
        // 2. `w ; f_{k−1} = u ; d_k^B`.
        let ud = c.pre_compose(&u, &f.range.differentials[k - 1])?;
        let w = c.lift(&ud, &f.components[k - 1])?.ok_or(Error::NoLift)?;
        // 3. `w` into the cycles of `A` in degree `k − 1`.
        let ha = self.degree_homology(&f.source, k - 1)?;
        let w_cycle = c.kernel_lift(&ha.outgoing, &ha.cycles, &w)?;
        // 4. through the homology.
        let onto = c.pre_compose(&w_cycle, single_leg(&ha.homology)?)?;
        c.cokernel_colift(&hc.boundaries, &hc.homology, &onto)
    }
    /// The long exact sequence of homology of `0 → A –f→ B –g→ C → 0`, from
    /// the highest degree down: `H_k(f), H_k(g), δ_k, H_{k−1}(f), …`, each
    /// map followed by the next (`range` of one the `source` of the next).
    pub fn long_exact_sequence(
        &self,
        f: &ChainMap<C>,
        g: &ChainMap<C>,
    ) -> Result<Vec<C::Morphism>> {
        self.check_short_exact(f, g)?;
        let mut out = Vec::with_capacity(3 * self.length);
        for k in (0..self.length).rev() {
            let degree = self.lowest + k as i64;
            out.push(self.homology_morphism(f, degree)?);
            out.push(self.homology_morphism(g, degree)?);
            if k > 0 {
                out.push(self.connecting_morphism(f, g, degree)?);
            }
        }
        Ok(out)
    }
    /// Checks that the long exact sequence is exact at every inner term
    /// ([`Error::AxiomFails`] naming the first failure). The sequence is
    /// exact by the snake lemma; a failure means a computation is wrong.
    pub fn check_long_exact_sequence(&self, f: &ChainMap<C>, g: &ChainMap<C>) -> Result<()> {
        let c = &self.category;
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
        // The ends: `0 → H_top(A)` (f injective on homology there) and
        // `H_lowest(C) → 0` (g onto there).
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

impl<C: HasKernels + HasCokernels + HasZeroObject + Clone> Functor for Homology<C> {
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
