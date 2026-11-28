//! The category of finite `G`-sets of a permutation group `G` (CAP's
//! `FinGSetsForCAP`, from my knowledge of it), computed with the
//! permutation-group engine of Caylex, never by listing the elements of `G`
//! except where a definition sums over them (Burnside's count).
//!
//! **Conventions.** `G ≤ Sym(n)` is given by generators `g_1, …, g_k`, and
//! composition is that of the engine, diagrammatic (`p ; q`, first `p`). A
//! `G`-set is a functor `BG → FinSet` (see `caylex_fincat::DeloopedGroup`):
//! a set `0..m` with a permutation `σ_i` for each generator, such that `g_i ↦
//! σ_i` extends to a homomorphism `ρ: G → Sym(m)`. So `G` acts on the
//! right, `x · (g ; h) = (x · g) · h`. A morphism is an equivariant map,
//! `f(x · g_i) = f(x) · g_i` for every generator: the elements `g` with
//! `f(x · g) = f(x) · g` for all `x` form a subgroup (substitute `x · g⁻¹`
//! for `x` to get `g⁻¹`), which contains the generators, so it is `G`.
//!
//! **The action check.** `g_i ↦ σ_i` extends to a homomorphism iff the
//! graph `Γ = ⟨(g_i, σ_i)⟩ ≤ Sym(n + m)` has order `|G|`: its first
//! projection `π: Γ → G` is onto (it maps generators to generators), so `ρ`
//! exists iff `π` is injective (then `Γ` is the graph of `ρ = π₂ ∘ π⁻¹`;
//! conversely, if `ρ` exists, `Γ` lies in its graph, which `π` maps
//! bijectively onto `G`). [`GSets::gset`] decides it with one Schreier–Sims
//! run on `Γ`, starting from the base of `G` (a base of `Γ` exactly when
//! `π` is injective). This is the test of `DeloopedGroup::action`, without
//! the Schreier–Sims run on the image group `⟨σ_i⟩` that `action` also
//! makes (and that took about three quarters of its time).
//!
//! **Objects of this category.** A `G`-set remembers its group, and every
//! operation refuses a `G`-set or a map of another group with
//! [`Error::CategoryMismatch`] (two groups are the same when they have the
//! same degree and the same generators, as for [`GSets`] itself). Read with
//! the generators of another group, the permutations of a `G`-set need not
//! define an action, and the answers (stabilizers, hom-sets) would be
//! wrong.
//!
//! **Checks.** A `G`-set is built only by [`GSets::gset`], which checks the
//! action, or by a construction whose action is a homomorphism by proof
//! (each proof is with its construction): the trivial and natural actions,
//! the vertices of limits and colimits, invariant subsets, exponentials,
//! coset spaces (and the source of the orbit map), restriction and
//! induction. Release builds take those proofs and skip the action check (a
//! Schreier–Sims run on `n + m` points, the largest cost of most
//! constructions); debug builds run it and report a failure as
//! [`Error::UniversalPropertyFails`] (a bug, never an answer), so the tests
//! exercise the proofs. Likewise the legs of limits and colimits and the
//! embeddings of invariant subsets are equivariant by the defining
//! equations of the vertex's action, and are checked in debug builds only.
//! [`Category::is_well_defined_object`] checks the group in every build and
//! the action in debug builds only. Every other map (the universal
//! morphisms of the caller's cones, lifts, transposes, inverses, the
//! components of the unit and counit, …) is checked to be equivariant in
//! every build (one pass, `k` lookups per element).
//!
//! **Limits and colimits** are those of the underlying finite sets, with the
//! action of each generator on the vertex the universal morphism of the
//! cone twisted by it ([`crate::FinSets`]): for a product, `σ_i^P =
//! ⟨π_j ; σ_i^{X_j}⟩`; for a coproduct, `[σ_i^{X_j} ; ι_j]`; equalizers,
//! fiber products, coequalizers and pushouts likewise. *An action (proof),
//! for a limit (colimits are dual).* For every `g ∈ G` the twisted cone
//! `π_j ; σ_g^{X_j}` is a cone (the diagram's maps are equivariant), so it
//! has a unique universal morphism `σ_g^P` with `σ_g^P ; π_j = π_j ;
//! σ_g^{X_j}`. Then `σ_1^P = id`, and `σ_g^P ; σ_h^P` satisfies the defining
//! equations of `σ_{g;h}^P` (`σ_g^P ; σ_h^P ; π_j = σ_g^P ; π_j ; σ_h^{X_j}
//! = π_j ; σ_{g;h}^{X_j}`), so by uniqueness `g ↦ σ_g^P` is a homomorphism
//! into the bijections of `P`, and the computed `σ_i^P` are its values on
//! the generators. The defining equations say that the legs are
//! equivariant. The forgetful functor creates limits and colimits, so a
//! cone of `G`-sets is universal iff its underlying cone is.
//!
//! **A topos.** The exponential `B^A` is the set of all maps `A → B` (as
//! numbered by [`crate::FinSets`]) with `(φ · g)(x) = φ(x · g⁻¹) · g`, that
//! is `φ · g = σ_g⁻¹ ; φ ; σ_g`. It is an action: `(φ · g) · h = σ_h⁻¹ ;
//! σ_g⁻¹ ; φ ; σ_g ; σ_h = φ · (g ; h)`. The evaluation `(φ, x) ↦ φ(x)` is
//! equivariant (`(φ · g)(x · g) = φ(x) · g`) and the transposes are those
//! of finite sets. The subobject classifier is `2` with the trivial action
//! (the sieves on the one object of the groupoid `BG` are the empty one and
//! the maximal one): a subobject of `A` is an invariant subset (a
//! monomorphism is injective, test it on the regular `G`-set), and an
//! equivariant `A → 2` is constant on orbits, the indicator of an invariant
//! subset. The subobjects form a Boolean algebra (the complement of an
//! invariant subset is invariant).
//!
//! **Hom-sets.** An equivariant map is determined by its values on one
//! point `x` of each orbit. A value `y` extends along the Schreier graph of
//! the orbit (`f(x · g_i) = f(x) · g_i`, every edge checked) iff the
//! extension is consistent, and that is iff `Stab(x) ⊆ Stab(y)`: an
//! equivariant `f` with `f(x) = y` gives `y · g = f(x · g) = y` for `g ∈
//! Stab(x)`; conversely `x · g ↦ y · g` is then well defined and
//! equivariant, and it is the extension. [`FiniteHomSets::morphisms`] lists
//! the consistent choices, orbit by orbit. Lifts and colifts are found
//! orbit by orbit too (see [`HasLifts`] below), without listing hom-sets.
//!
//! **Group theory.** Orbits; the stabilizer `Stab(x) ≤ G`, from the graph
//! `Γ ≅ G` (its point stabilizer at `n + x` is `{(g, ρ(g)) : x · g = x}`,
//! which `π` maps onto `Stab_G(x)`); the fixed points `X^H` of a subgroup;
//! the coset space `H\G` (right cosets `H r`, acted on by `H r · g = H (r
//! ; g)`); the orbit decomposition `X ≅ ⊔_j Stab(x_j)\G`; the number of
//! orbits by Burnside's lemma; and restriction and induction along a
//! subgroup `K ≤ G`, with the unit and counit of `Ind ⊣ Res`.
//!
//! **Sizes.** Sets have at most `u32::MAX` elements, as in
//! [`crate::FinSets`]; a coset space or an induced `G`-set beyond that is
//! [`Error::TooLarge`].
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::functor::{Composite, Functor, IdentityFunctor, NaturalTransformation};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};
use crate::subobjects::HasSubobjectLattice;
use caylex_bsgs::{InputGeneratorSlp, PermutationGroup};
use caylex_fincat::DeloopedGroup;
use caylex_permutation::Permutation;
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// The largest size of a set, as in [`crate::FinSets`]: its elements and
/// the end of a range of them fit in `u32`.
const MAX_SIZE: usize = u32::MAX as usize;

/// Whether two groups are the same for their `G`-sets: the same degree and
/// the same generators (the objects depend on the generators).
fn same_group(a: &Arc<DeloopedGroup>, b: &Arc<DeloopedGroup>) -> bool {
    Arc::ptr_eq(a, b) || (a.degree() == b.degree() && a.generators() == b.generators())
}

/// A finite `G`-set: `0..size` with the permutation of each generator, and
/// the group (see the module documentation for how it is checked).
#[derive(Clone)]
pub struct GAction {
    group: Arc<DeloopedGroup>,
    size: usize,
    images: Vec<Permutation>,
}

impl GAction {
    pub fn size(&self) -> usize {
        self.size
    }
    /// The permutation by which generator `i` acts.
    pub fn generator_images(&self) -> &[Permutation] {
        &self.images
    }
    /// `x · g_i`.
    fn act(&self, i: usize, x: u32) -> u32 {
        self.images[i].images()[x as usize]
    }
}

/// Equal sizes, generator images and groups.
impl PartialEq for GAction {
    fn eq(&self, other: &Self) -> bool {
        self.size == other.size
            && self.images == other.images
            && same_group(&self.group, &other.group)
    }
}

impl Eq for GAction {}

/// The size and the generator images (equal `G`-sets have equal ones).
impl Hash for GAction {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.size.hash(state);
        self.images.hash(state);
    }
}

/// The size and the generator images (the group is left out).
impl fmt::Debug for GAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GAction")
            .field("size", &self.size)
            .field("images", &self.images)
            .finish()
    }
}

/// An object of [`GSets`].
pub type GSet = Arc<GAction>;

/// An equivariant map, checked on construction.
#[derive(Clone, Debug, PartialEq)]
pub struct Equivariant {
    source: GSet,
    range: GSet,
    map: FinMap,
}

impl Equivariant {
    pub fn source(&self) -> &GSet {
        &self.source
    }
    pub fn range(&self) -> &GSet {
        &self.range
    }
    /// The underlying map.
    pub fn map(&self) -> &FinMap {
        &self.map
    }
    pub fn images(&self) -> &[u32] {
        self.map.images()
    }
}

/// The category of finite `G`-sets of a permutation group (see the module
/// documentation).
#[derive(Clone, Debug)]
pub struct GSets {
    group: Arc<DeloopedGroup>,
}

/// Two categories of `G`-sets are the same when their groups have the same
/// degree and the same generators (the objects depend on the generators).
impl PartialEq for GSets {
    fn eq(&self, other: &Self) -> bool {
        same_group(&self.group, &other.group)
    }
}

/// An orbit of a `G`-set with its least point and the stabilizer of that
/// point.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Orbit {
    /// The points of the orbit, increasing.
    pub points: Vec<u32>,
    /// The least point.
    pub representative: u32,
    /// `Stab_G(representative)`.
    pub stabilizer: PermutationGroup,
}

/// The permutation `σ` of `0..size` as a map.
fn as_map(size: usize, p: &Permutation) -> Result<FinMap> {
    FinMap::new(size, size, p.images().to_vec())
}

/// The orbits of the points `0..size` under the permutations, each
/// increasing, ordered by their least point. (Under a finite group the
/// orbits of the monoid the generators generate are the orbits of the
/// group: the inverse of a generator is a power of it.)
fn orbits_of(size: usize, images: &[Permutation]) -> Vec<Vec<u32>> {
    let mut label = vec![u32::MAX; size];
    let mut out = Vec::new();
    for start in 0..size {
        if label[start] != u32::MAX {
            continue;
        }
        let id = out.len() as u32;
        let mut orbit = vec![start as u32];
        label[start] = id;
        let mut at = 0;
        while at < orbit.len() {
            let x = orbit[at] as usize;
            at += 1;
            for p in images {
                let y = p.images()[x];
                if label[y as usize] == u32::MAX {
                    label[y as usize] = id;
                    orbit.push(y);
                }
            }
        }
        orbit.sort_unstable();
        out.push(orbit);
    }
    out
}

/// The equivariant map on an orbit of `a` with `x ↦ y`, extended along the
/// generators from `x`, written to `out[z]` for `z` in `orbit` (which must
/// contain `x`); `false` if the extension is inconsistent on some edge `z →
/// z · g_i`, iff `Stab(x) ⊄ Stab(y)` (see the module documentation). Every
/// edge of the orbit is checked, as every point is reached and visited.
fn extend(a: &GAction, b: &GAction, x: u32, y: u32, out: &mut [u32], orbit: &[u32]) -> bool {
    for &z in orbit {
        out[z as usize] = u32::MAX;
    }
    out[x as usize] = y;
    let mut queue = vec![x];
    let mut at = 0;
    while at < queue.len() {
        let z = queue[at];
        at += 1;
        for i in 0..a.images.len() {
            let (z2, w2) = (a.act(i, z), b.act(i, out[z as usize]));
            match out[z2 as usize] {
                u32::MAX => {
                    out[z2 as usize] = w2;
                    queue.push(z2);
                }
                w if w != w2 => return false,
                _ => {}
            }
        }
    }
    true
}

/// The cosets `H\G` found by a breadth-first search from `H` along the
/// generators (see [`GSets::coset_space`]).
struct Cosets {
    /// `table[i][j]` is the number of the coset `H r_j g_i`.
    table: Vec<Vec<u32>>,
    /// The representatives `r_j`, `r_0` the identity.
    representatives: Vec<Permutation>,
    /// `tree[j - 1] = (p, i)` for `j ≥ 1`: the coset `j` was found from `p`,
    /// and `r_j = r_p ; g_i`.
    tree: Vec<(u32, u32)>,
}

impl GSets {
    /// The `G`-sets of the group generated by these permutations of
    /// `0..degree`.
    pub fn new(degree: usize, generators: Vec<Permutation>) -> Result<Self> {
        Ok(Self {
            group: Arc::new(DeloopedGroup::new(degree, generators)?),
        })
    }
    /// The `G`-sets of a delooped group.
    pub fn of(group: DeloopedGroup) -> Self {
        Self {
            group: Arc::new(group),
        }
    }
    pub fn group(&self) -> &DeloopedGroup {
        &self.group
    }
    fn generator_count(&self) -> usize {
        self.group.generators().len()
    }

    /// The `G`-set with these generator images, unchecked: the caller has
    /// checked or proved that they define an action.
    fn raw(&self, size: usize, images: Vec<Permutation>) -> GSet {
        Arc::new(GAction {
            group: Arc::clone(&self.group),
            size,
            images,
        })
    }
    /// The graph `Γ = ⟨(g_i, σ_i)⟩ ≤ Sym(n + size)` of generator images of
    /// degree `size`, with the base of `G` first (a base of `Γ` exactly when
    /// the first projection is injective, as it is for an action).
    fn graph_of(
        &self,
        size: usize,
        images: &[Permutation],
    ) -> caylex_core::Result<PermutationGroup> {
        let n = self.group.degree();
        let pairs = self
            .group
            .generators()
            .iter()
            .zip(images)
            .map(|(g, x)| {
                let mut joined = g.images().to_vec();
                joined.extend(x.images().iter().map(|&y| y + n as u32));
                Permutation::new(joined)
            })
            .collect::<caylex_core::Result<Vec<_>>>()?;
        PermutationGroup::with_base(n + size, pairs, self.group.group().base())
    }
    fn graph(&self, a: &GAction) -> Result<PermutationGroup> {
        Ok(self.graph_of(a.size, &a.images)?)
    }
    /// Whether generator images (one per generator, each of degree `size`)
    /// define an action: `|Γ| = |G|` (see the module documentation).
    fn is_action(&self, size: usize, images: &[Permutation]) -> caylex_core::Result<bool> {
        Ok(self.graph_of(size, images)?.order() == self.group.group().order())
    }

    /// The `G`-set on `0..size` in which generator `i` acts by `images[i]`;
    /// [`Error::FinCat`] (`NotAHomomorphism`) unless `g_i ↦ images[i]`
    /// extends to a homomorphism `G → Sym(size)` (one Schreier–Sims run on
    /// `n + size` points, see the module documentation), and
    /// [`Error::FinCat`] (`WrongLength`, or `Engine` with `DegreeMismatch`)
    /// for the wrong number of images or an image of another degree. These
    /// are the errors of `DeloopedGroup::action`.
    pub fn gset(&self, size: usize, images: Vec<Permutation>) -> Result<GSet> {
        let k = self.generator_count();
        if images.len() != k {
            return Err(Error::FinCat(caylex_fincat::Error::WrongLength {
                what: "generator images",
                expected: k,
                actual: images.len(),
            }));
        }
        if let Some(p) = images.iter().find(|p| p.degree() != size) {
            return Err(Error::FinCat(caylex_fincat::Error::Engine(
                caylex_core::Error::DegreeMismatch {
                    expected: size,
                    actual: p.degree(),
                },
            )));
        }
        let action = self
            .is_action(size, &images)
            .map_err(|e| Error::FinCat(caylex_fincat::Error::Engine(e)))?;
        if !action {
            return Err(Error::FinCat(caylex_fincat::Error::NotAHomomorphism));
        }
        Ok(self.raw(size, images))
    }
    /// The `G`-set of a construction whose generator images define an
    /// action by proof (the caller states it). Debug builds check the
    /// action as [`GSets::gset`] does and report a failure as
    /// [`Error::UniversalPropertyFails`]; release builds skip the check (see
    /// the module documentation).
    fn proven(&self, size: usize, images: Vec<Permutation>) -> Result<GSet> {
        if cfg!(debug_assertions) && !self.is_action(size, &images)? {
            return Err(Error::UniversalPropertyFails(
                "a constructed G-set is not an action",
            ));
        }
        Ok(self.raw(size, images))
    }
    /// `G` acting on `0..n` by its own permutations (the identity is a
    /// homomorphism).
    pub fn natural(&self) -> GSet {
        self.raw(self.group.degree(), self.group.generators().to_vec())
    }
    /// `0..size` with the trivial action (the trivial homomorphism).
    pub fn trivial(&self, size: usize) -> Result<GSet> {
        let id = Permutation::identity(size)?;
        Ok(self.raw(size, vec![id; self.generator_count()]))
    }
    /// The equivariant map with these images ([`Error::NotWellDefined`] if it
    /// is not equivariant, the errors of [`FinMap::new`] if it is not a map,
    /// [`Error::CategoryMismatch`] for a `G`-set of another group).
    pub fn equivariant(
        &self,
        source: &GSet,
        range: &GSet,
        images: Vec<u32>,
    ) -> Result<Equivariant> {
        self.check(source)?;
        self.check(range)?;
        let map = FinMap::new(source.size, range.size, images)?;
        let f = Equivariant {
            source: Arc::clone(source),
            range: Arc::clone(range),
            map,
        };
        if !self.is_equivariant(&f) {
            return Err(Error::NotWellDefined(
                "equivariant map (it does not commute with a generator)",
            ));
        }
        Ok(f)
    }
    /// Whether `f` commutes with every generator; its ends are `G`-sets of
    /// this group (the callers check it).
    fn is_equivariant(&self, f: &Equivariant) -> bool {
        let m = f.map.images();
        (0..self.generator_count()).all(|i| {
            (0..f.source.size as u32)
                .all(|x| m[f.source.act(i, x) as usize] == f.range.act(i, m[x as usize]))
        })
    }
    /// [`Error::CategoryMismatch`] unless `a` is a `G`-set of this group.
    fn check(&self, a: &GAction) -> Result<()> {
        if same_group(&a.group, &self.group) {
            Ok(())
        } else {
            Err(Error::CategoryMismatch)
        }
    }
    /// [`GSets::check`] for both ends of a map.
    fn check_map(&self, f: &Equivariant) -> Result<()> {
        self.check(&f.source)?;
        self.check(&f.range)
    }
    /// [`GSets::check_map`] for each map.
    fn check_maps(&self, maps: &[Equivariant]) -> Result<()> {
        maps.iter().try_for_each(|f| self.check_map(f))
    }
    /// [`GSets::check`] for the vertex and the legs of a cone.
    fn check_cone(&self, cone: &ConeOf<Self>) -> Result<()> {
        self.check(&cone.vertex)?;
        self.check_maps(&cone.legs)
    }
    /// The map wrapped as an equivariant map, after checking that it is
    /// (the constructions produce equivariant maps by uniqueness; this is
    /// the check of [`GSets::equivariant`]). The ends are `G`-sets of this
    /// group (the callers check it).
    fn wrap(&self, source: &GSet, range: &GSet, map: FinMap) -> Result<Equivariant> {
        let f = Equivariant {
            source: Arc::clone(source),
            range: Arc::clone(range),
            map,
        };
        if !self.is_equivariant(&f) {
            return Err(Error::UniversalPropertyFails(
                "a constructed map is not equivariant",
            ));
        }
        Ok(f)
    }
    /// A map of a construction that is equivariant by proof (the caller
    /// states it: for the legs of a limit or a colimit, the defining
    /// equations `σ_i^P ; π_j = π_j ; σ_i^{X_j}` of the vertex's action).
    /// Debug builds check it as [`GSets::wrap`] does; release builds skip
    /// the check (see the module documentation).
    fn proven_map(&self, source: &GSet, range: &GSet, map: FinMap) -> Result<Equivariant> {
        if cfg!(debug_assertions) {
            return self.wrap(source, range, map);
        }
        Ok(Equivariant {
            source: Arc::clone(source),
            range: Arc::clone(range),
            map,
        })
    }
    /// The `G`-set on `0..size` whose generator `i` acts by `act(i)`, a map
    /// of `0..size` (the universal morphism of a twisted cone, an action by
    /// the proof in the module documentation).
    fn vertex(&self, size: usize, mut act: impl FnMut(usize) -> Result<FinMap>) -> Result<GSet> {
        let images = (0..self.generator_count())
            .map(|i| Ok(Permutation::new(act(i)?.into_images())?))
            .collect::<Result<Vec<_>>>()?;
        self.proven(size, images)
    }
    /// `σ_i` of a `G`-set as a map.
    fn sigma(&self, a: &GAction, i: usize) -> Result<FinMap> {
        as_map(a.size, &a.images[i])
    }
    /// The underlying cone of finite sets.
    fn underlying(cone: &ConeOf<Self>) -> Cone<usize, FinMap> {
        Cone {
            vertex: cone.vertex.size,
            legs: cone.legs.iter().map(|l| l.map.clone()).collect(),
        }
    }
    fn maps(morphisms: &[Equivariant]) -> Vec<FinMap> {
        morphisms.iter().map(|m| m.map.clone()).collect()
    }
    /// The common source and range of a non-empty parallel family of maps
    /// of this group.
    fn parallel(&self, morphisms: &[Equivariant]) -> Result<(GSet, GSet)> {
        self.check_maps(morphisms)?;
        let first = morphisms.first().ok_or(Error::WrongLength {
            what: "parallel morphisms",
            expected: 1,
            actual: 0,
        })?;
        if morphisms
            .iter()
            .any(|m| m.source != first.source || m.range != first.range)
        {
            return Err(Error::NotParallel);
        }
        Ok((Arc::clone(&first.source), Arc::clone(&first.range)))
    }

    // ----- group theory -----

    /// The orbits of `a`, each increasing, ordered by their least point.
    pub fn orbits(&self, a: &GSet) -> Result<Vec<Vec<u32>>> {
        self.check(a)?;
        Ok(orbits_of(a.size, &a.images))
    }
    /// Whether `a` has exactly one orbit (so the empty `G`-set is not
    /// transitive).
    pub fn is_transitive(&self, a: &GSet) -> Result<bool> {
        Ok(self.orbits(a)?.len() == 1)
    }
    /// `Stab_G(x)` from the graph `Γ` of the action of `a`: the point
    /// stabilizer of `n + x` in `Γ`, generated by the strong generators of
    /// `Γ` that fix it, projected onto the first `n` points (the projection
    /// is an isomorphism onto `G`, so it maps the stabilizer onto
    /// `Stab_G(x)`).
    fn projected_stabilizer(&self, graph: &PermutationGroup, x: u32) -> Result<PermutationGroup> {
        let n = self.group.degree();
        let stab = graph.point_stabilizer(n as u32 + x)?;
        let generators = stab
            .generators()
            .map(|p| Ok(Permutation::new(p.images()[..n].to_vec())?))
            .collect::<Result<Vec<_>>>()?;
        Ok(PermutationGroup::new(n, generators)?)
    }
    /// `Stab_G(x) ≤ G`, as a subgroup of `Sym(n)`: the point stabilizer of
    /// `n + x` in the graph of the action, projected onto the first `n`
    /// points (the projection is an isomorphism onto `G`, so it maps the
    /// stabilizer onto `Stab_G(x)`). [`Error::OutOfRange`] unless `x` is a
    /// point of `a`.
    pub fn stabilizer(&self, a: &GSet, x: u32) -> Result<PermutationGroup> {
        self.check(a)?;
        if x as usize >= a.size {
            return Err(Error::OutOfRange {
                what: "point of a G-set",
                index: x as usize,
            });
        }
        self.projected_stabilizer(&self.graph(a)?, x)
    }
    /// The straight-line program of an element of `G` in its generators
    /// ([`Error::NotWellDefined`] unless it is in `G`).
    fn program(&self, g: &Permutation) -> Result<InputGeneratorSlp> {
        if g.degree() != self.group.degree() {
            return Err(Error::NotWellDefined("element of G (wrong degree)"));
        }
        self.group
            .group()
            .factorize_in_input_generators(g)?
            .ok_or(Error::NotWellDefined("element of G (not in G)"))
    }
    /// The permutation by which an element `g ∈ G` acts on `a`, evaluated on
    /// a straight-line program for `g` (its length is polynomial in `n`,
    /// never in `|G|`; `caylex_bsgs`). [`Error::NotWellDefined`] unless `g ∈
    /// G`.
    pub fn act(&self, a: &GSet, g: &Permutation) -> Result<Permutation> {
        self.check(a)?;
        Ok(self.program(g)?.evaluate_on(a.size, &a.images)?)
    }
    /// The fixed points `a^H = {x : x · h = x for all h ∈ H}` of a subgroup
    /// `H ≤ G` (given by generators; [`Error::NotWellDefined`] unless `H ≤
    /// G`, in particular unless `H` has the degree of `G`): those fixed by
    /// its generators.
    pub fn fixed_points(&self, a: &GSet, subgroup: &PermutationGroup) -> Result<Vec<u32>> {
        self.check(a)?;
        if subgroup.degree() != self.group.degree() {
            return Err(Error::NotWellDefined("subgroup of G (another degree)"));
        }
        let actions = subgroup
            .generators()
            .map(|h| self.act(a, h))
            .collect::<Result<Vec<_>>>()?;
        Ok((0..a.size as u32)
            .filter(|&x| actions.iter().all(|p| p.images()[x as usize] == x))
            .collect())
    }
    /// The marks `|a^H|` of the given subgroups (the errors of
    /// [`GSets::fixed_points`]).
    pub fn marks(&self, a: &GSet, subgroups: &[PermutationGroup]) -> Result<Vec<usize>> {
        self.check(a)?;
        subgroups
            .iter()
            .map(|h| Ok(self.fixed_points(a, h)?.len()))
            .collect()
    }
    /// The coset enumeration of [`GSets::coset_space`].
    ///
    /// The canonical representative of a coset is the lexicographically
    /// least element of it, a function of the coset alone, whatever chain
    /// of `H` computes it. `RightCoset::new` changes the base of its chain
    /// to the points `0, 1, …` in turn before choosing each image; here the
    /// chain is changed to the base `0, 1, …, n - 1` once, so that each of
    /// the `[G : H] · k` cosets needs no base change (each would repeat the
    /// same changes, as they depend on `H` alone).
    fn cosets(&self, subgroup: &PermutationGroup, limit: usize) -> Result<Cosets> {
        let g = self.group.group();
        if subgroup.degree() != g.degree() || !subgroup.is_subgroup_of(g)? {
            return Err(Error::NotWellDefined("subgroup of G"));
        }
        let index = g
            .index_of(subgroup)?
            .and_then(|i| i.to_u128())
            .and_then(|i| usize::try_from(i).ok())
            .filter(|&i| i <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        if index > MAX_SIZE {
            return Err(Error::TooLarge);
        }
        let points: Vec<u32> = (0..g.degree() as u32).collect();
        let lexicographic = subgroup.rebased(&points)?;
        let key = |r: &Permutation| -> Result<Vec<u32>> {
            Ok(lexicographic
                .right_coset(r.clone())?
                .canonical_representative()
                .images()
                .to_vec())
        };
        let identity = Permutation::identity(g.degree())?;
        let mut representatives = vec![identity.clone()];
        let mut tree = Vec::new();
        let mut seen = HashMap::from([(key(&identity)?, 0u32)]);
        let k = self.generator_count();
        let mut table = vec![Vec::new(); k];
        let mut at = 0;
        while at < representatives.len() {
            for (i, s) in self.group.generators().iter().enumerate() {
                let t = representatives[at].compose(s)?;
                let id = key(&t)?;
                let next = match seen.get(&id) {
                    Some(&j) => j,
                    None => {
                        // At most `index ≤ u32::MAX` cosets are kept (below).
                        let j = representatives.len() as u32;
                        seen.insert(id, j);
                        representatives.push(t);
                        tree.push((at as u32, i as u32));
                        if representatives.len() > index {
                            return Err(Error::UniversalPropertyFails(
                                "the coset enumeration found more cosets than the index",
                            ));
                        }
                        j
                    }
                };
                table[i].push(next);
            }
            at += 1;
        }
        if representatives.len() != index {
            return Err(Error::UniversalPropertyFails(
                "the coset enumeration did not find the index of the subgroup",
            ));
        }
        Ok(Cosets {
            table,
            representatives,
            tree,
        })
    }
    /// The right cosets `H\G = {H r}` of a subgroup `H ≤ G` as a transitive
    /// `G`-set (`H r · g = H (r ; g)`), with a representative of each coset,
    /// the first the identity. The cosets are found by a breadth-first
    /// search from `H` along the generators (it reaches every coset, as the
    /// generators generate `G`), each identified by its lexicographically
    /// least element ([`PermutationGroup::right_coset`]), and their number is
    /// checked against the index. The action is a homomorphism (`H r · g`
    /// depends only on the coset, and `(H r · g) · h = H r · (g ; h)`), so it
    /// is not checked again in release builds. [`Error::NotWellDefined`]
    /// unless `H ≤ G`, [`Error::LimitExceeded`] if the index exceeds `limit`,
    /// [`Error::TooLarge`] if it exceeds `u32::MAX`.
    pub fn coset_space(
        &self,
        subgroup: &PermutationGroup,
        limit: usize,
    ) -> Result<(GSet, Vec<Permutation>)> {
        let cosets = self.cosets(subgroup, limit)?;
        let size = cosets.representatives.len();
        let images = cosets
            .table
            .into_iter()
            .map(|t| Ok(Permutation::new(t)?))
            .collect::<Result<Vec<_>>>()?;
        Ok((self.proven(size, images)?, cosets.representatives))
    }
    /// The orbits of `a` with their least points and stabilizers (one graph
    /// of the action serves every orbit).
    pub fn orbit_decomposition(&self, a: &GSet) -> Result<Vec<Orbit>> {
        let orbits = self.orbits(a)?;
        if orbits.is_empty() {
            return Ok(Vec::new());
        }
        let graph = self.graph(a)?;
        orbits
            .into_iter()
            .map(|points| {
                let representative = points[0];
                Ok(Orbit {
                    stabilizer: self.projected_stabilizer(&graph, representative)?,
                    representative,
                    points,
                })
            })
            .collect()
    }
    /// The orbit–stabilizer map `Stab(x)\G → a`, `Stab(x) r ↦ x · r`, an
    /// equivariant injection onto the orbit of `x`; its source is
    /// [`GSets::coset_space`] of `Stab(x)` ([`Error::LimitExceeded`] if the
    /// orbit has more than `limit` points, [`Error::OutOfRange`] unless `x`
    /// is a point of `a`).
    ///
    /// It is computed from the orbit, without the stabilizer: `Stab(x) t =
    /// Stab(x) t'` iff `x · t = x · t'`, so the search of `coset_space`
    /// along the generators finds the cosets in the order in which the same
    /// search on the orbit finds the points `x · r_j`, with the same
    /// representatives and the same action. The map is injective as each
    /// point of the orbit is found once, and it is checked to be
    /// equivariant.
    pub fn orbit_map(&self, a: &GSet, x: u32, limit: usize) -> Result<Equivariant> {
        self.check(a)?;
        if x as usize >= a.size {
            return Err(Error::OutOfRange {
                what: "point of a G-set",
                index: x as usize,
            });
        }
        let k = self.generator_count();
        let mut number = vec![u32::MAX; a.size];
        number[x as usize] = 0;
        let mut points = vec![x];
        let mut table = vec![Vec::new(); k];
        let mut at = 0;
        while at < points.len() {
            for (i, row) in table.iter_mut().enumerate() {
                let y = a.act(i, points[at]);
                if number[y as usize] == u32::MAX {
                    number[y as usize] = points.len() as u32;
                    points.push(y);
                }
                row.push(number[y as usize]);
            }
            at += 1;
        }
        if points.len() > limit {
            return Err(Error::LimitExceeded { limit });
        }
        let images = table
            .into_iter()
            .map(|t| Ok(Permutation::new(t)?))
            .collect::<Result<Vec<_>>>()?;
        // The action on the orbit, renumbered.
        let cosets = self.proven(points.len(), images)?;
        let map = FinMap::new(points.len(), a.size, points)?;
        self.wrap(&cosets, a, map)
    }
    /// The number of orbits by Burnside's lemma, `(1/|G|) Σ_{g ∈ G} |a^g|`,
    /// summing over the elements of the graph of the action
    /// ([`Error::LimitExceeded`] if `|G| > limit`). It must equal the number
    /// of orbits; the tests check that it does.
    pub fn burnside_orbit_count(&self, a: &GSet, limit: usize) -> Result<usize> {
        self.check(a)?;
        let n = self.group.degree();
        let elements = self
            .graph(a)?
            .elements(limit)?
            .ok_or(Error::LimitExceeded { limit })?;
        let fixed: usize = elements
            .iter()
            .map(|p| {
                p.images()[n..]
                    .iter()
                    .enumerate()
                    .filter(|&(x, &y)| y as usize == x + n)
                    .count()
            })
            .sum();
        if fixed % elements.len() != 0 {
            return Err(Error::UniversalPropertyFails(
                "Burnside's sum is not a multiple of the group order",
            ));
        }
        Ok(fixed / elements.len())
    }

    /// An isomorphism `a ≅ b`, or `None`: orbits are matched greedily, each
    /// orbit of `a` to an unused orbit of `b` of the same size into which
    /// its least point extends equivariantly. This is complete: an
    /// equivariant map between transitive `G`-sets of the same size is onto
    /// (its image is a non-empty invariant subset), hence bijective, so the
    /// test is isomorphism of orbits; that is an equivalence relation, and
    /// `a ≅ b` iff each class has as many orbits in `a` as in `b`, so a
    /// greedy matching never takes a partner another orbit of `a` needs.
    /// The result is checked to be an equivariant bijection.
    pub fn isomorphism(&self, a: &GSet, b: &GSet) -> Result<Option<Equivariant>> {
        let (oa, ob) = (self.orbits(a)?, self.orbits(b)?);
        if a.size != b.size || oa.len() != ob.len() {
            return Ok(None);
        }
        let mut used = vec![false; ob.len()];
        let mut out = vec![u32::MAX; a.size];
        'orbits: for orbit in &oa {
            for (j, target) in ob.iter().enumerate() {
                if used[j] || target.len() != orbit.len() {
                    continue;
                }
                for &y in target {
                    if extend(a, b, orbit[0], y, &mut out, orbit) {
                        used[j] = true;
                        continue 'orbits;
                    }
                }
            }
            return Ok(None);
        }
        let f = self.equivariant(a, b, out)?;
        if !FinSets.is_isomorphism(&f.map)? {
            return Err(Error::UniversalPropertyFails(
                "the matched orbits do not give a bijection",
            ));
        }
        Ok(Some(f))
    }
}

impl Category for GSets {
    type Object = GSet;
    type Morphism = Equivariant;
    fn source(&self, f: &Equivariant) -> GSet {
        Arc::clone(&f.source)
    }
    fn range(&self, f: &Equivariant) -> GSet {
        Arc::clone(&f.range)
    }
    fn identity_morphism(&self, a: &GSet) -> Equivariant {
        Equivariant {
            source: Arc::clone(a),
            range: Arc::clone(a),
            map: FinSets.identity_morphism(&a.size),
        }
    }
    /// [`Error::CategoryMismatch`] for maps of another group.
    fn pre_compose(&self, f: &Equivariant, g: &Equivariant) -> Result<Equivariant> {
        self.check(&f.source)?;
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        Ok(Equivariant {
            source: Arc::clone(&f.source),
            range: Arc::clone(&g.range),
            map: FinSets.pre_compose(&f.map, &g.map)?,
        })
    }
    fn is_equal_for_morphisms(&self, f: &Equivariant, g: &Equivariant) -> bool {
        f == g
    }
    /// A `G`-set of this group. Every `G`-set is checked or proved to be an
    /// action when it is built (see the module documentation), so release
    /// builds check the group only; debug builds also check the action
    /// again (and read an error of the engine, a resource limit, as `false`:
    /// this returns no error).
    fn is_well_defined_object(&self, a: &GSet) -> bool {
        self.check(a).is_ok()
            && (!cfg!(debug_assertions) || self.is_action(a.size, &a.images).unwrap_or(false))
    }
    fn is_well_defined_morphism(&self, f: &Equivariant) -> bool {
        FinSets.is_well_defined_morphism(&f.map)
            && f.map.source() == f.source.size
            && f.map.range() == f.range.size
            && self.check(&f.source).is_ok()
            && self.check(&f.range).is_ok()
            && self.is_equivariant(f)
    }
}

impl FiniteHomSets for GSets {
    /// The equivariant maps, by their values on the least point of each
    /// orbit (see the module documentation): the consistent choices, in
    /// lexicographic order of these values (the first orbit slowest).
    fn morphisms(&self, a: &GSet, b: &GSet, limit: usize) -> Result<Vec<Equivariant>> {
        let orbits = self.orbits(a)?;
        self.check(b)?;
        let mut scratch = vec![u32::MAX; a.size];
        // For each orbit, the consistent values of its least point and the
        // maps on the orbit they give.
        let mut choices: Vec<Vec<Vec<u32>>> = Vec::with_capacity(orbits.len());
        for orbit in &orbits {
            let mut here = Vec::new();
            for y in 0..b.size as u32 {
                if extend(a, b, orbit[0], y, &mut scratch, orbit) {
                    here.push(orbit.iter().map(|&z| scratch[z as usize]).collect());
                }
            }
            choices.push(here);
        }
        let count = choices
            .iter()
            .try_fold(1usize, |n, c| n.checked_mul(c.len()))
            .filter(|&n| n <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        let mut digits = vec![0usize; orbits.len()];
        for _ in 0..count {
            let mut images = vec![0u32; a.size];
            for ((orbit, here), &d) in orbits.iter().zip(&choices).zip(&digits) {
                for (&z, &w) in orbit.iter().zip(&here[d]) {
                    images[z as usize] = w;
                }
            }
            out.push(Equivariant {
                source: Arc::clone(a),
                range: Arc::clone(b),
                map: FinMap::new(a.size, b.size, images)?,
            });
            for (d, here) in digits.iter_mut().zip(&choices).rev() {
                *d += 1;
                if *d < here.len() {
                    break;
                }
                *d = 0;
            }
        }
        Ok(out)
    }
}

impl HasTerminalObject for GSets {
    fn terminal_object(&self) -> Result<GSet> {
        self.trivial(1)
    }
    fn universal_morphism_into_terminal_object(&self, t: &GSet, a: &GSet) -> Result<Equivariant> {
        self.check(t)?;
        self.check(a)?;
        let map = FinSets.universal_morphism_into_terminal_object(&t.size, &a.size)?;
        self.wrap(a, t, map)
    }
}

impl HasInitialObject for GSets {
    fn initial_object(&self) -> Result<GSet> {
        self.trivial(0)
    }
    fn universal_morphism_from_initial_object(&self, i: &GSet, a: &GSet) -> Result<Equivariant> {
        self.check(i)?;
        self.check(a)?;
        let map = FinSets.universal_morphism_from_initial_object(&i.size, &a.size)?;
        self.wrap(i, a, map)
    }
}

/// `σ_i^P = ⟨π_j ; σ_i^{X_j}⟩`.
impl HasDirectProducts for GSets {
    fn direct_product(&self, factors: &[GSet]) -> Result<ConeOf<Self>> {
        factors.iter().try_for_each(|a| self.check(a))?;
        let sizes: Vec<usize> = factors.iter().map(|a| a.size).collect();
        let cone = FinSets.direct_product(&sizes)?;
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = cone
                .legs
                .iter()
                .zip(factors)
                .map(|(l, x)| FinSets.pre_compose(l, &self.sigma(x, i)?))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_into_direct_product(&cone, &cone.vertex, &tau)
        })?;
        let legs = cone
            .legs
            .into_iter()
            .zip(factors)
            .map(|(l, x)| self.proven_map(&vertex, x, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &GSet,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
        self.check_cone(product)?;
        self.check(test)?;
        self.check_maps(tau)?;
        if tau.iter().any(|t| t.source != *test) {
            return Err(Error::NotACone);
        }
        let map = FinSets.universal_morphism_into_direct_product(
            &Self::underlying(product),
            &test.size,
            &Self::maps(tau),
        )?;
        self.wrap(test, &product.vertex, map)
    }
}

/// `σ_i^∐ = [σ_i^{X_j} ; ι_j]`.
impl HasCoproducts for GSets {
    fn coproduct(&self, cofactors: &[GSet]) -> Result<ConeOf<Self>> {
        cofactors.iter().try_for_each(|a| self.check(a))?;
        let sizes: Vec<usize> = cofactors.iter().map(|a| a.size).collect();
        let cone = FinSets.coproduct(&sizes)?;
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = cone
                .legs
                .iter()
                .zip(cofactors)
                .map(|(l, x)| FinSets.pre_compose(&self.sigma(x, i)?, l))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_from_coproduct(&cone, &cone.vertex, &tau)
        })?;
        let legs = cone
            .legs
            .into_iter()
            .zip(cofactors)
            .map(|(l, x)| self.proven_map(x, &vertex, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &GSet,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
        self.check_cone(coproduct)?;
        self.check(test)?;
        self.check_maps(tau)?;
        if tau.iter().any(|t| t.range != *test) {
            return Err(Error::NotACone);
        }
        let map = FinSets.universal_morphism_from_coproduct(
            &Self::underlying(coproduct),
            &test.size,
            &Self::maps(tau),
        )?;
        self.wrap(&coproduct.vertex, test, map)
    }
}

/// The equalizer `E ⊆ X` with `σ_i^E` the corestriction of `e ; σ_i^X`.
impl HasEqualizers for GSets {
    fn equalizer(&self, morphisms: &[Equivariant]) -> Result<ConeOf<Self>> {
        let (x, _) = self.parallel(morphisms)?;
        let maps = Self::maps(morphisms);
        let cone = FinSets.equalizer(&maps)?;
        let e = crate::limits::single_leg(&cone)?.clone();
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = FinSets.pre_compose(&e, &self.sigma(&x, i)?)?;
            FinSets.universal_morphism_into_equalizer(&maps, &cone, &tau)
        })?;
        Ok(Cone {
            legs: vec![self.proven_map(&vertex, &x, e)?],
            vertex,
        })
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Equivariant],
        equalizer: &ConeOf<Self>,
        tau: &Equivariant,
    ) -> Result<Equivariant> {
        self.check_maps(morphisms)?;
        self.check_cone(equalizer)?;
        self.check_map(tau)?;
        let map = FinSets.universal_morphism_into_equalizer(
            &Self::maps(morphisms),
            &Self::underlying(equalizer),
            &tau.map,
        )?;
        self.wrap(&tau.source, &equalizer.vertex, map)
    }
}

/// The coequalizer `Y/~` with `σ_i` acting on classes.
impl HasCoequalizers for GSets {
    fn coequalizer(&self, morphisms: &[Equivariant]) -> Result<ConeOf<Self>> {
        let (_, y) = self.parallel(morphisms)?;
        let maps = Self::maps(morphisms);
        let cone = FinSets.coequalizer(&maps)?;
        let q = crate::limits::single_leg(&cone)?.clone();
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = FinSets.pre_compose(&self.sigma(&y, i)?, &q)?;
            FinSets.universal_morphism_from_coequalizer(&maps, &cone, &tau)
        })?;
        Ok(Cone {
            legs: vec![self.proven_map(&y, &vertex, q)?],
            vertex,
        })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Equivariant],
        coequalizer: &ConeOf<Self>,
        tau: &Equivariant,
    ) -> Result<Equivariant> {
        self.check_maps(morphisms)?;
        self.check_cone(coequalizer)?;
        self.check_map(tau)?;
        let map = FinSets.universal_morphism_from_coequalizer(
            &Self::maps(morphisms),
            &Self::underlying(coequalizer),
            &tau.map,
        )?;
        self.wrap(&coequalizer.vertex, &tau.range, map)
    }
}

impl HasFiberProducts for GSets {
    fn fiber_product(&self, diagram: &[Equivariant]) -> Result<ConeOf<Self>> {
        self.check_maps(diagram)?;
        if diagram.windows(2).any(|w| w[0].range != w[1].range) {
            return Err(Error::NotADiagram);
        }
        let maps = Self::maps(diagram);
        let cone = FinSets.fiber_product(&maps)?;
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = cone
                .legs
                .iter()
                .zip(diagram)
                .map(|(l, f)| FinSets.pre_compose(l, &self.sigma(&f.source, i)?))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_into_fiber_product(&maps, &cone, &tau)
        })?;
        let legs = cone
            .legs
            .into_iter()
            .zip(diagram)
            .map(|(l, f)| self.proven_map(&vertex, &f.source, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Equivariant],
        fiber_product: &ConeOf<Self>,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
        self.check_maps(diagram)?;
        self.check_cone(fiber_product)?;
        self.check_maps(tau)?;
        let test = tau
            .first()
            .map(|t| Arc::clone(&t.source))
            .ok_or(Error::NotACone)?;
        if tau.iter().any(|t| t.source != test) {
            return Err(Error::NotACone);
        }
        let map = FinSets.universal_morphism_into_fiber_product(
            &Self::maps(diagram),
            &Self::underlying(fiber_product),
            &Self::maps(tau),
        )?;
        self.wrap(&test, &fiber_product.vertex, map)
    }
}

impl HasPushouts for GSets {
    fn pushout(&self, diagram: &[Equivariant]) -> Result<ConeOf<Self>> {
        self.check_maps(diagram)?;
        if diagram.windows(2).any(|w| w[0].source != w[1].source) {
            return Err(Error::NotADiagram);
        }
        let maps = Self::maps(diagram);
        let cone = FinSets.pushout(&maps)?;
        let vertex = self.vertex(cone.vertex, |i| {
            let tau = cone
                .legs
                .iter()
                .zip(diagram)
                .map(|(l, f)| FinSets.pre_compose(&self.sigma(&f.range, i)?, l))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_from_pushout(&maps, &cone, &tau)
        })?;
        let legs = cone
            .legs
            .into_iter()
            .zip(diagram)
            .map(|(l, f)| self.proven_map(&f.range, &vertex, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Equivariant],
        pushout: &ConeOf<Self>,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
        self.check_maps(diagram)?;
        self.check_cone(pushout)?;
        self.check_maps(tau)?;
        let test = tau
            .first()
            .map(|t| Arc::clone(&t.range))
            .ok_or(Error::NotACone)?;
        if tau.iter().any(|t| t.range != test) {
            return Err(Error::NotACone);
        }
        let map = FinSets.universal_morphism_from_pushout(
            &Self::maps(diagram),
            &Self::underlying(pushout),
            &Self::maps(tau),
        )?;
        self.wrap(&pushout.vertex, &test, map)
    }
}

impl crate::diagrams::HasFiniteLimits for GSets {}
impl crate::diagrams::HasFiniteColimits for GSets {}

/// Injective, surjective and bijective maps; the inverse of an equivariant
/// bijection is equivariant.
impl IsomorphismTests for GSets {
    fn is_monomorphism(&self, f: &Equivariant) -> Result<bool> {
        self.check_map(f)?;
        FinSets.is_monomorphism(&f.map)
    }
    fn is_epimorphism(&self, f: &Equivariant) -> Result<bool> {
        self.check_map(f)?;
        FinSets.is_epimorphism(&f.map)
    }
    fn is_isomorphism(&self, f: &Equivariant) -> Result<bool> {
        self.check_map(f)?;
        FinSets.is_isomorphism(&f.map)
    }
    fn inverse(&self, f: &Equivariant) -> Result<Equivariant> {
        self.check_map(f)?;
        let map = FinSets.inverse(&f.map)?;
        self.wrap(&f.range, &f.source, map)
    }
}

impl GSets {
    /// The `G`-set on the invariant subset embedded by `m: S ↪ A` (an
    /// injective map of finite sets whose image is invariant), with its
    /// embedding: `σ_i^S` is the lift of `m ; σ_i^A` along `m`, which exists
    /// iff the image is invariant under `g_i` (checked:
    /// [`Error::UniversalPropertyFails`] otherwise). It is the action of `A`
    /// restricted to the image and carried to `S` by `m`, so a homomorphism,
    /// and the defining equation `σ_i^S ; m = m ; σ_i^A` says that `m` is
    /// equivariant.
    fn invariant_subset(&self, a: &GSet, m: FinMap) -> Result<Equivariant> {
        let vertex = self.vertex(m.source(), |i| {
            let alpha = FinSets.pre_compose(&m, &self.sigma(a, i)?)?;
            FinSets
                .lift(&alpha, &m)?
                .ok_or(Error::UniversalPropertyFails(
                    "a subset of a G-set is not invariant",
                ))
        })?;
        self.proven_map(&vertex, a, m)
    }
}

/// The image of an equivariant map is an invariant subset.
impl HasImages for GSets {
    fn image_factorization(
        &self,
        f: &Equivariant,
    ) -> Result<ImageFactorization<GSet, Equivariant>> {
        self.check_map(f)?;
        let im = FinSets.image_factorization(&f.map)?;
        let embedding = self.invariant_subset(&f.range, im.embedding)?;
        Ok(ImageFactorization {
            coastriction: self.wrap(&f.source, &embedding.source, im.coastriction)?,
            image: Arc::clone(&embedding.source),
            embedding,
        })
    }
}

/// Lifts and colifts of finite sets need not be equivariant, so these are
/// found among the equivariant maps, orbit by orbit, without listing
/// hom-sets. The answer is the first lift (colift) in the order of
/// [`FiniteHomSets::morphisms`]: the lifts form a product over the orbits
/// of the source of the sets of admissible values of each orbit's least
/// point (below), and the lexicographically first element of a product is
/// the tuple of the least elements.
impl HasLifts for GSets {
    /// For `alpha: A → C` and `beta: B → C`: on an orbit `O` of `A` with
    /// least point `x`, an equivariant `l` has `l ; beta = alpha` on `O` iff
    /// `beta(l(x)) = alpha(x)` (both sides are equivariant on `O`, and agree
    /// on all of `O = x · G` iff they agree at `x`). So the least admissible
    /// `y = l(x)` is the least consistent `y` with `beta(y) = alpha(x)`.
    /// Cost: `O(|A| · |B| · k)` at worst, instead of listing `Hom(A, B)`.
    fn lift(&self, alpha: &Equivariant, beta: &Equivariant) -> Result<Option<Equivariant>> {
        self.check_map(alpha)?;
        self.check_map(beta)?;
        if alpha.range != beta.range {
            return Err(Error::NotADiagram);
        }
        let (a, b) = (&alpha.source, &beta.source);
        let mut images = vec![0u32; a.size];
        let mut scratch = vec![u32::MAX; a.size];
        for orbit in orbits_of(a.size, &a.images) {
            let x = orbit[0];
            let target = alpha.map.images()[x as usize];
            let found = (0..b.size as u32).any(|y| {
                beta.map.images()[y as usize] == target && extend(a, b, x, y, &mut scratch, &orbit)
            });
            if !found {
                return Ok(None);
            }
            for &z in &orbit {
                images[z as usize] = scratch[z as usize];
            }
        }
        let l = self.wrap(a, b, FinMap::new(a.size, b.size, images)?)?;
        if FinSets.pre_compose(&l.map, &beta.map)? != alpha.map {
            return Err(Error::UniversalPropertyFails("a lift does not lift"));
        }
        Ok(Some(l))
    }
    /// For `alpha: A → C` and `beta: A → B`: on an orbit `P` of `B` with
    /// least point `x`, an equivariant `l` must send `beta(a)` to
    /// `alpha(a)` for each `a` with `beta(a) ∈ P`. If there is such an `a`
    /// (the least is taken), this fixes `l` on `P` (an equivariant map on
    /// `P` is fixed by one value), so the only candidate on `P` is the
    /// extension of `beta(a) ↦ alpha(a)`. Otherwise every consistent value
    /// of `x` is admissible, and the least is taken. So a colift exists iff
    /// the candidates exist and make `beta ; l = alpha`, which is then
    /// checked once. Cost: one pass over `A`, the extensions (`O(|B| · k)`),
    /// and the search of a consistent value on the orbits `beta` misses.
    fn colift(&self, alpha: &Equivariant, beta: &Equivariant) -> Result<Option<Equivariant>> {
        self.check_map(alpha)?;
        self.check_map(beta)?;
        if alpha.source != beta.source {
            return Err(Error::NotADiagram);
        }
        let (b, c) = (&beta.range, &alpha.range);
        let orbits = orbits_of(b.size, &b.images);
        // The orbit of each point of `B`, and the least point of `A` over
        // each orbit.
        let mut orbit_of = vec![0u32; b.size];
        for (j, orbit) in orbits.iter().enumerate() {
            for &z in orbit {
                orbit_of[z as usize] = j as u32;
            }
        }
        let mut over = vec![u32::MAX; orbits.len()];
        for (a, &z) in beta.map.images().iter().enumerate().rev() {
            over[orbit_of[z as usize] as usize] = a as u32;
        }
        let mut images = vec![0u32; b.size];
        let mut scratch = vec![u32::MAX; b.size];
        for (orbit, &a) in orbits.iter().zip(&over) {
            let found = if a == u32::MAX {
                (0..c.size as u32).any(|y| extend(b, c, orbit[0], y, &mut scratch, orbit))
            } else {
                let (z, w) = (
                    beta.map.images()[a as usize],
                    alpha.map.images()[a as usize],
                );
                extend(b, c, z, w, &mut scratch, orbit)
            };
            if !found {
                return Ok(None);
            }
            for &z in orbit {
                images[z as usize] = scratch[z as usize];
            }
        }
        let l = self.wrap(b, c, FinMap::new(b.size, c.size, images)?)?;
        if FinSets.pre_compose(&beta.map, &l.map)? != alpha.map {
            return Ok(None);
        }
        Ok(Some(l))
    }
}

/// `B^A` with `φ · g = σ_g⁻¹ ; φ ; σ_g` (see the module documentation).
impl CartesianClosed for GSets {
    /// An action by the proof in the module documentation, so the action
    /// is checked in debug builds only.
    fn exponential(&self, a: &GSet, b: &GSet) -> Result<GSet> {
        self.check(a)?;
        self.check(b)?;
        let size = FinSets.exponential(&a.size, &b.size)?;
        self.vertex(size, |i| {
            let inverse = as_map(a.size, &a.images[i].inverse())?;
            FinSets.exponential_on_morphisms(&inverse, &self.sigma(b, i)?)
        })
    }
    fn evaluation(&self, a: &GSet, b: &GSet) -> Result<Equivariant> {
        let exp = self.exponential(a, b)?;
        let product = self.direct_product(&[exp, Arc::clone(a)])?;
        let map = FinSets.evaluation(&a.size, &b.size)?;
        self.wrap(&product.vertex, b, map)
    }
    fn cartesian_lambda(
        &self,
        product: &ConeOf<Self>,
        b: &GSet,
        f: &Equivariant,
    ) -> Result<Equivariant> {
        self.check_cone(product)?;
        self.check(b)?;
        self.check_map(f)?;
        let [x, a] = match product.legs.as_slice() {
            [p, q] => [Arc::clone(&p.range), Arc::clone(&q.range)],
            legs => {
                return Err(Error::WrongLength {
                    what: "legs of a binary product",
                    expected: 2,
                    actual: legs.len(),
                });
            }
        };
        if f.source != product.vertex || f.range != *b {
            return Err(Error::NotADiagram);
        }
        let map = FinSets.cartesian_lambda(&Self::underlying(product), &b.size, &f.map)?;
        self.wrap(&x, &self.exponential(&a, b)?, map)
    }
    fn cartesian_lambda_elimination(
        &self,
        a: &GSet,
        b: &GSet,
        g: &Equivariant,
    ) -> Result<Equivariant> {
        self.check_map(g)?;
        if g.range != self.exponential(a, b)? {
            return Err(Error::NotADiagram);
        }
        let product = self.direct_product(&[Arc::clone(&g.source), Arc::clone(a)])?;
        let map = FinSets.cartesian_lambda_elimination(&a.size, &b.size, &g.map)?;
        self.wrap(&product.vertex, b, map)
    }
}

/// `Ω = 2` with the trivial action (see the module documentation).
impl HasSubobjectClassifier for GSets {
    fn subobject_classifier(&self) -> Result<GSet> {
        self.trivial(FinSets.subobject_classifier()?)
    }
    fn truth_morphism(&self) -> Result<Equivariant> {
        let map = FinSets.truth_morphism()?;
        self.wrap(&self.terminal_object()?, &self.subobject_classifier()?, map)
    }
    fn classifying_morphism(&self, m: &Equivariant) -> Result<Equivariant> {
        self.check_map(m)?;
        let map = FinSets.classifying_morphism(&m.map)?;
        self.wrap(&m.range, &self.subobject_classifier()?, map)
    }
    fn subobject(&self, chi: &Equivariant) -> Result<Equivariant> {
        self.check_map(chi)?;
        if chi.range != self.subobject_classifier()? {
            return Err(Error::NotADiagram);
        }
        let m = FinSets.subobject(&chi.map)?;
        self.invariant_subset(&chi.source, m)
    }
}

/// The Boolean algebra of invariant subsets, computed as subsets.
impl HasSubobjectLattice for GSets {
    fn top_subobject(&self, a: &GSet) -> Result<Equivariant> {
        self.check(a)?;
        Ok(self.identity_morphism(a))
    }
    fn bottom_subobject(&self, a: &GSet) -> Result<Equivariant> {
        self.check(a)?;
        let m = FinSets.bottom_subobject(&a.size)?;
        self.invariant_subset(a, m)
    }
    fn intersection_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        self.check_map(m)?;
        self.check_map(n)?;
        let s = FinSets.intersection_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn union_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        self.check_map(m)?;
        self.check_map(n)?;
        let s = FinSets.union_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn implication_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        self.check_map(m)?;
        self.check_map(n)?;
        let s = FinSets.implication_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn is_subobject_contained(&self, m: &Equivariant, n: &Equivariant) -> Result<bool> {
        self.check_map(m)?;
        self.check_map(n)?;
        FinSets.is_subobject_contained(&m.map, &n.map)
    }
}

/// The restriction `Res: G-sets → K-sets` along a subgroup `K ≤ G`: the
/// same sets, each generator `k_j` of `K` acting as the element `k_j ∈ G`
/// (evaluated on its straight-line program in the generators of `G`). If `ρ:
/// G → Sym(X)` is the action, the program of `k_j` evaluates to `ρ(k_j)`, so
/// the generators of `K` act by the homomorphism `ρ` restricted to `K`.
#[derive(Clone, Debug)]
pub struct Restriction {
    from: GSets,
    to: GSets,
    programs: Vec<InputGeneratorSlp>,
}

impl Restriction {
    /// Restriction from `from` (`G`) to `to` (`K`, of the same degree, each
    /// generator in `G`; [`Error::NotWellDefined`] otherwise).
    pub fn new(from: &GSets, to: &GSets) -> Result<Self> {
        if from.group.degree() != to.group.degree() {
            return Err(Error::NotWellDefined("subgroup (of another degree)"));
        }
        let programs = to
            .group
            .generators()
            .iter()
            .map(|k| from.program(k))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            from: from.clone(),
            to: to.clone(),
            programs,
        })
    }
}

impl Functor for Restriction {
    type Source = GSets;
    type Range = GSets;
    fn source_category(&self) -> &GSets {
        &self.from
    }
    fn range_category(&self) -> &GSets {
        &self.to
    }
    fn apply_object(&self, a: &GSet) -> Result<GSet> {
        self.from.check(a)?;
        let images = self
            .programs
            .iter()
            .map(|p| Ok(p.evaluate_on(a.size, &a.images)?))
            .collect::<Result<Vec<_>>>()?;
        self.to.proven(a.size, images)
    }
    fn apply_morphism(&self, f: &Equivariant) -> Result<Equivariant> {
        let (s, r) = (self.apply_object(&f.source)?, self.apply_object(&f.range)?);
        self.to.wrap(&s, &r, f.map.clone())
    }
}

/// The induction `Ind: K-sets → G-sets` along a subgroup `K ≤ G`, the left
/// adjoint of [`Restriction`]: `Ind X = X ×_K G`, with elements `(x, j)` for
/// `x ∈ X` and the right cosets `K r_j` (numbered `j |X| + x`), and `(x, j) ·
/// g = (x · k, j')` where `r_j ; g = k ; r_{j'}` with `k ∈ K`.
///
/// *An action (proof).* Write `k(j, g) = r_j ; g ; r_{j·g}⁻¹ ∈ K`, where
/// `K r_{j·g} = K r_j g`. Then `k(j, 1) = 1` and `k(j, g) ; k(j·g, h) = r_j ;
/// g ; h ; r_{j·g·h}⁻¹ = k(j, g ; h)`, so `((x, j) · g) · h = (x · k(j, g) ·
/// k(j·g, h), j·g·h) = (x, j) · (g ; h)`. The generators act by these
/// formulas, so the action is not checked again in release builds.
#[derive(Clone, Debug)]
pub struct Induction {
    from: GSets,
    to: GSets,
    /// The coset representatives `r_j` (`r_0` the identity).
    representatives: Vec<Permutation>,
    /// The search tree of the cosets: `r_j = r_p ; g_i` for `tree[j - 1] =
    /// (p, i)`.
    tree: Vec<(u32, u32)>,
    /// For generator `i` and coset `j`: `j'` and the program of `k` in the
    /// generators of `K`.
    table: Vec<Vec<(usize, InputGeneratorSlp)>>,
}

impl Induction {
    /// Induction from `from` (`K`) to `to` (`G`; [`Error::NotWellDefined`]
    /// unless `K ≤ G`), the cosets enumerated as by [`GSets::coset_space`]
    /// (the errors of `coset_space`, such as [`Error::LimitExceeded`] if the
    /// index exceeds `limit`).
    pub fn new(from: &GSets, to: &GSets, limit: usize) -> Result<Self> {
        let cosets = to.cosets(from.group.group(), limit)?;
        let reps = &cosets.representatives;
        let mut table = Vec::with_capacity(to.generator_count());
        for (g, next) in to.group.generators().iter().zip(&cosets.table) {
            let mut row = Vec::with_capacity(reps.len());
            for (r, &next) in reps.iter().zip(next) {
                let next = next as usize;
                // `k = r_j ; g ; r_{j'}⁻¹ ∈ K`.
                let k = r.compose(g)?.compose(&reps[next].inverse())?;
                row.push((next, from.program(&k)?));
            }
            table.push(row);
        }
        Ok(Self {
            from: from.clone(),
            to: to.clone(),
            representatives: cosets.representatives,
            tree: cosets.tree,
            table,
        })
    }
    /// The coset representatives `r_j`.
    pub fn representatives(&self) -> &[Permutation] {
        &self.representatives
    }
}

impl Functor for Induction {
    type Source = GSets;
    type Range = GSets;
    fn source_category(&self) -> &GSets {
        &self.from
    }
    fn range_category(&self) -> &GSets {
        &self.to
    }
    /// [`Error::TooLarge`] if `|X| · [G : K]` exceeds `u32::MAX`.
    fn apply_object(&self, a: &GSet) -> Result<GSet> {
        self.from.check(a)?;
        let m = self.representatives.len();
        let size = a
            .size
            .checked_mul(m)
            .filter(|&s| s <= MAX_SIZE)
            .ok_or(Error::TooLarge)?;
        let mut images = Vec::with_capacity(self.table.len());
        for row in &self.table {
            let mut out = vec![0u32; size];
            for (j, (next, program)) in row.iter().enumerate() {
                let k = program.evaluate_on(a.size, &a.images)?;
                // Below `size ≤ u32::MAX`.
                let offset = (next * a.size) as u32;
                for (slot, &kx) in out[j * a.size..(j + 1) * a.size].iter_mut().zip(k.images()) {
                    *slot = offset + kx;
                }
            }
            images.push(Permutation::new(out)?);
        }
        self.to.proven(size, images)
    }
    /// `(x, j) ↦ (f x, j)`.
    fn apply_morphism(&self, f: &Equivariant) -> Result<Equivariant> {
        let (s, r) = (self.apply_object(&f.source)?, self.apply_object(&f.range)?);
        let (n, n2) = (f.source.size, f.range.size);
        let images = (0..s.size)
            .map(|t| ((t / n.max(1)) * n2) as u32 + f.map.images()[t % n.max(1)])
            .collect();
        self.to.wrap(&s, &r, FinMap::new(s.size, r.size, images)?)
    }
}

/// The unit `η_X: X → Res Ind X`, `x ↦ (x, 0)` (the coset `K` itself).
#[derive(Clone, Debug)]
pub struct InductionUnit {
    identity: IdentityFunctor<GSets>,
    composite: Composite<Induction, Restriction>,
}

impl InductionUnit {
    /// [`Error::CategoryMismatch`] unless the restriction goes back from `G`
    /// to the `K` of the induction.
    pub fn new(induction: Induction, restriction: Restriction) -> Result<Self> {
        if restriction.to != induction.from {
            return Err(Error::CategoryMismatch);
        }
        Ok(Self {
            identity: IdentityFunctor(induction.from.clone()),
            composite: Composite::new(induction, restriction)?,
        })
    }
}

impl NaturalTransformation for InductionUnit {
    type SourceFunctor = IdentityFunctor<GSets>;
    type RangeFunctor = Composite<Induction, Restriction>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.identity
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.composite
    }
    fn component(&self, a: &GSet) -> Result<Equivariant> {
        let target = self.composite.apply_object(a)?;
        let images = (0..a.size as u32).collect();
        self.identity
            .0
            .wrap(a, &target, FinMap::new(a.size, target.size, images)?)
    }
}

/// The counit `ε_Y: Ind Res Y → Y`, `(y, j) ↦ y · r_j`.
#[derive(Clone, Debug)]
pub struct InductionCounit {
    identity: IdentityFunctor<GSets>,
    composite: Composite<Restriction, Induction>,
}

impl InductionCounit {
    /// [`Error::CategoryMismatch`] unless the induction goes back from `K`
    /// to the `G` of the restriction.
    pub fn new(restriction: Restriction, induction: Induction) -> Result<Self> {
        if induction.to != restriction.from {
            return Err(Error::CategoryMismatch);
        }
        Ok(Self {
            identity: IdentityFunctor(restriction.from.clone()),
            composite: Composite::new(restriction, induction)?,
        })
    }
}

impl NaturalTransformation for InductionCounit {
    type SourceFunctor = Composite<Restriction, Induction>;
    type RangeFunctor = IdentityFunctor<GSets>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.composite
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.identity
    }
    /// `y · r_j` along the search tree of the cosets: `r_j = r_p ; g_i`, so
    /// `y · r_j = (y · r_p) · g_i`, one lookup per element of `Ind Res Y`
    /// (instead of a straight-line program per coset).
    fn component(&self, a: &GSet) -> Result<Equivariant> {
        let g = &self.identity.0;
        let source = self.composite.apply_object(a)?;
        let induction = self.composite.second();
        let n = a.size;
        let mut images = Vec::with_capacity(source.size);
        images.extend(0..n as u32);
        for &(p, i) in &induction.tree {
            let start = p as usize * n;
            for x in start..start + n {
                let y = a.act(i as usize, images[x]);
                images.push(y);
            }
        }
        g.wrap(&source, a, FinMap::new(source.size, a.size, images)?)
    }
}
