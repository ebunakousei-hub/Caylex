//! The category of finite `G`-sets of a permutation group `G` (CAP's
//! `FinGSetsForCAP`, from my knowledge of it), computed with the
//! permutation-group engine of Caylex, never by listing the elements of `G`
//! except where a definition sums over them.
//!
//! **Conventions.** `G ≤ Sym(n)` is given by generators `g_1, …, g_k`, and
//! composition is that of the engine, diagrammatic (`p ; q`, first `p`). A
//! `G`-set is a functor `BG → FinSet` (see `caylex_fincat::DeloopedGroup`):
//! a set `0..m` with a permutation `σ_i` for each generator, such that `g_i ↦
//! σ_i` extends to a homomorphism, checked by `|⟨(g_i, σ_i)⟩| = |G|`. So `G`
//! acts on the right, `x · (g ; h) = (x · g) · h`. A morphism is an
//! equivariant map, `f(x · g_i) = f(x) · g_i` for every generator (the
//! generators generate `G`, so this is equivariance for all of `G`).
//!
//! **Limits and colimits** are those of the underlying finite sets, with the
//! action of each generator on the vertex the universal morphism of the
//! cone twisted by it ([`crate::FinSets`]): for a product, `σ_i^P =
//! ⟨π_j ; σ_i^{X_j}⟩`; for a coproduct, `[σ_i^{X_j} ; ι_j]`; equalizers,
//! fiber products, coequalizers and pushouts likewise. By the uniqueness of
//! universal morphisms these are the actions of the generators of a
//! homomorphism and the legs are equivariant (as for C-sets, see
//! `copresheaves`); the vertex is checked again as a `G`-set anyway. The
//! forgetful functor creates limits and colimits, so a cone of `G`-sets is
//! universal iff its underlying cone is.
//!
//! **A topos.** The exponential `B^A` is the set of all maps `A → B` (as
//! numbered by [`crate::FinSets`]) with `(φ · g)(x) = φ(x · g⁻¹) · g`, that
//! is `φ · g = σ_g⁻¹ ; φ ; σ_g`; the evaluation `(φ, x) ↦ φ(x)` is
//! equivariant and the transposes are those of finite sets. The subobject
//! classifier is `2` with the trivial action: a subobject of `A` is an
//! invariant subset, and an equivariant `A → 2` is constant on orbits, the
//! indicator of an invariant subset. The subobjects form a Boolean algebra
//! (the complement of an invariant subset is invariant).
//!
//! **Hom-sets.** An equivariant map is determined by its values on one
//! point `x` of each orbit; a value `y` extends (along the Schreier graph of
//! the orbit, `f(x · g_i) = f(x) · g_i`) iff the extension is consistent,
//! that is iff `Stab(x) ⊆ Stab(y)`. [`FiniteHomSets::morphisms`] lists the
//! consistent choices, orbit by orbit.
//!
//! **Group theory.** Orbits; the stabilizer `Stab(x) ≤ G`, from the graph
//! `⟨(g_i, σ_i)⟩ ≅ G` (its point stabilizer at `x` projects isomorphically
//! onto `Stab_G(x)`); the fixed points `X^H` of a subgroup; the coset space
//! `H\G` (right cosets `H r`, acted on by `H r · g = H (r ; g)`); the orbit
//! decomposition `X ≅ ⊔_j Stab(x_j)\G`; the number of orbits by Burnside's
//! lemma; and restriction and induction along a subgroup `K ≤ G`, with the
//! unit and counit of `Ind ⊣ Res`.
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::functor::{Functor, NaturalTransformation};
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
use std::sync::Arc;

/// A finite `G`-set: `0..size` with the permutation of each generator,
/// checked to define an action ([`GSets::gset`]).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GAction {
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
        self.group.degree() == other.group.degree()
            && self.group.generators() == other.group.generators()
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
/// increasing, ordered by their least point.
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

    /// The `G`-set on `0..size` in which generator `i` acts by `images[i]`;
    /// [`Error::FinCat`] (`NotAHomomorphism`) unless `g_i ↦ images[i]`
    /// extends to a homomorphism `G → Sym(size)`.
    pub fn gset(&self, size: usize, images: Vec<Permutation>) -> Result<GSet> {
        self.group.action(size, images.clone())?;
        Ok(Arc::new(GAction { size, images }))
    }
    /// `G` acting on `0..n` by its own permutations.
    pub fn natural(&self) -> GSet {
        Arc::new(GAction {
            size: self.group.degree(),
            images: self.group.generators().to_vec(),
        })
    }
    /// `0..size` with the trivial action.
    pub fn trivial(&self, size: usize) -> Result<GSet> {
        let id = Permutation::identity(size)?;
        Ok(Arc::new(GAction {
            size,
            images: vec![id; self.generator_count()],
        }))
    }
    /// The equivariant map with these images ([`Error::NotWellDefined`] if it
    /// is not equivariant, the errors of [`FinMap::new`] if it is not a map).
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
    fn is_equivariant(&self, f: &Equivariant) -> bool {
        let m = f.map.images();
        (0..self.generator_count()).all(|i| {
            (0..f.source.size as u32)
                .all(|x| m[f.source.act(i, x) as usize] == f.range.act(i, m[x as usize]))
        })
    }
    fn check(&self, a: &GSet) -> Result<()> {
        if a.images.len() != self.generator_count() || a.images.iter().any(|p| p.degree() != a.size)
        {
            return Err(Error::NotWellDefined("G-set (of another group)"));
        }
        Ok(())
    }
    /// The map wrapped as an equivariant map, after checking (the
    /// constructions produce equivariant maps by uniqueness; this is the
    /// check of [`GSets::equivariant`]).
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
    /// The `G`-set on `0..size` whose generator `i` acts by `act(i)`, a map
    /// of `0..size` (the universal morphism of a twisted cone), checked.
    fn vertex(&self, size: usize, mut act: impl FnMut(usize) -> Result<FinMap>) -> Result<GSet> {
        let images = (0..self.generator_count())
            .map(|i| Ok(Permutation::new(act(i)?.images().to_vec())?))
            .collect::<Result<Vec<_>>>()?;
        self.gset(size, images)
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
    /// The common source and range of a non-empty parallel family.
    fn parallel(&self, morphisms: &[Equivariant]) -> Result<(GSet, GSet)> {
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
    pub fn is_transitive(&self, a: &GSet) -> Result<bool> {
        Ok(self.orbits(a)?.len() == 1)
    }
    /// The graph `⟨(g_i, σ_i)⟩ ≤ Sym(n + size)`, isomorphic to `G` by the
    /// first projection, with the base of `G` first (a base of it, as the
    /// projection is injective).
    fn graph(&self, a: &GAction) -> Result<PermutationGroup> {
        let n = self.group.degree();
        let pairs = self
            .group
            .generators()
            .iter()
            .zip(&a.images)
            .map(|(g, x)| {
                let mut joined = g.images().to_vec();
                joined.extend(x.images().iter().map(|&y| y + n as u32));
                Ok(Permutation::new(joined)?)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(PermutationGroup::with_base(
            n + a.size,
            pairs,
            self.group.group().base(),
        )?)
    }
    /// `Stab_G(x) ≤ G`, as a subgroup of `Sym(n)`: the point stabilizer of
    /// `n + x` in the graph of the action, projected onto the first `n`
    /// points (the projection is an isomorphism onto `G`, so it maps the
    /// stabilizer onto `Stab_G(x)`).
    pub fn stabilizer(&self, a: &GSet, x: u32) -> Result<PermutationGroup> {
        self.check(a)?;
        if x as usize >= a.size {
            return Err(Error::OutOfRange {
                what: "point of a G-set",
                index: x as usize,
            });
        }
        let n = self.group.degree();
        let graph = self.graph(a)?;
        let stab = graph.point_stabilizer(n as u32 + x)?;
        let generators = stab
            .generators()
            .map(|p| Ok(Permutation::new(p.images()[..n].to_vec())?))
            .collect::<Result<Vec<_>>>()?;
        Ok(PermutationGroup::new(n, generators)?)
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
    /// a straight-line program for `g` (polynomial in `n`, never in `|G|`).
    pub fn act(&self, a: &GSet, g: &Permutation) -> Result<Permutation> {
        self.check(a)?;
        Ok(self.program(g)?.evaluate_on(a.size, &a.images)?)
    }
    /// The fixed points `a^H = {x : x · h = x for all h ∈ H}` of a subgroup
    /// `H ≤ G` (given by generators; [`Error::NotWellDefined`] unless `H ≤
    /// G`): those fixed by its generators.
    pub fn fixed_points(&self, a: &GSet, subgroup: &PermutationGroup) -> Result<Vec<u32>> {
        self.check(a)?;
        let actions = subgroup
            .generators()
            .map(|h| self.act(a, h))
            .collect::<Result<Vec<_>>>()?;
        Ok((0..a.size as u32)
            .filter(|&x| actions.iter().all(|p| p.images()[x as usize] == x))
            .collect())
    }
    /// The marks `|a^H|` of the given subgroups.
    pub fn marks(&self, a: &GSet, subgroups: &[PermutationGroup]) -> Result<Vec<usize>> {
        subgroups
            .iter()
            .map(|h| Ok(self.fixed_points(a, h)?.len()))
            .collect()
    }
    /// The right cosets `H\G = {H r}` of a subgroup `H ≤ G` as a transitive
    /// `G`-set (`H r · g = H (r ; g)`), with a representative of each coset,
    /// the first the identity. The cosets are found by a breadth-first
    /// search from `H`, each identified by its lexicographically least
    /// element ([`PermutationGroup::right_coset`]); [`Error::NotWellDefined`]
    /// unless `H ≤ G`, [`Error::LimitExceeded`] if the index exceeds
    /// `limit`.
    pub fn coset_space(
        &self,
        subgroup: &PermutationGroup,
        limit: usize,
    ) -> Result<(GSet, Vec<Permutation>)> {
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
        let key = |r: &Permutation| -> Result<Vec<u32>> {
            Ok(subgroup
                .right_coset(r.clone())?
                .canonical_representative()
                .images()
                .to_vec())
        };
        let identity = Permutation::identity(g.degree())?;
        let mut reps = vec![identity.clone()];
        let mut seen = HashMap::from([(key(&identity)?, 0usize)]);
        let k = self.generator_count();
        let mut table = vec![Vec::with_capacity(index); k];
        let mut at = 0;
        while at < reps.len() {
            for (i, s) in self.group.generators().iter().enumerate() {
                let t = reps[at].compose(s)?;
                let id = key(&t)?;
                let next = match seen.get(&id) {
                    Some(&j) => j,
                    None => {
                        seen.insert(id, reps.len());
                        reps.push(t);
                        reps.len() - 1
                    }
                };
                table[i].push(next as u32);
            }
            at += 1;
        }
        if reps.len() != index {
            return Err(Error::UniversalPropertyFails(
                "the coset enumeration did not find the index of the subgroup",
            ));
        }
        let images = table
            .into_iter()
            .map(|t| Ok(Permutation::new(t)?))
            .collect::<Result<Vec<_>>>()?;
        Ok((self.gset(index, images)?, reps))
    }
    /// The orbits of `a` with their least points and stabilizers.
    pub fn orbit_decomposition(&self, a: &GSet) -> Result<Vec<Orbit>> {
        self.orbits(a)?
            .into_iter()
            .map(|points| {
                let representative = points[0];
                Ok(Orbit {
                    stabilizer: self.stabilizer(a, representative)?,
                    representative,
                    points,
                })
            })
            .collect()
    }
    /// The orbit–stabilizer map `Stab(x)\G → a`, `Stab(x) r ↦ x · r`: an
    /// equivariant injection onto the orbit of `x` (checked: equivariant by
    /// [`GSets::equivariant`], injective by the engine's coset key).
    pub fn orbit_map(&self, a: &GSet, x: u32, limit: usize) -> Result<Equivariant> {
        let stab = self.stabilizer(a, x)?;
        let (cosets, reps) = self.coset_space(&stab, limit)?;
        let images = reps
            .iter()
            .map(|r| Ok(self.act(a, r)?.images()[x as usize]))
            .collect::<Result<Vec<_>>>()?;
        self.equivariant(&cosets, a, images)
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

    /// The equivariant map on the orbit of `x` with `x ↦ y`, extended along
    /// the generators, or `None` if the extension is inconsistent (iff
    /// `Stab(x) ⊄ Stab(y)`); `out[z]` for `z` in the orbit.
    fn extend(
        &self,
        a: &GAction,
        b: &GAction,
        x: u32,
        y: u32,
        out: &mut [u32],
        orbit: &[u32],
    ) -> bool {
        for &z in orbit {
            out[z as usize] = u32::MAX;
        }
        out[x as usize] = y;
        let mut queue = vec![x];
        let mut at = 0;
        while at < queue.len() {
            let z = queue[at];
            at += 1;
            for i in 0..self.generator_count() {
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
    /// An isomorphism `a ≅ b`, or `None`: orbits are matched greedily, each
    /// orbit of `a` to an unused orbit of `b` of the same size into which
    /// its least point extends equivariantly (an equivariant map between
    /// transitive `G`-sets of the same size is onto, hence bijective;
    /// isomorphism of orbits is an equivalence relation, so greedy matching
    /// is complete).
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
                    if self.extend(a, b, orbit[0], y, &mut out, orbit) {
                        used[j] = true;
                        continue 'orbits;
                    }
                }
            }
            return Ok(None);
        }
        Ok(Some(self.equivariant(a, b, out)?))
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
    fn pre_compose(&self, f: &Equivariant, g: &Equivariant) -> Result<Equivariant> {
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
    fn is_well_defined_object(&self, a: &GSet) -> bool {
        self.check(a).is_ok() && self.group.action(a.size, a.images.clone()).is_ok()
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
                if self.extend(a, b, orbit[0], y, &mut scratch, orbit) {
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
            .map(|(l, x)| self.wrap(&vertex, x, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &GSet,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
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
            .map(|(l, x)| self.wrap(x, &vertex, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &GSet,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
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
            legs: vec![self.wrap(&vertex, &x, e)?],
            vertex,
        })
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Equivariant],
        equalizer: &ConeOf<Self>,
        tau: &Equivariant,
    ) -> Result<Equivariant> {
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
            legs: vec![self.wrap(&y, &vertex, q)?],
            vertex,
        })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Equivariant],
        coequalizer: &ConeOf<Self>,
        tau: &Equivariant,
    ) -> Result<Equivariant> {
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
            .map(|(l, f)| self.wrap(&vertex, &f.source, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Equivariant],
        fiber_product: &ConeOf<Self>,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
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
            .map(|(l, f)| self.wrap(&f.range, &vertex, l))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Equivariant],
        pushout: &ConeOf<Self>,
        tau: &[Equivariant],
    ) -> Result<Equivariant> {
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
        FinSets.is_monomorphism(&f.map)
    }
    fn is_epimorphism(&self, f: &Equivariant) -> Result<bool> {
        FinSets.is_epimorphism(&f.map)
    }
    fn is_isomorphism(&self, f: &Equivariant) -> Result<bool> {
        FinSets.is_isomorphism(&f.map)
    }
    fn inverse(&self, f: &Equivariant) -> Result<Equivariant> {
        let map = FinSets.inverse(&f.map)?;
        self.wrap(&f.range, &f.source, map)
    }
}

impl GSets {
    /// The `G`-set on the invariant subset embedded by `m: S ↪ A` (a map of
    /// finite sets whose image is invariant), with its embedding: `σ_i^S`
    /// is the lift of `m ; σ_i^A` along `m`.
    fn invariant_subset(&self, a: &GSet, m: FinMap) -> Result<Equivariant> {
        let vertex = self.vertex(m.source(), |i| {
            let alpha = FinSets.pre_compose(&m, &self.sigma(a, i)?)?;
            FinSets
                .lift(&alpha, &m)?
                .ok_or(Error::UniversalPropertyFails(
                    "a subset of a G-set is not invariant",
                ))
        })?;
        self.wrap(&vertex, a, m)
    }
}

/// The image of an equivariant map is an invariant subset.
impl HasImages for GSets {
    fn image_factorization(
        &self,
        f: &Equivariant,
    ) -> Result<ImageFactorization<GSet, Equivariant>> {
        let im = FinSets.image_factorization(&f.map)?;
        let embedding = self.invariant_subset(&f.range, im.embedding)?;
        Ok(ImageFactorization {
            coastriction: self.wrap(&f.source, &embedding.source, im.coastriction)?,
            image: Arc::clone(&embedding.source),
            embedding,
        })
    }
}

/// Lifts and colifts of finite sets need not be equivariant; these search
/// the equivariant maps instead (by [`FiniteHomSets::morphisms`]).
impl HasLifts for GSets {
    fn lift(&self, alpha: &Equivariant, beta: &Equivariant) -> Result<Option<Equivariant>> {
        if alpha.range != beta.range {
            return Err(Error::NotADiagram);
        }
        Ok(self
            .morphisms(&alpha.source, &beta.source, usize::MAX)?
            .into_iter()
            .find(|l| {
                FinSets
                    .pre_compose(&l.map, &beta.map)
                    .is_ok_and(|c| c == alpha.map)
            }))
    }
    fn colift(&self, alpha: &Equivariant, beta: &Equivariant) -> Result<Option<Equivariant>> {
        if alpha.source != beta.source {
            return Err(Error::NotADiagram);
        }
        Ok(self
            .morphisms(&beta.range, &alpha.range, usize::MAX)?
            .into_iter()
            .find(|l| {
                FinSets
                    .pre_compose(&beta.map, &l.map)
                    .is_ok_and(|c| c == alpha.map)
            }))
    }
}

/// `B^A` with `φ · g = σ_g⁻¹ ; φ ; σ_g` (see the module documentation).
impl CartesianClosed for GSets {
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
        let map = FinSets.classifying_morphism(&m.map)?;
        self.wrap(&m.range, &self.subobject_classifier()?, map)
    }
    fn subobject(&self, chi: &Equivariant) -> Result<Equivariant> {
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
        Ok(self.identity_morphism(a))
    }
    fn bottom_subobject(&self, a: &GSet) -> Result<Equivariant> {
        let m = FinSets.bottom_subobject(&a.size)?;
        self.invariant_subset(a, m)
    }
    fn intersection_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        let s = FinSets.intersection_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn union_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        let s = FinSets.union_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn implication_subobject(&self, m: &Equivariant, n: &Equivariant) -> Result<Equivariant> {
        let s = FinSets.implication_subobject(&m.map, &n.map)?;
        self.invariant_subset(&m.range, s)
    }
    fn is_subobject_contained(&self, m: &Equivariant, n: &Equivariant) -> Result<bool> {
        FinSets.is_subobject_contained(&m.map, &n.map)
    }
}

/// The restriction `Res: G-sets → K-sets` along a subgroup `K ≤ G`: the
/// same sets, each generator `k_j` of `K` acting as the element `k_j ∈ G`
/// (evaluated on its straight-line program in the generators of `G`).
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
        self.to.gset(a.size, images)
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
#[derive(Clone, Debug)]
pub struct Induction {
    from: GSets,
    to: GSets,
    /// The coset representatives `r_j` (`r_0` the identity).
    representatives: Vec<Permutation>,
    /// For generator `i` and coset `j`: `j'` and the program of `k` in the
    /// generators of `K`.
    table: Vec<Vec<(usize, InputGeneratorSlp)>>,
}

impl Induction {
    /// Induction from `from` (`K`) to `to` (`G`; [`Error::NotWellDefined`]
    /// unless `K ≤ G`), the cosets enumerated by [`GSets::coset_space`]
    /// (`Error::LimitExceeded` if the index exceeds `limit`).
    pub fn new(from: &GSets, to: &GSets, limit: usize) -> Result<Self> {
        let (cosets, reps) = to.coset_space(from.group.group(), limit)?;
        let mut table = Vec::with_capacity(to.generator_count());
        for (i, g) in to.group.generators().iter().enumerate() {
            let mut row = Vec::with_capacity(reps.len());
            for (j, r) in reps.iter().enumerate() {
                let next = cosets.act(i, j as u32) as usize;
                // `k = r_j ; g ; r_{j'}⁻¹ ∈ K`.
                let k = r.compose(g)?.compose(&reps[next].inverse())?;
                row.push((next, from.program(&k)?));
            }
            table.push(row);
        }
        Ok(Self {
            from: from.clone(),
            to: to.clone(),
            representatives: reps,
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
    fn apply_object(&self, a: &GSet) -> Result<GSet> {
        self.from.check(a)?;
        let m = self.representatives.len();
        let size = a.size.checked_mul(m).ok_or(Error::TooLarge)?;
        let mut images = Vec::with_capacity(self.table.len());
        for row in &self.table {
            let mut out = vec![0u32; size];
            for (j, (next, program)) in row.iter().enumerate() {
                let k = program.evaluate_on(a.size, &a.images)?;
                for x in 0..a.size {
                    out[j * a.size + x] = (next * a.size) as u32 + k.images()[x];
                }
            }
            images.push(Permutation::new(out)?);
        }
        self.to.gset(size, images)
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
    identity: crate::functor::IdentityFunctor<GSets>,
    composite: crate::functor::Composite<Induction, Restriction>,
}

impl InductionUnit {
    pub fn new(induction: Induction, restriction: Restriction) -> Result<Self> {
        Ok(Self {
            identity: crate::functor::IdentityFunctor(induction.from.clone()),
            composite: crate::functor::Composite::new(induction, restriction)?,
        })
    }
}

impl NaturalTransformation for InductionUnit {
    type SourceFunctor = crate::functor::IdentityFunctor<GSets>;
    type RangeFunctor = crate::functor::Composite<Induction, Restriction>;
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
    identity: crate::functor::IdentityFunctor<GSets>,
    composite: crate::functor::Composite<Restriction, Induction>,
}

impl InductionCounit {
    pub fn new(restriction: Restriction, induction: Induction) -> Result<Self> {
        Ok(Self {
            identity: crate::functor::IdentityFunctor(restriction.from.clone()),
            composite: crate::functor::Composite::new(restriction, induction)?,
        })
    }
}

impl NaturalTransformation for InductionCounit {
    type SourceFunctor = crate::functor::Composite<Restriction, Induction>;
    type RangeFunctor = crate::functor::IdentityFunctor<GSets>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.composite
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.identity
    }
    fn component(&self, a: &GSet) -> Result<Equivariant> {
        let g = &self.identity.0;
        let source = self.composite.apply_object(a)?;
        let induction = self.composite.second();
        let mut images = Vec::with_capacity(source.size);
        for r in induction.representatives() {
            let p = g.act(a, r)?;
            images.extend(p.images().iter().copied());
        }
        g.wrap(&source, a, FinMap::new(source.size, a.size, images)?)
    }
}
