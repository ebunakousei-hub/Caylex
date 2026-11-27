//! A finite category (a `caylex_fincat::ValidatedFinCat`) as a computable
//! category: objects and morphisms are their indices. Its limits are found
//! by the search of [`crate::search`] and its colimits by the same search
//! in the opposite category, so each construction returns the universal
//! cone or [`Error::DoesNotExist`].
//!
//! The search runs on the indices themselves: morphisms are equal iff their
//! indices are, composites are read from the composition table, and each
//! hom-set is a slice of an index built once by [`FiniteCategory::new`]:
//! the morphisms out of each object sorted by range, and into each object
//! sorted by source. `Hom(a, b)` is found by binary search in the shorter
//! of the two lists, and the column `T ↦ Hom(T, b)` the search reads for
//! each object of a diagram in one pass over the morphisms into `b`.
use crate::category::{Category, FiniteHomSets, FiniteObjects, Opposite};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject,
};
use crate::search::{self, ConeCondition, Model};
use caylex_fincat::ValidatedFinCat;
use std::fmt;
use std::sync::Arc;

#[derive(Clone)]
pub struct FiniteCategory {
    category: Arc<ValidatedFinCat>,
    homs: Arc<HomIndex>,
}

/// The morphisms with one end fixed, sorted by the other end (their key)
/// and increasing within a key: those of the object `x` are
/// `sorted[starts[x]..starts[x + 1]]`, and the run of key `y` among them
/// is a hom-set.
struct Runs {
    sorted: Vec<u32>,
    keys: Vec<u32>,
    starts: Vec<usize>,
}

impl Runs {
    /// `lists(x)` is increasing for every object `x`.
    fn new<'a>(objects: u32, lists: impl Fn(u32) -> &'a [u32], key: impl Fn(u32) -> u32) -> Self {
        let mut sorted = Vec::new();
        let mut starts = Vec::with_capacity(objects as usize + 1);
        for x in 0..objects {
            let begin = sorted.len();
            starts.push(begin);
            sorted.extend_from_slice(lists(x));
            // Stable, so increasing within a key.
            sorted[begin..].sort_by_key(|&f| key(f));
        }
        starts.push(sorted.len());
        let keys = sorted.iter().map(|&f| key(f)).collect();
        Self {
            sorted,
            keys,
            starts,
        }
    }

    fn len(&self, x: u32) -> usize {
        self.starts[x as usize + 1] - self.starts[x as usize]
    }

    /// The morphisms of `x` with key `y`.
    fn run(&self, x: u32, y: u32) -> &[u32] {
        let (begin, end) = (self.starts[x as usize], self.starts[x as usize + 1]);
        let keys = &self.keys[begin..end];
        let lo = keys.partition_point(|&k| k < y);
        let hi = lo + keys[lo..].partition_point(|&k| k == y);
        &self.sorted[begin + lo..begin + hi]
    }

    /// The runs of `x` by key, in one pass: `column[y]` has key `y`.
    fn column(&self, x: u32, objects: u32) -> Vec<&[u32]> {
        let mut column = vec![&[][..]; objects as usize];
        let (mut begin, end) = (self.starts[x as usize], self.starts[x as usize + 1]);
        while begin < end {
            let key = self.keys[begin];
            let run = begin + self.keys[begin..end].partition_point(|&k| k == key);
            column[key as usize] = &self.sorted[begin..run];
            begin = run;
        }
        column
    }
}

/// The hom-sets of a finite category, as runs of the morphisms out of each
/// object (keyed by range) and into each object (keyed by source).
struct HomIndex {
    out: Runs,
    into: Runs,
    /// The position of each morphism in its hom-set.
    position: Vec<u32>,
}

impl HomIndex {
    fn new(c: &ValidatedFinCat) -> Self {
        let o = c.object_count() as u32;
        let out = Runs::new(o, |a| c.leaving(a), |f| c.cod(f));
        let into = Runs::new(o, |b| c.arriving(b), |f| c.dom(f));
        let mut position = vec![0; c.morphism_count()];
        for (i, &f) in out.sorted.iter().enumerate() {
            let earlier =
                i > 0 && c.dom(out.sorted[i - 1]) == c.dom(f) && out.keys[i - 1] == out.keys[i];
            if earlier {
                position[f as usize] = position[out.sorted[i - 1] as usize] + 1;
            }
        }
        Self {
            out,
            into,
            position,
        }
    }

    /// `Hom(a, b)`, increasing, from the shorter of the lists out of `a`
    /// and into `b`.
    fn hom(&self, a: u32, b: u32) -> &[u32] {
        if self.out.len(a) <= self.into.len(b) {
            self.out.run(a, b)
        } else {
            self.into.run(b, a)
        }
    }
}

impl FiniteCategory {
    /// The category with its hom-set index (`O(m log m)` time and `O(m)`
    /// space for `m` morphisms).
    pub fn new(category: Arc<ValidatedFinCat>) -> Self {
        let homs = Arc::new(HomIndex::new(&category));
        Self { category, homs }
    }
    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    /// `Hom(a, b)`, increasing.
    fn hom(&self, a: u32, b: u32) -> &[u32] {
        self.homs.hom(a, b)
    }
    fn op(&self) -> Opposite<Self> {
        Opposite(self.clone())
    }
}

impl PartialEq for FiniteCategory {
    /// The index is a function of the category.
    fn eq(&self, other: &Self) -> bool {
        self.category == other.category
    }
}

impl fmt::Debug for FiniteCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FiniteCategory")
            .field("category", &self.category)
            .finish_non_exhaustive()
    }
}

impl Category for FiniteCategory {
    type Object = u32;
    type Morphism = u32;
    fn source(&self, &f: &u32) -> u32 {
        self.category.dom(f)
    }
    fn range(&self, &f: &u32) -> u32 {
        self.category.cod(f)
    }
    fn identity_morphism(&self, &a: &u32) -> u32 {
        self.category.identity(a)
    }
    fn pre_compose(&self, &f: &u32, &g: &u32) -> Result<u32> {
        self.category.then(f, g).ok_or(Error::NotComposable)
    }
    fn is_equal_for_morphisms(&self, f: &u32, g: &u32) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, &a: &u32) -> bool {
        (a as usize) < self.category.object_count()
    }
    fn is_well_defined_morphism(&self, &f: &u32) -> bool {
        (f as usize) < self.category.morphism_count()
    }
}

impl FiniteHomSets for FiniteCategory {
    /// `Hom(a, b)` in increasing order, from the index.
    fn morphisms(&self, &a: &u32, &b: &u32, limit: usize) -> Result<Vec<u32>> {
        if !self.is_well_defined_object(&a) || !self.is_well_defined_object(&b) {
            return Err(Error::NotWellDefined("object"));
        }
        let hom = self.hom(a, b);
        if hom.len() > limit {
            return Err(Error::LimitExceeded { limit });
        }
        Ok(hom.to_vec())
    }
}

impl FiniteObjects for FiniteCategory {
    fn objects(&self) -> Vec<u32> {
        (0..self.category.object_count() as u32).collect()
    }
}

/// The category's indices as the search sees them, in the category
/// (`op == false`) or in its opposite.
struct View<'a> {
    category: &'a ValidatedFinCat,
    homs: &'a HomIndex,
    op: bool,
}

impl Model for View<'_> {
    fn object_count(&self) -> u32 {
        self.category.object_count() as u32
    }
    fn hom(&self, a: u32, b: u32) -> &[u32] {
        if self.op {
            self.homs.hom(b, a)
        } else {
            self.homs.hom(a, b)
        }
    }
    fn column(&self, b: u32) -> Vec<&[u32]> {
        let o = self.object_count();
        if self.op {
            self.homs.out.column(b, o)
        } else {
            self.homs.into.column(b, o)
        }
    }
    fn position(&self, f: u32) -> u32 {
        self.homs.position[f as usize]
    }
    fn arriving_count(&self, b: u32) -> usize {
        if self.op {
            self.category.leaving(b).len()
        } else {
            self.category.arriving(b).len()
        }
    }
    fn compose(&self, f: u32, g: u32) -> Result<u32> {
        let (first, second) = if self.op { (g, f) } else { (f, g) };
        self.category
            .then(first, second)
            .ok_or(Error::NotComposable)
    }
}

/// The category or its opposite, where a construction is searched.
trait Side: Category<Object = u32, Morphism = u32> {
    fn view(&self) -> View<'_>;
}
impl Side for FiniteCategory {
    fn view(&self) -> View<'_> {
        View {
            category: &self.category,
            homs: &self.homs,
            op: false,
        }
    }
}
impl Side for Opposite<FiniteCategory> {
    fn view(&self) -> View<'_> {
        View {
            category: &self.0.category,
            homs: &self.0.homs,
            op: true,
        }
    }
}

fn objects_defined<S: Side>(side: &S, objects: &[u32]) -> Result<()> {
    if objects.iter().all(|a| side.is_well_defined_object(a)) {
        Ok(())
    } else {
        Err(Error::NotWellDefined("object"))
    }
}
fn morphisms_defined<S: Side>(side: &S, morphisms: &[u32]) -> Result<()> {
    if morphisms.iter().all(|f| side.is_well_defined_morphism(f)) {
        Ok(())
    } else {
        Err(Error::NotWellDefined("morphism"))
    }
}

/// The first limit for `condition` (see [`crate::search`]), or
/// [`Error::DoesNotExist`] naming `what`.
fn limit<S: Side>(
    side: &S,
    condition: &ConeCondition<u32, u32>,
    what: &'static str,
) -> Result<ConeOf<S>> {
    search::find_limit(&side.view(), condition)?
        .map(|(vertex, legs)| Cone { vertex, legs })
        .ok_or(Error::DoesNotExist(what))
}

/// The `u: test → vertex` with `u ; legs[i] = tau[i]`, or
/// [`Error::NotACone`].
fn universal<S: Side>(side: &S, cone: &ConeOf<S>, test: u32, tau: &[u32]) -> Result<u32> {
    objects_defined(side, &[cone.vertex, test])?;
    morphisms_defined(side, &cone.legs)?;
    morphisms_defined(side, tau)?;
    if tau.len() != cone.legs.len() {
        return Err(Error::NotACone);
    }
    search::universal_in(&side.view(), cone.vertex, &cone.legs, test, tau)?.ok_or(Error::NotACone)
}

fn terminal<S: Side>(side: &S, what: &'static str) -> Result<u32> {
    limit(side, &ConeCondition::terminal(), what).map(|cone| cone.vertex)
}
fn product<S: Side>(side: &S, factors: &[u32], what: &'static str) -> Result<ConeOf<S>> {
    objects_defined(side, factors)?;
    limit(side, &ConeCondition::product(factors), what)
}
fn equalizer<S: Side>(side: &S, morphisms: &[u32], what: &'static str) -> Result<ConeOf<S>> {
    morphisms_defined(side, morphisms)?;
    limit(side, &ConeCondition::equalizer(side, morphisms)?, what)
}
fn into_equalizer<S: Side>(side: &S, morphisms: &[u32], cone: &ConeOf<S>, tau: u32) -> Result<u32> {
    morphisms_defined(side, morphisms)?;
    morphisms_defined(side, &[tau])?;
    if !ConeCondition::equalizer(side, morphisms)?.is_cone(side, &[tau]) {
        return Err(Error::NotACone);
    }
    universal(side, cone, side.source(&tau), &[tau])
}
fn fiber_product<S: Side>(side: &S, diagram: &[u32], what: &'static str) -> Result<ConeOf<S>> {
    morphisms_defined(side, diagram)?;
    limit(side, &ConeCondition::fiber_product(side, diagram)?, what)
}
fn into_fiber_product<S: Side>(
    side: &S,
    diagram: &[u32],
    cone: &ConeOf<S>,
    tau: &[u32],
) -> Result<u32> {
    morphisms_defined(side, diagram)?;
    morphisms_defined(side, tau)?;
    if !ConeCondition::fiber_product(side, diagram)?.is_cone(side, tau) {
        return Err(Error::NotACone);
    }
    universal(side, cone, side.source(&tau[0]), tau)
}

impl HasTerminalObject for FiniteCategory {
    fn terminal_object(&self) -> Result<u32> {
        terminal(self, "terminal object")
    }
    fn universal_morphism_into_terminal_object(&self, &t: &u32, &a: &u32) -> Result<u32> {
        let cone = Cone {
            vertex: t,
            legs: Vec::new(),
        };
        universal(self, &cone, a, &[])
    }
}
impl HasInitialObject for FiniteCategory {
    fn initial_object(&self) -> Result<u32> {
        terminal(&self.op(), "initial object")
    }
    fn universal_morphism_from_initial_object(&self, &i: &u32, &a: &u32) -> Result<u32> {
        let cone = Cone {
            vertex: i,
            legs: Vec::new(),
        };
        universal(&self.op(), &cone, a, &[])
    }
}
impl HasDirectProducts for FiniteCategory {
    fn direct_product(&self, factors: &[u32]) -> Result<ConeOf<Self>> {
        product(self, factors, "direct product")
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        &test: &u32,
        tau: &[u32],
    ) -> Result<u32> {
        universal(self, product, test, tau)
    }
}
impl HasCoproducts for FiniteCategory {
    fn coproduct(&self, cofactors: &[u32]) -> Result<ConeOf<Self>> {
        product(&self.op(), cofactors, "coproduct")
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        &test: &u32,
        tau: &[u32],
    ) -> Result<u32> {
        universal(&self.op(), coproduct, test, tau)
    }
}
impl HasEqualizers for FiniteCategory {
    fn equalizer(&self, morphisms: &[u32]) -> Result<ConeOf<Self>> {
        equalizer(self, morphisms, "equalizer")
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[u32],
        equalizer: &ConeOf<Self>,
        &tau: &u32,
    ) -> Result<u32> {
        into_equalizer(self, morphisms, equalizer, tau)
    }
}
impl HasCoequalizers for FiniteCategory {
    fn coequalizer(&self, morphisms: &[u32]) -> Result<ConeOf<Self>> {
        equalizer(&self.op(), morphisms, "coequalizer")
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[u32],
        coequalizer: &ConeOf<Self>,
        &tau: &u32,
    ) -> Result<u32> {
        into_equalizer(&self.op(), morphisms, coequalizer, tau)
    }
}
impl HasFiberProducts for FiniteCategory {
    fn fiber_product(&self, diagram: &[u32]) -> Result<ConeOf<Self>> {
        fiber_product(self, diagram, "fiber product")
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[u32],
        fiber_product: &ConeOf<Self>,
        tau: &[u32],
    ) -> Result<u32> {
        into_fiber_product(self, diagram, fiber_product, tau)
    }
}
impl HasPushouts for FiniteCategory {
    fn pushout(&self, diagram: &[u32]) -> Result<ConeOf<Self>> {
        fiber_product(&self.op(), diagram, "pushout")
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[u32],
        pushout: &ConeOf<Self>,
        tau: &[u32],
    ) -> Result<u32> {
        into_fiber_product(&self.op(), diagram, pushout, tau)
    }
}

impl crate::hom_structure::HasHomomorphismStructure for FiniteCategory {
    type Values = FinSets;
    fn hom_structure_category(&self) -> &FinSets {
        &FinSets
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    /// `|Hom(a, b)|`, from the index.
    fn hom_structure_on_objects(&self, &a: &u32, &b: &u32) -> Result<usize> {
        if !self.is_well_defined_object(&a) || !self.is_well_defined_object(&b) {
            return Err(Error::NotWellDefined("object"));
        }
        Ok(self.hom(a, b).len())
    }
    /// `h ↦ alpha ; h ; beta` on the positions in the increasing hom-sets,
    /// read from the index.
    fn hom_structure_on_morphisms(&self, &alpha: &u32, &beta: &u32) -> Result<FinMap> {
        let c = &self.category;
        if !self.is_well_defined_morphism(&alpha) || !self.is_well_defined_morphism(&beta) {
            return Err(Error::NotWellDefined("morphism"));
        }
        let from = self.hom(c.cod(alpha), c.dom(beta));
        let to = self.hom(c.dom(alpha), c.cod(beta)).len();
        let images = from
            .iter()
            .map(|&h| {
                let composite = c
                    .then(alpha, h)
                    .and_then(|ah| c.then(ah, beta))
                    .ok_or(Error::NotComposable)?;
                Ok(self.homs.position[composite as usize])
            })
            .collect::<Result<Vec<u32>>>()?;
        Ok(FinMap::raw(from.len(), to, images))
    }
    /// The position of `f` in its increasing hom-set.
    fn interpret_morphism(&self, &f: &u32) -> Result<FinMap> {
        if !self.is_well_defined_morphism(&f) {
            return Err(Error::NotWellDefined("morphism"));
        }
        let c = &self.category;
        let size = self.hom(c.dom(f), c.cod(f)).len();
        Ok(FinMap::raw(1, size, vec![self.homs.position[f as usize]]))
    }
    fn interpret_as_morphism(&self, &a: &u32, &b: &u32, x: &FinMap) -> Result<u32> {
        let size = self.hom_structure_on_objects(&a, &b)?;
        if x.source() != 1 || x.range() != size {
            return Err(Error::NotADiagram);
        }
        Ok(self.hom(a, b)[x.images()[0] as usize])
    }
}

impl crate::structure::HasLifts for FiniteCategory {
    /// The least `l` in `Hom(A, B)` with `l ; beta = alpha`, read from the
    /// composition table: what `hom_structure::derived::lift` finds, as the
    /// lift of finite sets it takes is the least position `l` with
    /// `H(id_A, beta)(l) = ν(alpha)`, positions are increasing in the
    /// index, and in one hom-set they are equal iff the morphisms are.
    /// [`Error::NotWellDefined`] unless `alpha` and `beta` are morphisms,
    /// [`Error::NotADiagram`] unless they share their range.
    fn lift(&self, &alpha: &u32, &beta: &u32) -> Result<Option<u32>> {
        let c = &self.category;
        if !self.is_well_defined_morphism(&alpha) || !self.is_well_defined_morphism(&beta) {
            return Err(Error::NotWellDefined("morphism"));
        }
        if c.cod(alpha) != c.cod(beta) {
            return Err(Error::NotADiagram);
        }
        Ok(self
            .hom(c.dom(alpha), c.dom(beta))
            .iter()
            .copied()
            .find(|&l| c.then(l, beta) == Some(alpha)))
    }
    /// The least `l` in `Hom(B, C)` with `beta ; l = alpha`, as for
    /// [`HasLifts::lift`](crate::HasLifts::lift) ([`Error::NotADiagram`]
    /// unless `alpha` and `beta` share their source).
    fn colift(&self, &alpha: &u32, &beta: &u32) -> Result<Option<u32>> {
        let c = &self.category;
        if !self.is_well_defined_morphism(&alpha) || !self.is_well_defined_morphism(&beta) {
            return Err(Error::NotWellDefined("morphism"));
        }
        if c.dom(alpha) != c.dom(beta) {
            return Err(Error::NotADiagram);
        }
        Ok(self
            .hom(c.cod(beta), c.cod(alpha))
            .iter()
            .copied()
            .find(|&l| c.then(beta, l) == Some(alpha)))
    }
}
