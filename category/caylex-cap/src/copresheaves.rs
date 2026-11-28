//! The category `[C, FinSet]` of `C`-sets over a finite category `C`
//! (functors to finite sets, `caylex_fincat::Copresheaf`), with natural
//! transformations as morphisms. It is a topos; here it gets every finite
//! limit and colimit, computed pointwise from [`FinSets`].
//!
//! **Pointwise construction.** Let `D` be a finite diagram of `C`-sets
//! (factors, a parallel pair, a cospan, …) with a limit `(L_c, λ^c)` in
//! `FinSets` of the diagram `D(c)` at each object `c`. A morphism `s: c → d`
//! of `C` acts on `L` by the universal morphism `L(s): L_c → L_d` of the
//! cone `λ_i^c ; D_i(s)` (the legs at `c` followed by the diagram's action
//! of `s`; for a product, `L(s) = ⟨π_i ; X_i(s)⟩`), so that
//! `L(s) ; λ_i^d = λ_i^c ; D_i(s)`. Then:
//! - `L` is a functor: `id` and `L(s) ; L(t)` satisfy the defining
//!   equations of `L(id)` and `L(s ; t)`, and the legs `λ^d` are jointly
//!   monic (a limit cone), so they are equal;
//! - each `λ_i` is natural: its square at `s` is the defining equation;
//! - a cone `τ_i: T → D_i` of `C`-sets factors through `L` uniquely: at
//!   each `c` the factorisation `u_c` exists and is unique in `FinSets`, and
//!   the `u_c` are natural, since `u_c ; L(s)` and `T(s) ; u_d` both give
//!   `τ_i^c ; D_i(s)` after `λ_i^d`.
//!
//! Colimits are dual: `s` acts on the colimit `Q` by the universal morphism
//! `Q(s): Q_c → Q_d` from `Q_c` of the cocone `D_i(s) ; ι_i^d`.
//!
//! **Generators.** Only the members of a generating set `S` of `C`
//! ([`ValidatedFinCat::generating_set`]) act by universal morphisms; every
//! other morphism `s_1 ; … ; s_k` acts by `L(s_1) ; … ; L(s_k)`, composed as
//! `Copresheaf::extend` does. This is the same functor, element for
//! element: by functoriality (above) `L(s_1 ; … ; s_k)` is that composite.
//! A universal morphism in `FinSets` costs a pass over the cone and its
//! test morphisms (a binary search per element for an equalizer or fiber
//! product), a composite one lookup per element.
//!
//! **Checks.** The vertex is built with `Copresheaf::new`, which checks
//! functoriality on a generating set (the relations of `C` among the
//! generators' actions) in every build. Universal morphisms are built with
//! [`NaturalMap::new`], which checks naturality: their cone is the caller's
//! and need not be a limit. The legs of a computed (co)limit are natural by
//! the defining equations of the generators' actions (above), so their
//! naturality is checked in debug builds only (`NaturalMap::proven`), and
//! so is that of an inverse.
//!
//! **Cost.** For a (co)limit with `n_c` elements at `c`: the `FinSets`
//! cones at every object, `|S|` universal morphisms in `FinSets` (each on
//! the cone at one object), `Σ_f n_{dom f}` lookups for the other
//! morphisms, and the functoriality check, `Σ_f |S ∩ out(cod f)| ·
//! n_{dom f}` lookups. No map of an input `C`-set is copied; the diagram's
//! components are, once per object, because `FinSets` takes its maps by
//! value. (Before, each of the `m` morphisms of `C` paid a universal
//! morphism, and copies of its maps and of the diagram at its codomain.)
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::presheaf_topos::ExponentialCache;
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

/// An object of [`Copresheaves`].
pub type CSet = Arc<Copresheaf>;

fn same_set(a: &CSet, b: &CSet) -> bool {
    Arc::ptr_eq(a, b) || a == b
}
fn same_category(a: &Arc<ValidatedFinCat>, b: &Arc<ValidatedFinCat>) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// A natural transformation between `C`-sets, checked on construction.
#[derive(Clone, Debug, PartialEq)]
pub struct NaturalMap {
    source: CSet,
    range: CSet,
    /// `components[c][x]` is the image of `x ∈ X(c)`.
    components: Vec<Vec<u32>>,
}

impl NaturalMap {
    /// Checks shapes, ranges and naturality (on a generating set).
    pub fn new(source: CSet, range: CSet, components: Vec<Vec<u32>>) -> Result<Self> {
        if !same_category(source.category(), range.category()) {
            return Err(Error::CategoryMismatch);
        }
        if !source.is_natural(&range, &components) {
            return Err(Error::NotWellDefined("natural transformation"));
        }
        Ok(Self {
            source,
            range,
            components,
        })
    }
    /// A natural map whose naturality holds by proof; every caller states
    /// the proof. Debug builds check it as [`Self::new`] does (the tests
    /// exercise the proofs), release builds skip the pass.
    pub(crate) fn proven(source: CSet, range: CSet, components: Vec<Vec<u32>>) -> Self {
        debug_assert!(
            same_category(source.category(), range.category())
                && source.is_natural(&range, &components),
            "a natural map by proof is not natural"
        );
        Self {
            source,
            range,
            components,
        }
    }
    pub fn components(&self) -> &[Vec<u32>] {
        &self.components
    }
    /// The source `C`-set.
    pub fn source(&self) -> &CSet {
        &self.source
    }
    /// The range `C`-set.
    pub fn range(&self) -> &CSet {
        &self.range
    }
    /// The component at `c` as a map of finite sets.
    pub fn component(&self, c: u32) -> FinMap {
        FinMap::raw(
            self.source.size(c),
            self.range.size(c),
            self.components[c as usize].clone(),
        )
    }
}

/// The category of `C`-sets over a finite category `C`. The exponentials
/// list natural maps, at most `limit` per hom-set ([`Copresheaves::new`]
/// sets [`Copresheaves::DEFAULT_LIMIT`], [`Copresheaves::with_limit`]
/// another; [`Copresheaves::hom_limit`]). It keeps the exponentials it
/// computed last, shared by its clones (see `presheaf_topos`).
#[derive(Clone, Debug)]
pub struct Copresheaves {
    category: Arc<ValidatedFinCat>,
    limit: usize,
    exponentials: ExponentialCache,
}

/// Two categories of `C`-sets are the same when their `C` is (the limit
/// of the exponentials and the cache do not change the category).
impl PartialEq for Copresheaves {
    fn eq(&self, other: &Self) -> bool {
        same_category(&self.category, &other.category)
    }
}

/// The shapes of the finite limits and colimits, each computed pointwise by
/// its counterpart in [`FinSets`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Product,
    Coproduct,
    Equalizer,
    Coequalizer,
    FiberProduct,
    Pushout,
}

impl Shape {
    /// Whether the legs leave the vertex (a limit) rather than enter it (a
    /// colimit).
    fn is_limit(self) -> bool {
        matches!(self, Self::Product | Self::Equalizer | Self::FiberProduct)
    }
}

/// A diagram of `C`-sets of a given shape, seen at each object of `C`.
/// Its far ends (the `C`-sets the legs go to, or come from) are passed
/// alongside: the factors, the source of a parallel pair (equalizer) or
/// its range (coequalizer), the sources of a cospan or the ranges of a
/// span.
struct Pointwise {
    shape: Shape,
    /// `morphisms[c][i]` is the component at `c` of the `i`-th morphism of
    /// the diagram (none for products and coproducts).
    morphisms: Vec<Vec<FinMap>>,
}

impl Pointwise {
    /// The diagram's components at each object, copied once (as `FinMap`s
    /// for `FinSets`).
    fn new(shape: Shape, diagram: &[NaturalMap], objects: u32) -> Self {
        let morphisms = (0..objects)
            .map(|c| diagram.iter().map(|m| m.component(c)).collect())
            .collect();
        Self { shape, morphisms }
    }

    /// The (co)limit in `FinSets` of the diagram at `c`, with far ends
    /// `ends`.
    fn cone_at(&self, c: u32, ends: &[CSet]) -> Result<ConeOf<FinSets>> {
        let sizes = || ends.iter().map(|x| x.size(c)).collect::<Vec<_>>();
        let morphisms = &self.morphisms[c as usize];
        match self.shape {
            Shape::Product => FinSets.direct_product(&sizes()),
            Shape::Coproduct => FinSets.coproduct(&sizes()),
            Shape::Equalizer => FinSets.equalizer(morphisms),
            Shape::Coequalizer => FinSets.coequalizer(morphisms),
            Shape::FiberProduct => FinSets.fiber_product(morphisms),
            Shape::Pushout => FinSets.pushout(morphisms),
        }
    }

    /// The universal morphism in `FinSets` at `c` of the (co)cone `tau`
    /// with vertex `test`: into the limit `cone` (from `test`), or from the
    /// colimit `cone` (to `test`).
    fn universal_at(
        &self,
        c: u32,
        cone: &ConeOf<FinSets>,
        test: usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        let morphisms = &self.morphisms[c as usize];
        let single = || match tau {
            [t] => Ok(t),
            _ => Err(Error::WrongLength {
                what: "test morphisms",
                expected: 1,
                actual: tau.len(),
            }),
        };
        match self.shape {
            Shape::Product => FinSets.universal_morphism_into_direct_product(cone, &test, tau),
            Shape::Coproduct => FinSets.universal_morphism_from_coproduct(cone, &test, tau),
            Shape::Equalizer => {
                FinSets.universal_morphism_into_equalizer(morphisms, cone, single()?)
            }
            Shape::Coequalizer => {
                FinSets.universal_morphism_from_coequalizer(morphisms, cone, single()?)
            }
            Shape::FiberProduct => {
                FinSets.universal_morphism_into_fiber_product(morphisms, cone, tau)
            }
            Shape::Pushout => FinSets.universal_morphism_from_pushout(morphisms, cone, tau),
        }
    }
}

/// `leg ; then`, for `then` a map into `0..range`.
fn followed_by(leg: &FinMap, then: &[u32], range: usize) -> FinMap {
    FinMap::raw(
        leg.source(),
        range,
        leg.images().iter().map(|&y| then[y as usize]).collect(),
    )
}

/// `first ; leg`, for `first` a map into the source of `leg`.
fn preceded_by(first: &[u32], leg: &FinMap) -> FinMap {
    FinMap::raw(
        first.len(),
        leg.range(),
        first.iter().map(|&y| leg.apply(y)).collect(),
    )
}

impl Copresheaves {
    /// The bound on the natural maps listed for an exponential, by default.
    pub const DEFAULT_LIMIT: usize = 1 << 16;
    pub fn new(category: Arc<ValidatedFinCat>) -> Self {
        Self {
            category,
            limit: Self::DEFAULT_LIMIT,
            exponentials: ExponentialCache::default(),
        }
    }
    /// The same category, listing at most `limit` natural maps per hom-set
    /// for an exponential (with an empty cache of exponentials).
    pub fn with_limit(self, limit: usize) -> Self {
        Self {
            limit,
            exponentials: ExponentialCache::default(),
            ..self
        }
    }
    /// The bound on the natural maps listed for an exponential.
    pub fn hom_limit(&self) -> usize {
        self.limit
    }
    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    pub(crate) fn exponentials(&self) -> &ExponentialCache {
        &self.exponentials
    }
    fn objects(&self) -> u32 {
        self.category.object_count() as u32
    }
    pub(crate) fn check(&self, x: &CSet) -> Result<()> {
        if same_category(x.category(), &self.category) {
            Ok(())
        } else {
            Err(Error::CategoryMismatch)
        }
    }
    /// The natural map `source → range` with components `component(c)`.
    fn natural(
        &self,
        source: &CSet,
        range: &CSet,
        component: impl Fn(u32) -> Result<FinMap>,
    ) -> Result<NaturalMap> {
        let components = (0..self.objects())
            .map(|c| component(c).map(|m| m.into_images()))
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(Arc::clone(source), Arc::clone(range), components)
    }

    /// The `C`-set with the given sets in which the `i`-th member of the
    /// generating set acts by `actions[i]`, and every other morphism by the
    /// composite of their maps along a word: the morphisms are reached
    /// breadth-first from the identities, `x = e ; s` acting by `X(e)`
    /// followed by `X(s)`. This is `Copresheaf::extend`, without copying the
    /// generators' maps or checking their shapes before `Copresheaf::new`
    /// checks every map's; `Copresheaf::new` checks functoriality (the
    /// relations of `C` among the generators' maps) in every build.
    fn extend(&self, sizes: Vec<usize>, actions: Vec<Vec<u32>>) -> Result<CSet> {
        let k = &*self.category;
        let mut maps: Vec<Option<Vec<u32>>> = vec![None; k.morphism_count()];
        let mut queue = Vec::with_capacity(k.morphism_count());
        for c in 0..self.objects() {
            let id = k.identity(c);
            maps[id as usize] = Some((0..sizes[c as usize] as u32).collect());
            queue.push(id);
        }
        for (&s, map) in k.generating_set().iter().zip(actions) {
            maps[s as usize] = Some(map);
            queue.push(s);
        }
        let mut head = 0;
        while let Some(&e) = queue.get(head) {
            head += 1;
            for &s in k.generators_leaving(k.cod(e)) {
                let x = k.then(e, s).expect("a generator leaving the codomain") as usize;
                if maps[x].is_none() {
                    let first = maps[e as usize].as_deref().expect("reached");
                    let then = maps[s as usize].as_deref().expect("a generator's");
                    let composite = first.iter().map(|&p| then[p as usize]).collect();
                    maps[x] = Some(composite);
                    queue.push(x as u32);
                }
            }
        }
        // A generating set reaches every morphism; one left out keeps an
        // empty map, which `Copresheaf::new` rejects unless it is the only
        // map out of an empty set.
        let maps = maps.into_iter().map(Option::unwrap_or_default).collect();
        Ok(Arc::new(Copresheaf::new(
            Arc::clone(&self.category),
            sizes,
            maps,
        )?))
    }

    /// The limit of `diagram`, pointwise (the limit side; see the module
    /// documentation): the limit cone `λ^c` in `FinSets` at each object,
    /// and each generator `s: c → d` acting by the universal morphism into
    /// the limit at `d` of the cone `λ_i^c ; D_i(s)` from `L_c`.
    fn limit(&self, diagram: &Pointwise, ends: &[CSet]) -> Result<ConeOf<Self>> {
        debug_assert!(diagram.shape.is_limit());
        let cones = self.cones(diagram, ends)?;
        self.assemble(diagram.shape, ends, cones, |cones, (c, d), s| {
            let tau: Vec<FinMap> = cones[c]
                .legs
                .iter()
                .zip(ends)
                .map(|(leg, x)| followed_by(leg, x.map(s), x.size(d as u32)))
                .collect();
            diagram.universal_at(d as u32, &cones[d], cones[c].vertex, &tau)
        })
    }

    /// The colimit of `diagram`, pointwise (the colimit side, dual to
    /// [`Self::limit`]): the colimit cocone `ι^c` in `FinSets` at each
    /// object, and each generator `s: c → d` acting by the universal
    /// morphism from the colimit at `c` of the cocone `D_i(s) ; ι_i^d` to
    /// `Q_d`.
    fn colimit(&self, diagram: &Pointwise, ends: &[CSet]) -> Result<ConeOf<Self>> {
        debug_assert!(!diagram.shape.is_limit());
        let cones = self.cones(diagram, ends)?;
        self.assemble(diagram.shape, ends, cones, |cones, (c, d), s| {
            let tau: Vec<FinMap> = ends
                .iter()
                .zip(&cones[d].legs)
                .map(|(x, leg)| preceded_by(x.map(s), leg))
                .collect();
            diagram.universal_at(c as u32, &cones[c], cones[d].vertex, &tau)
        })
    }

    /// The (co)limit in `FinSets` of the diagram at every object.
    fn cones(&self, diagram: &Pointwise, ends: &[CSet]) -> Result<Vec<ConeOf<FinSets>>> {
        (0..self.objects())
            .map(|c| diagram.cone_at(c, ends))
            .collect()
    }

    /// The vertex, with the sets `cones[c].vertex` and each generator
    /// `s: c → d` acting by `action(cones, (c, d), s)`, extended to every
    /// morphism by [`Self::extend`]; and the legs, with components the legs
    /// of `cones` (to or from `ends`).
    fn assemble(
        &self,
        shape: Shape,
        ends: &[CSet],
        cones: Vec<ConeOf<FinSets>>,
        action: impl Fn(&[ConeOf<FinSets>], (usize, usize), u32) -> Result<FinMap>,
    ) -> Result<ConeOf<Self>> {
        let k = &*self.category;
        let actions = k
            .generating_set()
            .iter()
            .map(|&s| {
                let ends = (k.dom(s) as usize, k.cod(s) as usize);
                action(&cones, ends, s).map(|m| m.into_images())
            })
            .collect::<Result<Vec<_>>>()?;
        let vertex = self.extend(cones.iter().map(|cone| cone.vertex).collect(), actions)?;
        // The legs' components, object by object, each cone dropped once
        // copied.
        let mut components: Vec<Vec<Vec<u32>>> = (0..ends.len())
            .map(|_| Vec::with_capacity(cones.len()))
            .collect();
        for cone in cones {
            for (leg, component) in cone.legs.into_iter().zip(&mut components) {
                component.push(leg.into_images());
            }
        }
        // Natural by the defining equation of each generator's action,
        // `L(s) ; λ_i^d = λ_i^c ; D_i(s)` (limits) or `ι_i^c ; Q(s) =
        // D_i(s) ; ι_i^d` (colimits): it is the naturality square of the leg
        // at `s`, and naturality on a generating set suffices.
        let legs = components
            .into_iter()
            .zip(ends)
            .map(|(components, end)| {
                let (vertex, end) = (Arc::clone(&vertex), Arc::clone(end));
                if shape.is_limit() {
                    NaturalMap::proven(vertex, end, components)
                } else {
                    NaturalMap::proven(end, vertex, components)
                }
            })
            .collect();
        Ok(Cone { vertex, legs })
    }

    /// The universal morphism of the (co)cone `tau` with vertex `test` into
    /// (limits) or from (colimits) `cone`, componentwise: at each `c` the
    /// universal morphism in `FinSets` from `test(c)` into `cone` at `c` (or
    /// from it to `test(c)`), checked natural (`cone` is the caller's). The
    /// test morphisms must have the far ends of the legs of `cone` and the
    /// common end `test` ([`Error::NotACone`] otherwise).
    fn universal(
        &self,
        diagram: &Pointwise,
        cone: &ConeOf<Self>,
        test: &CSet,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        self.check(test)?;
        self.check(&cone.vertex)?;
        if tau.len() != cone.legs.len() {
            return Err(Error::WrongLength {
                what: "test morphisms",
                expected: cone.legs.len(),
                actual: tau.len(),
            });
        }
        let limit = diagram.shape.is_limit();
        let fits = |(t, leg): (&NaturalMap, &NaturalMap)| {
            if limit {
                same_set(&t.source, test) && same_set(&t.range, &leg.range)
            } else {
                same_set(&t.range, test) && same_set(&t.source, &leg.source)
            }
        };
        if !tau.iter().zip(&cone.legs).all(fits) {
            return Err(Error::NotACone);
        }
        let (source, range) = if limit {
            (test, &cone.vertex)
        } else {
            (&cone.vertex, test)
        };
        self.natural(source, range, |c| {
            let at = Cone {
                vertex: cone.vertex.size(c),
                legs: cone.legs.iter().map(|l| l.component(c)).collect(),
            };
            let tau: Vec<FinMap> = tau.iter().map(|t| t.component(c)).collect();
            diagram.universal_at(c, &at, test.size(c), &tau)
        })
    }
}

impl Category for Copresheaves {
    type Object = CSet;
    type Morphism = NaturalMap;
    fn source(&self, f: &NaturalMap) -> CSet {
        Arc::clone(&f.source)
    }
    fn range(&self, f: &NaturalMap) -> CSet {
        Arc::clone(&f.range)
    }
    fn identity_morphism(&self, a: &CSet) -> NaturalMap {
        NaturalMap {
            source: Arc::clone(a),
            range: Arc::clone(a),
            components: (0..self.objects())
                .map(|c| (0..a.size(c) as u32).collect())
                .collect(),
        }
    }
    fn pre_compose(&self, f: &NaturalMap, g: &NaturalMap) -> Result<NaturalMap> {
        if !same_set(&f.range, &g.source) {
            return Err(Error::NotComposable);
        }
        Ok(NaturalMap {
            source: Arc::clone(&f.source),
            range: Arc::clone(&g.range),
            components: f
                .components
                .iter()
                .zip(&g.components)
                .map(|(a, b)| a.iter().map(|&x| b[x as usize]).collect())
                .collect(),
        })
    }
    fn is_equal_for_morphisms(&self, f: &NaturalMap, g: &NaturalMap) -> bool {
        same_set(&f.source, &g.source)
            && same_set(&f.range, &g.range)
            && f.components == g.components
    }
    fn is_well_defined_object(&self, a: &CSet) -> bool {
        same_category(a.category(), &self.category)
    }
    fn is_well_defined_morphism(&self, f: &NaturalMap) -> bool {
        self.is_well_defined_object(&f.source)
            && self.is_well_defined_object(&f.range)
            && f.source.is_natural(&f.range, &f.components)
    }
}

impl FiniteHomSets for Copresheaves {
    /// The natural transformations, by the search of
    /// `Copresheaf::homomorphisms`.
    fn morphisms(&self, a: &CSet, b: &CSet, limit: usize) -> Result<Vec<NaturalMap>> {
        self.check(a)?;
        self.check(b)?;
        let found = a.homomorphisms(b, limit).map_err(|e| match e {
            caylex_fincat::Error::LimitExceeded { limit, .. } => Error::LimitExceeded { limit },
            e => Error::FinCat(e),
        })?;
        Ok(found
            .into_iter()
            .map(|components| NaturalMap {
                source: Arc::clone(a),
                range: Arc::clone(b),
                components,
            })
            .collect())
    }
}

impl HasTerminalObject for Copresheaves {
    fn terminal_object(&self) -> Result<CSet> {
        Ok(Arc::new(Copresheaf::terminal(Arc::clone(&self.category))))
    }
    fn universal_morphism_into_terminal_object(&self, t: &CSet, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        self.natural(a, t, |c| {
            FinSets.universal_morphism_into_terminal_object(&t.size(c), &a.size(c))
        })
    }
}

impl HasInitialObject for Copresheaves {
    fn initial_object(&self) -> Result<CSet> {
        let k = &self.category;
        Ok(Arc::new(Copresheaf::new(
            Arc::clone(k),
            vec![0; k.object_count()],
            vec![Vec::new(); k.morphism_count()],
        )?))
    }
    fn universal_morphism_from_initial_object(&self, i: &CSet, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        self.natural(i, a, |c| {
            FinSets.universal_morphism_from_initial_object(&i.size(c), &a.size(c))
        })
    }
}

/// `(Π X_i)(c) = Π X_i(c)` (tuples numbered as in `FinSets`), `s` acting
/// by `⟨π_i ; X_i(s)⟩`, the projections pointwise. A universal morphism is
/// `u_c = ⟨τ_i^c⟩` at each `c`.
impl HasDirectProducts for Copresheaves {
    fn direct_product(&self, factors: &[CSet]) -> Result<ConeOf<Self>> {
        factors.iter().try_for_each(|x| self.check(x))?;
        let diagram = Pointwise::new(Shape::Product, &[], self.objects());
        self.limit(&diagram, factors)
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &CSet,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        if tau.iter().any(|t| !same_set(&t.source, test)) {
            return Err(Error::NotACone);
        }
        let diagram = Pointwise::new(Shape::Product, &[], self.objects());
        self.universal(&diagram, product, test, tau)
    }
}

/// `(∐ X_i)(c) = ∐ X_i(c)` (the summands one after another), `s` acting
/// by `[X_i(s) ; ι_i]`, the injections pointwise. A universal morphism is
/// `u_c = [τ_i^c]` at each `c`.
impl HasCoproducts for Copresheaves {
    fn coproduct(&self, cofactors: &[CSet]) -> Result<ConeOf<Self>> {
        cofactors.iter().try_for_each(|x| self.check(x))?;
        let diagram = Pointwise::new(Shape::Coproduct, &[], self.objects());
        self.colimit(&diagram, cofactors)
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &CSet,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        if tau.iter().any(|t| !same_set(&t.range, test)) {
            return Err(Error::NotACone);
        }
        let diagram = Pointwise::new(Shape::Coproduct, &[], self.objects());
        self.universal(&diagram, coproduct, test, tau)
    }
}

/// The common source and range of a non-empty parallel family.
fn parallel(morphisms: &[NaturalMap]) -> Result<(CSet, CSet)> {
    let first = morphisms.first().ok_or(Error::NotParallel)?;
    if morphisms
        .iter()
        .any(|f| !same_set(&f.source, &first.source) || !same_set(&f.range, &first.range))
    {
        return Err(Error::NotParallel);
    }
    Ok((Arc::clone(&first.source), Arc::clone(&first.range)))
}

/// `Eq(f_j)(c) = Eq(f_j^c) ⊆ X(c)` (in increasing order), `s` acting by
/// the restriction of `X(s)`: the universal morphism of `e^c ; X(s)` into
/// `Eq(f_j^d)`, which exists because `e^c ; X(s) ; f_j^d = e^c ; f_j^c ;
/// Y(s)` is the same for every `j`. A universal morphism is the
/// corestriction of `τ` at each `c`.
impl HasEqualizers for Copresheaves {
    fn equalizer(&self, morphisms: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let (x, _) = parallel(morphisms)?;
        self.check(&x)?;
        let diagram = Pointwise::new(Shape::Equalizer, morphisms, self.objects());
        self.limit(&diagram, &[x])
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[NaturalMap],
        equalizer: &ConeOf<Self>,
        tau: &NaturalMap,
    ) -> Result<NaturalMap> {
        parallel(morphisms)?;
        let diagram = Pointwise::new(Shape::Equalizer, morphisms, self.objects());
        let tau = std::slice::from_ref(tau);
        self.universal(&diagram, equalizer, &tau[0].source, tau)
    }
}

/// `Coeq(f_j)(c) = Y(c)/~` (classes numbered by least element), `s` acting
/// by `[y] ↦ [Y(s) y]`: the universal morphism from `Coeq(f_j^c)` of
/// `Y(s) ; q^d`, which exists because `f_j^c ; Y(s) ; q^d = X(s) ; f_j^d ;
/// q^d` is the same for every `j`. A universal morphism is the factorisation
/// of `τ` through the classes at each `c`.
impl HasCoequalizers for Copresheaves {
    fn coequalizer(&self, morphisms: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let (_, y) = parallel(morphisms)?;
        self.check(&y)?;
        let diagram = Pointwise::new(Shape::Coequalizer, morphisms, self.objects());
        self.colimit(&diagram, &[y])
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[NaturalMap],
        coequalizer: &ConeOf<Self>,
        tau: &NaturalMap,
    ) -> Result<NaturalMap> {
        parallel(morphisms)?;
        let diagram = Pointwise::new(Shape::Coequalizer, morphisms, self.objects());
        let tau = std::slice::from_ref(tau);
        self.universal(&diagram, coequalizer, &tau[0].range, tau)
    }
}

/// `(A_1 ×_B … ×_B A_k)(c)`: the tuples with `f_1^c(x_1) = … = f_k^c(x_k)`
/// (in lexicographic order), `s` acting by `(x_i) ↦ (A_i(s) x_i)`, again a
/// tuple over `B(s)` of the common value. A universal morphism is `u_c(t) =
/// (τ_i^c t)` at each `c`.
impl HasFiberProducts for Copresheaves {
    fn fiber_product(&self, diagram: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| !same_set(&f.range, &first.range)) {
            return Err(Error::NotADiagram);
        }
        let ends: Vec<CSet> = diagram.iter().map(|f| Arc::clone(&f.source)).collect();
        ends.iter().try_for_each(|x| self.check(x))?;
        let points = Pointwise::new(Shape::FiberProduct, diagram, self.objects());
        self.limit(&points, &ends)
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[NaturalMap],
        fiber_product: &ConeOf<Self>,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        let test = tau.first().map(|t| &t.source).ok_or(Error::NotACone)?;
        if tau.iter().any(|t| !same_set(&t.source, test)) {
            return Err(Error::NotACone);
        }
        let points = Pointwise::new(Shape::FiberProduct, diagram, self.objects());
        self.universal(&points, fiber_product, test, tau)
    }
}

/// `(B_1 ⊔_A … ⊔_A B_k)(c) = ∐ B_i(c)` modulo `f_i^c(a) ~ f_j^c(a)`
/// (classes numbered by least element), `s` acting by `[b] ↦ [B_i(s) b]`
/// for `b ∈ B_i(c)`. A universal morphism is the factorisation of `[τ_i^c]`
/// through the classes at each `c`.
impl HasPushouts for Copresheaves {
    fn pushout(&self, diagram: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| !same_set(&f.source, &first.source)) {
            return Err(Error::NotADiagram);
        }
        let ends: Vec<CSet> = diagram.iter().map(|f| Arc::clone(&f.range)).collect();
        ends.iter().try_for_each(|x| self.check(x))?;
        let points = Pointwise::new(Shape::Pushout, diagram, self.objects());
        self.colimit(&points, &ends)
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[NaturalMap],
        pushout: &ConeOf<Self>,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        let test = tau.first().map(|t| &t.range).ok_or(Error::NotACone)?;
        if tau.iter().any(|t| !same_set(&t.range, test)) {
            return Err(Error::NotACone);
        }
        let points = Pointwise::new(Shape::Pushout, diagram, self.objects());
        self.universal(&points, pushout, test, tau)
    }
}

/// Whether `images`, a map into `0..range`, is injective; `seen` is
/// scratch space.
fn injective(images: &[u32], range: usize, seen: &mut Vec<bool>) -> bool {
    if images.len() > range {
        return false;
    }
    seen.clear();
    seen.resize(range, false);
    images
        .iter()
        .all(|&y| !std::mem::replace(&mut seen[y as usize], true))
}

/// Whether `images`, a map into `0..range`, is surjective; `seen` is
/// scratch space.
fn surjective(images: &[u32], range: usize, seen: &mut Vec<bool>) -> bool {
    if images.len() < range {
        return false;
    }
    seen.clear();
    seen.resize(range, false);
    let mut hit = 0;
    for &y in images {
        hit += usize::from(!std::mem::replace(&mut seen[y as usize], true));
    }
    hit == range
}

/// Monomorphisms, epimorphisms and isomorphisms of `C`-sets are pointwise
/// (limits and colimits are, and `f` is mono iff its kernel pair has equal
/// projections, epi iff its cokernel pair has equal injections), so they
/// are the natural maps with injective, surjective or bijective
/// components (the monomorphisms, epimorphisms and isomorphisms of
/// `FinSets`), tested on the components in place. A natural map of
/// `C`-sets over another category is [`Error::CategoryMismatch`].
impl IsomorphismTests for Copresheaves {
    fn is_monomorphism(&self, f: &NaturalMap) -> Result<bool> {
        self.check(&f.source)?;
        let mut seen = Vec::new();
        Ok((0..self.objects())
            .all(|c| injective(&f.components[c as usize], f.range.size(c), &mut seen)))
    }
    fn is_epimorphism(&self, f: &NaturalMap) -> Result<bool> {
        self.check(&f.source)?;
        let mut seen = Vec::new();
        Ok((0..self.objects())
            .all(|c| surjective(&f.components[c as usize], f.range.size(c), &mut seen)))
    }
    /// Bijective components: injective between sets of the same size.
    fn is_isomorphism(&self, f: &NaturalMap) -> Result<bool> {
        self.check(&f.source)?;
        let mut seen = Vec::new();
        Ok((0..self.objects()).all(|c| {
            f.source.size(c) == f.range.size(c)
                && injective(&f.components[c as usize], f.range.size(c), &mut seen)
        }))
    }
    /// The pointwise inverse ([`Error::NotInvertible`] unless every
    /// component is bijective). It is natural because `f` is: for `s: c →
    /// d`, `f^{-1}_c ; X(s) = f^{-1}_c ; X(s) ; f_d ; f^{-1}_d = f^{-1}_c ;
    /// f_c ; Y(s) ; f^{-1}_d = Y(s) ; f^{-1}_d`, so it is checked in debug
    /// builds only.
    fn inverse(&self, f: &NaturalMap) -> Result<NaturalMap> {
        self.check(&f.source)?;
        let components = (0..self.objects())
            .map(|c| {
                let images = &f.components[c as usize];
                let n = f.range.size(c);
                if images.len() != n {
                    return Err(Error::NotInvertible);
                }
                let mut inverse = vec![u32::MAX; n];
                for (x, &y) in images.iter().enumerate() {
                    let slot = &mut inverse[y as usize];
                    if *slot != u32::MAX {
                        return Err(Error::NotInvertible);
                    }
                    *slot = x as u32;
                }
                // Injective between sets of the same size: every slot is
                // filled.
                Ok(inverse)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(NaturalMap::proven(
            Arc::clone(&f.range),
            Arc::clone(&f.source),
            components,
        ))
    }
}
