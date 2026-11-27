//! Universal properties and category axioms checked by definition, in
//! categories whose hom-sets can be listed ([`FiniteHomSets`]). The tests
//! certify every construction of this crate with these checks.
//!
//! **Limits.** A cone `(P, λ_i: P → D_i)` is a limit iff for every test
//! object `T` the map `Φ_T: Hom(T, P) → {cones from T}`, `u ↦ (u ; λ_i)`,
//! is a bijection. [`universal_cone`] checks this as stated, for each test
//! object, from the listed hom-sets:
//!
//! 1. every `Φ_T(u)` is a cone, so `Φ_T` maps into the cones;
//! 2. `Φ_T` is injective (uniqueness);
//! 3. the cones from `T`, listed as the families `(τ_i ∈ Hom(T, D_i))`
//!    that satisfy the cone condition, are as many as the morphisms `T →
//!    P`; with 1 and 2, `Φ_T` is onto (existence), hence a bijection;
//! 4. the universal morphism of each cone `τ` goes `T → P` and has
//!    `Φ_T(u) = τ`: it is the preimage;
//! 5. the universal morphism of every other family is an error.
//!
//! Steps 1 to 3 use the cone alone, never the universal morphism under
//! test, so they certify the limit independently of it. Colimits are limits
//! in the opposite category, so the same check runs on [`Opposite`].
//!
//! **Cost of uniqueness.** Morphisms can only be compared, with
//! [`Category::is_equal_for_morphisms`], and with comparisons alone,
//! telling that `n` families are distinct takes `n(n − 1)/2` of them in
//! the worst case. When the hom-sets `Hom(T, D_i)` are small next to `n`
//! (products: `n = Π_i |Hom(T, D_i)|`), each composite `u ; λ_i` is
//! replaced by its position in the listed `Hom(T, D_i)`, found with at
//! most `|Hom(T, D_i)|` comparisons, and the tuples of positions are
//! hashed. Two families are equal iff their positions are, since equality
//! of morphisms is an equivalence relation; a composite missing from the
//! listed hom-set is reported, as the listing is then incomplete.
//!
//! **Cost of existence.** Step 3 needs the number of cones from `T`. For
//! the cones of a [`ConeCondition`] (every check here but
//! [`universal_cone`], whose condition is any closure), it is counted leg
//! by leg, as the search counts it ([`crate::search`], rule 1), instead of
//! testing each of the `Π_i |Hom(T, D_i)|` families. The composites `τ ;
//! f` of each listed `τ ∈ Hom(T, D_i)` with the morphisms `f` of the
//! equations on leg `i` are computed once, and `τ` is given the class of
//! its composites among the classes of equal morphisms (one representative
//! per class, found by comparisons), or none if they fail, are not all
//! equal, or `τ` does not go to `D_i`. By the definition
//! ([`ConeCondition::is_cone`]), a family is a cone iff its members go out
//! of one object to the `D_i` and the composites of the equations are all
//! one morphism; when every listed `τ` goes out of `T`, that is iff every
//! member has a class and the members with equations all have the same one
//! (equality being an equivalence relation, "all equal to the first" is
//! "all in one class"). So the number of cones is the product of `#{τ to
//! D_i}` over the legs without equations, times `Σ_g Π_constrained #{τ in
//! class g}` if some leg has equations, and the cone flags of steps 4 and
//! 5 are comparisons of class numbers. If a listed `τ` does not go out of
//! `T`, the families are tested one by one, as the definition compares the
//! sources of the members with one another.
//!
//! **Axioms, by tables.** The axioms of categories, of preadditive
//! categories and of functors quantify over pairs and triples of listed
//! morphisms. Each sum `f + g`, negative `−f` and composite `f ; g` of
//! listed morphisms is computed once and replaced by its position in the
//! listed hom-set where it must lie, found by comparisons; one that is not
//! listed is reported, as the listing is then incomplete. With the
//! position of the first listed morphism equal to it, two morphisms have
//! the same position iff they are equal (equality being an equivalence
//! relation), so the laws of categories and of preadditive categories
//! become equations between integers: associativity `(f ; g) ; h = f ; (g
//! ; h)` is `T[T[f][g]][h] = T[f][T[g][h]]`, with one composite per pair
//! instead of two per triple. For a functor, `F(f ; g)` is the image
//! (computed once per listed morphism) of a listed morphism equal to `f ;
//! g`, compared with `F f ; F g`. The tables compute `(f ; g) ; h`, or `F(f
//! ; g)`, from the listed morphism equal to `f ; g` rather than from the
//! value `f ; g` itself. Both are the same morphism, as the operations of a
//! category and a functor take equal morphisms to equal morphisms
//! (`is_equal_for_morphisms` is the equality of the category, and a sum,
//! composite or functor that did not respect it would not be an operation
//! on its morphisms); computing both sides from the values relies on the
//! same to say anything about the morphisms. So each law is checked for
//! the same morphisms as by computing both sides.
use crate::additive::{HasCokernels, HasDirectSums, HasKernels, PreAdditive};
use crate::category::{Category, FiniteHomSets, Opposite};
use crate::diagrams::{DiagramOf, HasFiniteColimits, HasFiniteLimits};
use crate::error::{Error, Result};
use crate::functor::{DomainOf, Functor, NaturalTransformation, ObjectOf, OppositeFunctor};
use crate::hom_structure::HasHomomorphismStructure;
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject,
};
use crate::monoidal::{BraidedMonoidalCategory, ClosedMonoidalCategory, MonoidalCategory};
use crate::search::{ConeCondition, Families, same_family};
use crate::structure::HasSubobjectClassifier;
use crate::subobjects::HasSubobjectLattice;
use std::collections::HashSet;

/// The universal morphism of a cone from a test object.
pub type Universal<'a, C> = dyn Fn(&<C as Category>::Object, &[<C as Category>::Morphism]) -> Result<<C as Category>::Morphism>
    + 'a;

/// The universal property of `cone` over the objects `ends` (where the legs
/// go), for each object of `tests` (see the module documentation), after
/// checking that the vertex and the legs are well defined, that the legs go
/// from the vertex to `ends`, and that they form a cone. `is_cone` is the
/// cone condition on a family of morphisms out of a test object (a
/// condition given by equations of composites is stable under
/// precomposition; step 1 reports one that is not). `universal` computes
/// the universal morphism of a cone. Hom-sets larger than `limit` are an
/// error.
pub fn universal_cone<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    ends: &[C::Object],
    is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    universal: &Universal<'_, C>,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let test = ConeTest::Closure(is_cone);
    verify_cone(c, cone, ends, &test, Some(universal), tests, limit)?.map_err(fails)
}

/// Whether `cone`, a cone for `condition`, is a limit against every
/// object of `tests`: whether steps 2 and 3 of the module documentation
/// hold (uniqueness and existence; they need no universal morphism).
/// [`Error::UniversalPropertyFails`] if the vertex or a leg is not well
/// defined, if `cone` is not a cone for `condition` (legs from its vertex
/// to the ends, satisfying the equations), if step 1 fails, or if a listed
/// hom-set lacks a composite `u ; λ_i`.
///
/// This is what a functor must do to a limit cone to preserve it (see
/// [`preserves_limit`]). `false` is conclusive: for some test object `T`,
/// `Φ_T` is not a bijection, so the cone is not a limit. `true` is, in
/// general, only the necessary condition for the objects of `tests`. It is
/// conclusive when `tests` holds every object of the category (then it is
/// the definition), and when a limit `L` exists and the test objects
/// detect isomorphisms (`Hom(T, k)` bijective for every test `T` implies
/// `k` invertible). For the comparison `k: P → L`, `Φ_T` is `Hom(T, k)`
/// followed by the bijection `Φ_T` of `L`, so it is a bijection for every
/// test `T` iff `Hom(T, k)` is. Families that detect isomorphisms: for
/// limits, `{1}` in finite sets, `{F_p}` in matrices and the representables
/// in `C`-sets (Yoneda); for colimits, checked in the opposite category,
/// `{2}` in finite sets (`Hom(−, 2)`, the subsets) and `{F_p}` in matrices
/// (the dual space). The representables need not detect isomorphisms of
/// the opposite of the `C`-sets; there colimits are checked pointwise.
pub fn limit_cone<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    condition: &ConeCondition<C::Object, C::Morphism>,
    tests: &[C::Object],
    limit: usize,
) -> Result<bool> {
    let test = ConeTest::Condition(condition);
    let verdict = verify_cone(c, cone, condition.ends(), &test, None, tests, limit)?;
    Ok(verdict.is_ok())
}

/// Whether a cone is a limit: `Err(what)` names the step that fails, 2 or
/// 3, the answer "not a limit"; any other failure is an [`Error`].
type Verdict = std::result::Result<(), &'static str>;

/// How [`verify_cone`] tells the cones: by a closure, family by family, or
/// by the equations of a [`ConeCondition`], leg by leg (see the module
/// documentation).
enum ConeTest<'a, C: Category> {
    Closure(&'a dyn Fn(&[C::Morphism]) -> bool),
    Condition(&'a ConeCondition<C::Object, C::Morphism>),
}

impl<C: Category> ConeTest<'_, C> {
    fn is_cone(&self, c: &C, family: &[C::Morphism]) -> bool {
        match self {
            Self::Closure(is_cone) => is_cone(family),
            Self::Condition(condition) => condition.is_cone(c, family),
        }
    }
}

/// Steps 1 to 3, and 4 and 5 when `universal` is given.
fn verify_cone<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    ends: &[C::Object],
    test: &ConeTest<'_, C>,
    universal: Option<&Universal<'_, C>>,
    tests: &[C::Object],
    limit: usize,
) -> Result<Verdict> {
    if !c.is_well_defined_object(&cone.vertex)
        || !cone.legs.iter().all(|l| c.is_well_defined_morphism(l))
    {
        return Err(fails("the vertex or a leg is not well defined"));
    }
    if cone.legs.len() != ends.len()
        || cone
            .legs
            .iter()
            .zip(ends)
            .any(|(l, e)| c.source(l) != cone.vertex || c.range(l) != *e)
    {
        return Err(fails(
            "the legs do not go from the vertex to the objects of the diagram",
        ));
    }
    if !test.is_cone(c, &cone.legs) {
        return Err(fails("the legs do not form a cone"));
    }
    for t in tests {
        let into_vertex = c.morphisms(t, &cone.vertex, limit)?;
        let homs: Vec<Vec<C::Morphism>> = ends
            .iter()
            .map(|e| c.morphisms(t, e, limit))
            .collect::<Result<_>>()?;
        // 1. Φ_T maps into the cones.
        let images: Vec<Vec<C::Morphism>> = into_vertex
            .iter()
            .map(|u| {
                cone.legs
                    .iter()
                    .map(|l| c.pre_compose(u, l))
                    .collect::<Result<_>>()
            })
            .collect::<Result<_>>()?;
        if !images.iter().all(|image| test.is_cone(c, image)) {
            return Err(fails(
                "a composite u ; legs with a test object is not a cone",
            ));
        }
        // 2. Uniqueness.
        if !pairwise_distinct(c, &images, &homs)? {
            return Ok(Err(
                "uniqueness: two morphisms from a test object to the vertex give the same cone",
            ));
        }
        // 3. Existence: by 1 and 2 there are at least as many cones as
        // morphisms into the vertex, and a bijection iff as many. The cones
        // are counted leg by leg when the condition allows it, else tested
        // family by family (see the module documentation).
        let legs = match test {
            ConeTest::Condition(condition) => ConeLegs::new(c, condition, t, &homs),
            ConeTest::Closure(_) => None,
        };
        let lists = || homs.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let flags: Vec<bool> = match &legs {
            Some(_) => Vec::new(),
            None => Families::new(lists())
                .map(|f| test.is_cone(c, &f))
                .collect(),
        };
        let count = match &legs {
            Some(legs) => legs.count(),
            None => flags.iter().filter(|&&f| f).count() as u64,
        };
        if count != into_vertex.len() as u64 {
            return Ok(Err(
                "existence: a test object has more cones than morphisms to the vertex",
            ));
        }
        // 4 and 5. The universal morphisms, family by family in the order
        // of `Families`.
        let Some(universal) = universal else {
            continue;
        };
        let mut positions = Families::new(lists());
        let mut index = 0;
        while let Some(digits) = positions.next_positions() {
            let cone_flag = match &legs {
                Some(legs) => legs.is_cone(digits),
                None => flags[index],
            };
            index += 1;
            let family: Vec<C::Morphism> = digits
                .iter()
                .zip(&homs)
                .map(|(&d, hom)| hom[d].clone())
                .collect();
            if !cone_flag {
                if universal(t, &family).is_ok() {
                    return Err(fails(
                        "a family that is not a cone has a universal morphism",
                    ));
                }
                continue;
            }
            let u = match universal(t, &family) {
                Ok(u) => u,
                Err(e @ (Error::LimitExceeded { .. } | Error::FinCat(_))) => return Err(e),
                Err(_) => {
                    return Err(fails("the universal morphism of a cone is an error"));
                }
            };
            if c.source(&u) != *t || c.range(&u) != cone.vertex {
                return Err(fails(
                    "the universal morphism of a cone does not go from the test object to the vertex",
                ));
            }
            let image = cone
                .legs
                .iter()
                .map(|l| c.pre_compose(&u, l))
                .collect::<Result<Vec<_>>>()?;
            if !same_family(c, &image, &family) {
                return Err(fails(
                    "the universal morphism u of a cone τ has u ; legs ≠ τ",
                ));
            }
        }
    }
    Ok(Ok(()))
}

/// The listed legs `τ ∈ Hom(T, D_i)` of the cones of a [`ConeCondition`]
/// from one test object `T`, sorted by the equations (see the module
/// documentation).
struct ConeLegs {
    /// For each leg, for each listed `τ`: the class of its composites (`0`
    /// on a leg without equations), or `None` if no cone has `τ` there.
    classes: Vec<Vec<Option<usize>>>,
    /// Whether each leg has equations.
    constrained: Vec<bool>,
    /// The number of classes.
    class_count: usize,
}

impl ConeLegs {
    /// `None` if a listed `τ` does not go out of `t`.
    fn new<C: Category>(
        c: &C,
        condition: &ConeCondition<C::Object, C::Morphism>,
        t: &C::Object,
        homs: &[Vec<C::Morphism>],
    ) -> Option<Self> {
        let ends = condition.ends();
        let mut equations: Vec<Vec<&C::Morphism>> = vec![Vec::new(); ends.len()];
        for (i, f) in condition.equal() {
            equations[*i].push(f);
        }
        // One representative of each class of equal composites.
        let mut representatives: Vec<C::Morphism> = Vec::new();
        let mut classes = Vec::with_capacity(ends.len());
        for ((hom, end), fs) in homs.iter().zip(ends).zip(&equations) {
            let mut leg = Vec::with_capacity(hom.len());
            for tau in hom {
                if c.source(tau) != *t {
                    return None;
                }
                if c.range(tau) != *end {
                    leg.push(None);
                    continue;
                }
                let Some((first, rest)) = fs.split_first() else {
                    leg.push(Some(0));
                    continue;
                };
                // The composites of `τ` must all succeed and be equal.
                let class = c.pre_compose(tau, first).ok().and_then(|g| {
                    rest.iter()
                        .all(|f| {
                            c.pre_compose(tau, f)
                                .is_ok_and(|h| c.is_equal_for_morphisms(&g, &h))
                        })
                        .then(|| {
                            match representatives
                                .iter()
                                .position(|r| c.is_equal_for_morphisms(r, &g))
                            {
                                Some(class) => class,
                                None => {
                                    representatives.push(g);
                                    representatives.len() - 1
                                }
                            }
                        })
                });
                leg.push(class);
            }
            classes.push(leg);
        }
        Some(Self {
            classes,
            constrained: equations.iter().map(|fs| !fs.is_empty()).collect(),
            class_count: representatives.len(),
        })
    }

    /// The number of cones (see the module documentation), saturating at
    /// `u64::MAX`: every product and sum saturates, so the result is the
    /// exact count when that is below `u64::MAX`, else `u64::MAX`, above
    /// the size of any listed hom-set, so that it differs from `|Hom(T,
    /// P)|` as the exact count does.
    fn count(&self) -> u64 {
        let mut free = 1u64;
        let mut per_class: Option<Vec<u64>> = None;
        for (leg, &constrained) in self.classes.iter().zip(&self.constrained) {
            if !constrained {
                let members = leg.iter().filter(|class| class.is_some()).count();
                free = free.saturating_mul(members as u64);
                continue;
            }
            let mut tally = vec![0u64; self.class_count];
            for &class in leg.iter().flatten() {
                tally[class] += 1;
            }
            match &mut per_class {
                None => per_class = Some(tally),
                Some(product) => {
                    for (p, n) in product.iter_mut().zip(tally) {
                        *p = p.saturating_mul(n);
                    }
                }
            }
        }
        match per_class {
            None => free,
            Some(product) => free.saturating_mul(
                product
                    .into_iter()
                    .fold(0u64, |sum, n| sum.saturating_add(n)),
            ),
        }
    }

    /// Whether the family at these positions is a cone.
    fn is_cone(&self, positions: &[usize]) -> bool {
        let mut common = None;
        for ((leg, &constrained), &p) in self.classes.iter().zip(&self.constrained).zip(positions) {
            let Some(class) = leg[p] else {
                return false;
            };
            if constrained && *common.get_or_insert(class) != class {
                return false;
            }
        }
        true
    }
}

fn fails(what: &'static str) -> Error {
    Error::UniversalPropertyFails(what)
}

/// Whether the families `images` (each with its `i`-th member in
/// `homs[i]`) are pairwise distinct: by positions in `homs` when that costs
/// fewer comparisons, else pairwise (see the module documentation).
fn pairwise_distinct<C: Category>(
    c: &C,
    images: &[Vec<C::Morphism>],
    homs: &[Vec<C::Morphism>],
) -> Result<bool> {
    // Pairwise: about n²/2 comparisons; by positions: about n · listed / 2
    // and n hashes, worth about 8 comparisons each.
    let listed: usize = homs.iter().map(Vec::len).sum();
    if images.len() <= listed + 16 {
        return Ok(images
            .iter()
            .enumerate()
            .all(|(i, a)| images[..i].iter().all(|b| !same_family(c, a, b))));
    }
    let mut seen = HashSet::with_capacity(images.len());
    for image in images {
        let positions = image
            .iter()
            .zip(homs)
            .map(|(x, hom)| {
                hom.iter()
                    .position(|y| c.is_equal_for_morphisms(x, y))
                    .ok_or(fails(
                        "a composite u ; leg is not among the listed morphisms between its ends",
                    ))
            })
            .collect::<Result<Vec<usize>>>()?;
        if !seen.insert(positions) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The universal property of a computed limit for `condition`, with the
/// condition as the cone condition.
fn limit_for<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    condition: &ConeCondition<C::Object, C::Morphism>,
    universal: &Universal<'_, C>,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let test = ConeTest::Condition(condition);
    verify_cone(
        c,
        cone,
        condition.ends(),
        &test,
        Some(universal),
        tests,
        limit,
    )?
    .map_err(fails)
}

pub fn terminal_object<C: FiniteHomSets + HasTerminalObject>(
    c: &C,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let t = c.terminal_object()?;
    let cone = ConeOf::<C> {
        vertex: t.clone(),
        legs: Vec::new(),
    };
    limit_for(
        c,
        &cone,
        &ConeCondition::terminal(),
        &|test, _| c.universal_morphism_into_terminal_object(&t, test),
        tests,
        limit,
    )
}

pub fn initial_object<C: FiniteHomSets + HasInitialObject + Clone>(
    c: &C,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    terminal_object(&Opposite(c.clone()), tests, limit)
}

pub fn direct_product<C: FiniteHomSets + HasDirectProducts>(
    c: &C,
    factors: &[C::Object],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cone = c.direct_product(factors)?;
    limit_for(
        c,
        &cone,
        &ConeCondition::product(factors),
        &|test, tau| c.universal_morphism_into_direct_product(&cone, test, tau),
        tests,
        limit,
    )
}

pub fn coproduct<C: FiniteHomSets + HasCoproducts + Clone>(
    c: &C,
    cofactors: &[C::Object],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    direct_product(&Opposite(c.clone()), cofactors, tests, limit)
}

pub fn equalizer<C: FiniteHomSets + HasEqualizers>(
    c: &C,
    morphisms: &[C::Morphism],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cone = c.equalizer(morphisms)?;
    limit_for(
        c,
        &cone,
        &ConeCondition::equalizer(c, morphisms)?,
        &|_, tau| c.universal_morphism_into_equalizer(morphisms, &cone, &tau[0]),
        tests,
        limit,
    )
}

pub fn coequalizer<C: FiniteHomSets + HasCoequalizers + Clone>(
    c: &C,
    morphisms: &[C::Morphism],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    equalizer(&Opposite(c.clone()), morphisms, tests, limit)
}

pub fn fiber_product<C: FiniteHomSets + HasFiberProducts>(
    c: &C,
    diagram: &[C::Morphism],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cone = c.fiber_product(diagram)?;
    limit_for(
        c,
        &cone,
        &ConeCondition::fiber_product(c, diagram)?,
        &|_, tau| c.universal_morphism_into_fiber_product(diagram, &cone, tau),
        tests,
        limit,
    )
}

pub fn pushout<C: FiniteHomSets + HasPushouts + Clone>(
    c: &C,
    diagram: &[C::Morphism],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    fiber_product(&Opposite(c.clone()), diagram, tests, limit)
}

/// The listed hom-sets `Hom(objects[i], objects[j])` among some objects,
/// for the tables of the axioms (see the module documentation).
///
/// **Finding positions.** A table is filled row by row, and the position
/// of an entry is predicted from the entries before it, by the
/// parallelogram rule `T[x][y] ≈ T[x][y − 1] + T[x − 1][y] − T[x − 1][y −
/// 1]` (exact where `T[x][y]` is a sum of a function of `x` and one of
/// `y`), and on the first row and column by the line through the last two
/// entries. The listed morphisms are compared with the entry outward from
/// the prediction, so a right prediction costs one comparison and a wrong
/// one at most the whole hom-set, as a scan from the start does. On the
/// listings of this crate it brings the mean number of comparisons per
/// lookup from 29 to 6 for the composites of matrices over `F_3` of sizes
/// up to 2, and from 81 to 4 for the maps among the sets of up to 4
/// elements. A match found anywhere is the first one when the hom-set has
/// no two equal listed morphisms; that is checked once per hom-set of `n`
/// morphisms, with `n(n − 1)/2` comparisons (about what scans from the
/// start cost to look up the `n` listed morphisms themselves, as the
/// tables do with `id ; g = g` and `0 + g = g`), and a hom-set that has two
/// is scanned from the start.
struct Listing<'a, C: Category> {
    c: &'a C,
    n: usize,
    homs: Vec<Vec<C::Morphism>>,
    /// Whether each hom-set has no two equal listed morphisms, once known.
    distinct: Vec<std::cell::Cell<Option<bool>>>,
}

impl<'a, C: FiniteHomSets> Listing<'a, C> {
    fn new(c: &'a C, objects: &[C::Object], limit: usize) -> Result<Self> {
        let mut homs = Vec::with_capacity(objects.len() * objects.len());
        for a in objects {
            for b in objects {
                homs.push(c.morphisms(a, b, limit)?);
            }
        }
        Ok(Self {
            c,
            n: objects.len(),
            distinct: vec![std::cell::Cell::new(None); homs.len()],
            homs,
        })
    }

    /// The listed morphisms `objects[i] → objects[j]`.
    fn hom(&self, i: usize, j: usize) -> &[C::Morphism] {
        &self.homs[i * self.n + j]
    }

    /// Whether `hom(i, j)` has no two equal listed morphisms.
    fn is_distinct(&self, i: usize, j: usize) -> bool {
        let known = &self.distinct[i * self.n + j];
        if let Some(distinct) = known.get() {
            return distinct;
        }
        let hom = self.hom(i, j);
        let distinct = hom.iter().enumerate().all(|(x, f)| {
            hom[..x]
                .iter()
                .all(|g| !self.c.is_equal_for_morphisms(f, g))
        });
        known.set(Some(distinct));
        distinct
    }

    /// The position in `hom(i, j)` of a morphism equal to `x` (the first
    /// one for [`Find::First`]), or `missing` if there is none; searched
    /// from `guess` outward when that gives the right one (see the type's
    /// documentation).
    fn position(
        &self,
        (i, j): (usize, usize),
        x: &C::Morphism,
        (guess, find): (usize, Find),
        missing: &'static str,
    ) -> Result<usize> {
        let hom = self.hom(i, j);
        let anywhere = match find {
            Find::Any => true,
            Find::First => hom.len() > 2 && self.is_distinct(i, j),
        };
        let found = if anywhere {
            outward(hom.len(), guess, |p| {
                self.c.is_equal_for_morphisms(x, &hom[p])
            })
        } else {
            hom.iter().position(|y| self.c.is_equal_for_morphisms(x, y))
        };
        found.ok_or(Error::AxiomFails(missing))
    }

    /// The composites `f ; g` for `f` in `hom(i, j)` and `g` in `hom(j,
    /// k)`, as positions in `hom(i, k)` (row `f`, column `g`), after
    /// `check` on each.
    fn composites(
        &self,
        (i, j, k): (usize, usize, usize),
        find: Find,
        check: impl Fn(&C::Morphism) -> Result<()>,
    ) -> Result<Vec<usize>> {
        let (fs, gs) = (self.hom(i, j), self.hom(j, k));
        let mut table = Vec::with_capacity(fs.len() * gs.len());
        for f in fs {
            for g in gs {
                let fg = self.c.pre_compose(f, g)?;
                check(&fg)?;
                let guess = predict(&table, gs.len());
                table.push(self.position(
                    (i, k),
                    &fg,
                    (guess, find),
                    "a composite f ; g is not among the listed morphisms from the source of f to the range of g",
                )?);
            }
        }
        Ok(table)
    }

    /// The tables of [`Self::composites`] for every triple `(i, j, k)`, at
    /// `(i · n + j) · n + k`; empty where there is no composable pair.
    fn all_composites(
        &self,
        check: impl Fn(&C::Morphism, (usize, usize, usize)) -> Result<()>,
    ) -> Result<Vec<Vec<usize>>> {
        let n = self.n;
        let mut tables = Vec::with_capacity(n * n * n);
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let check = |fg: &C::Morphism| check(fg, (i, j, k));
                    tables.push(self.composites((i, j, k), Find::First, check)?);
                }
            }
        }
        Ok(tables)
    }
}

/// Which listed morphism equal to a given one [`Listing::position`] finds:
/// the first (so that equal morphisms have equal positions), or any.
#[derive(Clone, Copy)]
enum Find {
    First,
    Any,
}

/// The predicted position of the next entry of a table filled row by row,
/// `width` entries a row (see [`Listing`]).
fn predict(table: &[usize], width: usize) -> usize {
    let at = table.len();
    let (x, y) = (at / width, at % width);
    // On the first row and column, the line through the last two entries.
    let line = |last: usize, before: usize| (2 * last).saturating_sub(before);
    match (x, y) {
        (0, 0) => 0,
        (0, 1) => table[at - 1],
        (1, 0) => table[at - width],
        (0, _) => line(table[at - 1], table[at - 2]),
        (_, 0) => line(table[at - width], table[at - 2 * width]),
        _ => (table[at - 1] + table[at - width]).saturating_sub(table[at - width - 1]),
    }
}

/// Row `r` of a table of `width` entries a row.
#[inline]
fn row(table: &[usize], width: usize, r: usize) -> &[usize] {
    &table[r * width..(r + 1) * width]
}

/// Whether `left[t] = through[index[t]]` for every `t` (the two sides of
/// an associativity law, row by row).
#[inline]
fn agree(left: &[usize], index: &[usize], through: &[usize]) -> bool {
    left.len() == index.len() && left.iter().zip(index).all(|(&l, &x)| l == through[x])
}

/// The first of the positions `0..n`, taken outward from `guess` (`guess`,
/// `guess + 1`, `guess − 1`, `guess + 2`, …, each once), where `equal`
/// holds.
fn outward(n: usize, guess: usize, mut equal: impl FnMut(usize) -> bool) -> Option<usize> {
    if n == 0 {
        return None;
    }
    let guess = guess.min(n - 1);
    if equal(guess) {
        return Some(guess);
    }
    let (mut up, mut down) = (guess + 1, guess);
    while up < n || down > 0 {
        if up < n {
            if equal(up) {
                return Some(up);
            }
            up += 1;
        }
        if down > 0 {
            down -= 1;
            if equal(down) {
                return Some(down);
            }
        }
    }
    None
}

/// The category axioms on the given objects, over every morphism among
/// them: the listed morphisms are well defined with the ends of their
/// hom-set; identities are well-defined endomorphisms and neutral on both
/// sides; composites are well defined with the right ends, and listed; and
/// composition is associative. Each composite `f ; g` of listed morphisms
/// is computed once, as a position in its listed hom-set, and `(f ; g) ; h
/// = f ; (g ; h)` is compared on these positions for every triple (see
/// the module documentation, "Axioms, by tables").
pub fn category_axioms<C: FiniteHomSets>(c: &C, objects: &[C::Object], limit: usize) -> Result<()> {
    let listing = Listing::new(c, objects, limit)?;
    let n = objects.len();
    for (i, a) in objects.iter().enumerate() {
        for (j, b) in objects.iter().enumerate() {
            if listing
                .hom(i, j)
                .iter()
                .any(|f| !c.is_well_defined_morphism(f) || c.source(f) != *a || c.range(f) != *b)
            {
                return Err(Error::AxiomFails(
                    "a listed morphism a → b is not a well-defined morphism from a to b",
                ));
            }
        }
    }
    let identities: Vec<C::Morphism> = objects.iter().map(|a| c.identity_morphism(a)).collect();
    for (id, a) in identities.iter().zip(objects) {
        if !c.is_well_defined_morphism(id) || c.source(id) != *a || c.range(id) != *a {
            return Err(Error::AxiomFails(
                "an identity is not a well-defined endomorphism of its object",
            ));
        }
    }
    for (i, id) in identities.iter().enumerate() {
        for (j, id_b) in identities.iter().enumerate() {
            for f in listing.hom(i, j) {
                if !c.is_equal_for_morphisms(&c.pre_compose(id, f)?, f) {
                    return Err(Error::AxiomFails("left identity law: id ; f ≠ f"));
                }
                if !c.is_equal_for_morphisms(&c.pre_compose(f, id_b)?, f) {
                    return Err(Error::AxiomFails("right identity law: f ; id ≠ f"));
                }
            }
        }
    }
    let tables = listing.all_composites(|fg, (i, _, k)| {
        if !c.is_well_defined_morphism(fg)
            || c.source(fg) != objects[i]
            || c.range(fg) != objects[k]
        {
            return Err(Error::AxiomFails(
                "a composite f ; g is not a well-defined morphism from the source of f to the range of g",
            ));
        }
        Ok(())
    })?;
    let table = |i: usize, j: usize, k: usize| &tables[(i * n + j) * n + k];
    let size = |i: usize, j: usize| listing.hom(i, j).len();
    // `(f ; g) ; h` and `f ; (g ; h)` for `f: i → j`, `g: j → k`, `h: k →
    // l`, over the quadruples with a composable triple.
    for j in 0..n {
        for k in 0..n {
            if size(j, k) == 0 {
                continue;
            }
            for i in (0..n).filter(|&i| size(i, j) > 0) {
                for l in (0..n).filter(|&l| size(k, l) > 0) {
                    let (ijk, ikl, jkl, ijl) = (
                        table(i, j, k),
                        table(i, k, l),
                        table(j, k, l),
                        table(i, j, l),
                    );
                    let (h_jk, h_kl, h_jl) = (size(j, k), size(k, l), size(j, l));
                    for f in 0..size(i, j) {
                        // `f ; −` on `Hom(j, l)`, and `f ; g` for each `g`.
                        let f_then = row(ijl, h_jl, f);
                        for (g, &fg) in row(ijk, h_jk, f).iter().enumerate() {
                            // `(f ; g) ; h` and `g ; h` for each `h`.
                            let (fg_then, g_then) = (row(ikl, h_kl, fg), row(jkl, h_kl, g));
                            if !agree(fg_then, g_then, f_then) {
                                return Err(Error::AxiomFails(
                                    "associativity: (f ; g) ; h ≠ f ; (g ; h)",
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// The functor axioms on the given objects, over every morphism among
/// them: `F a` is well defined; `F f: F a → F b` is well defined for each
/// `f: a → b`; `F(id_a) = id_{F a}`; and `F(f ; g) = F f ; F g` for every
/// composable pair. Each `F f` is computed once per listed `f`, and `F(f ;
/// g)` is that of a listed morphism equal to `f ; g` (which must be
/// listed; see the module documentation, "Axioms, by tables").
pub fn functor_axioms<F: Functor>(
    functor: &F,
    objects: &[ObjectOf<F::Source>],
    limit: usize,
) -> Result<()>
where
    F::Source: FiniteHomSets,
{
    let (c, d) = (functor.source_category(), functor.range_category());
    let images: Vec<ObjectOf<F::Range>> = objects
        .iter()
        .map(|a| functor.apply_object(a))
        .collect::<Result<_>>()?;
    if !images.iter().all(|x| d.is_well_defined_object(x)) {
        return Err(Error::AxiomFails("F a is not a well-defined object"));
    }
    for (a, fa) in objects.iter().zip(&images) {
        let id = functor.apply_morphism(&c.identity_morphism(a))?;
        if !d.is_equal_for_morphisms(&id, &d.identity_morphism(fa)) {
            return Err(Error::AxiomFails("F(id_a) ≠ id_{F a}"));
        }
    }
    let listing = Listing::new(c, objects, limit)?;
    let n = objects.len();
    // `mapped[i · n + j]`: the images of the listed `objects[i] → objects[j]`.
    let mut mapped = Vec::with_capacity(n * n);
    for (i, fa) in images.iter().enumerate() {
        for (j, fb) in images.iter().enumerate() {
            let row = listing
                .hom(i, j)
                .iter()
                .map(|f| {
                    let image = functor.apply_morphism(f)?;
                    if !d.is_well_defined_morphism(&image)
                        || d.source(&image) != *fa
                        || d.range(&image) != *fb
                    {
                        return Err(Error::AxiomFails(
                            "F f is not a well-defined morphism from F a to F b",
                        ));
                    }
                    Ok(image)
                })
                .collect::<Result<Vec<_>>>()?;
            mapped.push(row);
        }
    }
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                // Any listed morphism equal to `f ; g` has the same image.
                let composites = listing.composites((i, j, k), Find::Any, |_| Ok(()))?;
                let (ffs, fgs, ffgs) = (&mapped[i * n + j], &mapped[j * n + k], &mapped[i * n + k]);
                for (row, ff) in composites.chunks(fgs.len().max(1)).zip(ffs) {
                    for (&fg_position, fg) in row.iter().zip(fgs) {
                        let left = &ffgs[fg_position];
                        if !d.is_equal_for_morphisms(left, &d.pre_compose(ff, fg)?) {
                            return Err(Error::AxiomFails("F(f ; g) ≠ F f ; F g"));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Naturality of `η: F ⇒ G` on the given objects: each component `η_a:
/// F a → G a` is well defined, and `F f ; η_b = η_a ; G f` for every
/// listed `f: a → b`.
pub fn naturality<N: NaturalTransformation>(
    eta: &N,
    objects: &[ObjectOf<DomainOf<N>>],
    limit: usize,
) -> Result<()>
where
    DomainOf<N>: FiniteHomSets,
{
    let (f, g) = (eta.source_functor(), eta.range_functor());
    let (c, d) = (f.source_category(), f.range_category());
    let mut components = Vec::with_capacity(objects.len());
    for a in objects {
        let component = eta.component(a)?;
        if !d.is_well_defined_morphism(&component)
            || d.source(&component) != f.apply_object(a)?
            || d.range(&component) != g.apply_object(a)?
        {
            return Err(Error::AxiomFails(
                "a component η_a is not a well-defined morphism from F a to G a",
            ));
        }
        components.push(component);
    }
    for (a, eta_a) in objects.iter().zip(&components) {
        for (b, eta_b) in objects.iter().zip(&components) {
            for m in c.morphisms(a, b, limit)? {
                let left = d.pre_compose(&f.apply_morphism(&m)?, eta_b)?;
                let right = d.pre_compose(eta_a, &g.apply_morphism(&m)?)?;
                if !d.is_equal_for_morphisms(&left, &right) {
                    return Err(Error::AxiomFails("naturality: F f ; η_b ≠ η_a ; G f"));
                }
            }
        }
    }
    Ok(())
}

/// Whether `functor` takes `cone`, a cone for `condition` in its source,
/// to a limit of the image diagram: the cone `(F P, F λ_i)` for the
/// condition with ends `F D_i` and equations `F f`, checked by
/// [`limit_cone`] against `tests`. If `cone` is a limit, this says whether
/// `F` preserves it, with the caveat of [`limit_cone`]: `false` is
/// conclusive; `true` is when the test objects are every object of the
/// range, or when the image diagram has a limit and the test objects
/// detect isomorphisms. [`Error::NotACone`] if `cone` is not a cone for
/// `condition` (legs from its vertex to the ends, satisfying the
/// equations), and [`Error::AxiomFails`] if its
/// image is not a cone of well-defined morphisms for the image condition,
/// which no functor does.
pub fn preserves_limit<F: Functor>(
    functor: &F,
    cone: &ConeOf<F::Source>,
    condition: &ConeCondition<ObjectOf<F::Source>, <F::Source as Category>::Morphism>,
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Range: FiniteHomSets,
{
    let (c, d) = (functor.source_category(), functor.range_category());
    if !condition.is_cone(c, &cone.legs) || cone.legs.iter().any(|l| c.source(l) != cone.vertex) {
        return Err(Error::NotACone);
    }
    let broken = || Error::AxiomFails("a functor takes a cone to a family that is not a cone");
    let ends = condition
        .ends()
        .iter()
        .map(|e| functor.apply_object(e))
        .collect::<Result<Vec<_>>>()?;
    let equal = condition
        .equal()
        .iter()
        .map(|(i, f)| Ok((*i, functor.apply_morphism(f)?)))
        .collect::<Result<Vec<_>>>()?;
    let image_condition = ConeCondition::new(d, ends, equal).map_err(|_| broken())?;
    let image = Cone {
        vertex: functor.apply_object(&cone.vertex)?,
        legs: cone
            .legs
            .iter()
            .map(|l| functor.apply_morphism(l))
            .collect::<Result<Vec<_>>>()?,
    };
    if !d.is_well_defined_object(&image.vertex)
        || !image.legs.iter().all(|l| d.is_well_defined_morphism(l))
        || image
            .legs
            .iter()
            .zip(image_condition.ends())
            .any(|(l, e)| d.source(l) != image.vertex || d.range(l) != *e)
        || !image_condition.is_cone(d, &image.legs)
    {
        return Err(broken());
    }
    limit_cone(d, &image, &image_condition, tests, limit)
}

/// Whether `functor` takes `cocone` to a colimit: [`preserves_limit`] for
/// the opposite functor, `condition` being the cocone condition (a
/// [`ConeCondition`] of the opposite of the source category).
pub fn preserves_colimit<F: Functor>(
    functor: &F,
    cocone: &ConeOf<F::Source>,
    condition: &ConeCondition<ObjectOf<F::Source>, <F::Source as Category>::Morphism>,
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: Clone,
    F::Range: FiniteHomSets + Clone,
{
    preserves_limit(
        &OppositeFunctor::new(functor),
        cocone,
        condition,
        tests,
        limit,
    )
}

/// Whether `functor` takes the terminal object to a terminal object.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_terminal_object<F: Functor>(
    functor: &F,
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasTerminalObject,
    F::Range: FiniteHomSets,
{
    let cone = Cone {
        vertex: functor.source_category().terminal_object()?,
        legs: Vec::new(),
    };
    preserves_limit(functor, &cone, &ConeCondition::terminal(), tests, limit)
}

/// Whether `functor` takes the product of `factors` to a product.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_direct_product<F: Functor>(
    functor: &F,
    factors: &[ObjectOf<F::Source>],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasDirectProducts,
    F::Range: FiniteHomSets,
{
    let cone = functor.source_category().direct_product(factors)?;
    preserves_limit(
        functor,
        &cone,
        &ConeCondition::product(factors),
        tests,
        limit,
    )
}

/// Whether `functor` takes the equalizer of `morphisms` to an equalizer.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_equalizer<F: Functor>(
    functor: &F,
    morphisms: &[<F::Source as Category>::Morphism],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasEqualizers,
    F::Range: FiniteHomSets,
{
    let c = functor.source_category();
    let cone = c.equalizer(morphisms)?;
    let condition = ConeCondition::equalizer(c, morphisms)?;
    preserves_limit(functor, &cone, &condition, tests, limit)
}

/// Whether `functor` takes the fiber product of `diagram` to one.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_fiber_product<F: Functor>(
    functor: &F,
    diagram: &[<F::Source as Category>::Morphism],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasFiberProducts,
    F::Range: FiniteHomSets,
{
    let c = functor.source_category();
    let cone = c.fiber_product(diagram)?;
    let condition = ConeCondition::fiber_product(c, diagram)?;
    preserves_limit(functor, &cone, &condition, tests, limit)
}

/// Whether `functor` takes the initial object to an initial object.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_initial_object<F: Functor>(
    functor: &F,
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasInitialObject + Clone,
    F::Range: FiniteHomSets + Clone,
{
    preserves_terminal_object(&OppositeFunctor::new(functor), tests, limit)
}

/// Whether `functor` takes the coproduct of `cofactors` to a coproduct.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_coproduct<F: Functor>(
    functor: &F,
    cofactors: &[ObjectOf<F::Source>],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasCoproducts + Clone,
    F::Range: FiniteHomSets + Clone,
{
    preserves_direct_product(&OppositeFunctor::new(functor), cofactors, tests, limit)
}

/// Whether `functor` takes the coequalizer of `morphisms` to one.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_coequalizer<F: Functor>(
    functor: &F,
    morphisms: &[<F::Source as Category>::Morphism],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasCoequalizers + Clone,
    F::Range: FiniteHomSets + Clone,
{
    preserves_equalizer(&OppositeFunctor::new(functor), morphisms, tests, limit)
}

/// Whether `functor` takes the pushout of `diagram` to a pushout.
/// Against `tests`, with the caveat of [`preserves_limit`].
pub fn preserves_pushout<F: Functor>(
    functor: &F,
    diagram: &[<F::Source as Category>::Morphism],
    tests: &[ObjectOf<F::Range>],
    limit: usize,
) -> Result<bool>
where
    F::Source: HasPushouts + Clone,
    F::Range: FiniteHomSets + Clone,
{
    preserves_fiber_product(&OppositeFunctor::new(functor), diagram, tests, limit)
}

/// The axioms of a preadditive category on the given objects: each
/// `Hom(a, b)` is an abelian group (`0` well defined, neutral, `f + (−f) =
/// 0`, commutative, associative over every triple, with `f − g = f +
/// (−g)` and `is_zero` telling `0`), and composition is bilinear, `(f +
/// f') ; g = f ; g + f' ; g` and `f ; (g + g') = f ; g + f ; g'`. Each sum
/// `f + g`, negative `−f` and composite `f ; g` of listed morphisms is
/// computed once, as a position in its listed hom-set (where it must be),
/// and the associativity, commutativity and bilinearity are compared on
/// these positions (see the module documentation, "Axioms, by tables");
/// `f − g` is computed for every pair and compared with the listed `f +
/// (−g)`.
pub fn preadditive_axioms<C: FiniteHomSets + PreAdditive>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let axiom = Error::AxiomFails;
    let listing = Listing::new(c, objects, limit)?;
    let n = objects.len();
    // `sums[i · n + j]`: `f + g` for `f`, `g` in `hom(i, j)`, row `f`.
    let mut sums = Vec::with_capacity(n * n);
    for (i, a) in objects.iter().enumerate() {
        for (j, b) in objects.iter().enumerate() {
            let fs = listing.hom(i, j);
            let m = fs.len();
            let zero = c.zero_morphism(a, b)?;
            if !c.is_well_defined_morphism(&zero) || c.source(&zero) != *a || c.range(&zero) != *b {
                return Err(axiom("0 is not a well-defined morphism a → b"));
            }
            // The position of `−f` for each `f`.
            let mut negatives = Vec::with_capacity(m);
            for f in fs {
                let minus = c.additive_inverse_for_morphisms(f)?;
                if !c.is_well_defined_morphism(&minus) || !c.is_parallel(&minus, f) {
                    return Err(axiom("−f is not a well-defined morphism parallel to f"));
                }
                if !c.is_equal_for_morphisms(&c.addition_for_morphisms(f, &zero)?, f) {
                    return Err(axiom("f + 0 ≠ f"));
                }
                if !c.is_equal_for_morphisms(&c.addition_for_morphisms(f, &minus)?, &zero) {
                    return Err(axiom("f + (−f) ≠ 0"));
                }
                if c.is_zero_for_morphisms(f)? != c.is_equal_for_morphisms(f, &zero) {
                    return Err(axiom("is_zero does not tell 0"));
                }
                let guess = predict(&negatives, 1);
                negatives.push(listing.position(
                    (i, j),
                    &minus,
                    (guess, Find::First),
                    "−f is not among the listed morphisms a → b",
                )?);
            }
            let mut add = Vec::with_capacity(m * m);
            for f in fs {
                for g in fs {
                    let sum = c.addition_for_morphisms(f, g)?;
                    if !c.is_well_defined_morphism(&sum) || !c.is_parallel(&sum, f) {
                        return Err(axiom("f + g is not a well-defined morphism parallel to f"));
                    }
                    let guess = predict(&add, m);
                    add.push(listing.position(
                        (i, j),
                        &sum,
                        (guess, Find::First),
                        "f + g is not among the listed morphisms a → b",
                    )?);
                }
            }
            for x in 0..m {
                for y in 0..m {
                    if add[x * m + y] != add[y * m + x] {
                        return Err(axiom("f + g ≠ g + f"));
                    }
                }
            }
            for (x, f) in fs.iter().enumerate() {
                for (y, g) in fs.iter().enumerate() {
                    let difference = c.subtraction_for_morphisms(f, g)?;
                    if !c.is_equal_for_morphisms(&difference, &fs[add[x * m + negatives[y]]]) {
                        return Err(axiom("f − g ≠ f + (−g)"));
                    }
                }
            }
            for x in 0..m {
                // `f + −` and `(f + g) + −`, against `g + −`.
                let x_plus = row(&add, m, x);
                for (y, &xy) in x_plus.iter().enumerate() {
                    let (xy_plus, y_plus) = (row(&add, m, xy), row(&add, m, y));
                    if !agree(xy_plus, y_plus, x_plus) {
                        return Err(axiom("(f + g) + h ≠ f + (g + h)"));
                    }
                }
            }
            sums.push(add);
        }
    }
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let composites = listing.composites((i, j, k), Find::First, |_| Ok(()))?;
                let (h_ij, h_jk, h_ik) = (
                    listing.hom(i, j).len(),
                    listing.hom(j, k).len(),
                    listing.hom(i, k).len(),
                );
                let (add_ij, add_jk, add_ik) =
                    (&sums[i * n + j], &sums[j * n + k], &sums[i * n + k]);
                // Row `f` of the composites: `f ; −`.
                let then = |f: usize| row(&composites, h_jk, f);
                for f in 0..h_ij {
                    for (f2, &sum) in row(add_ij, h_ij, f).iter().enumerate() {
                        let (sum_then, f_then, f2_then) = (then(sum), then(f), then(f2));
                        for ((&left, &fg), &f2g) in sum_then.iter().zip(f_then).zip(f2_then) {
                            if left != add_ik[fg * h_ik + f2g] {
                                return Err(axiom("(f + f') ; g ≠ f ; g + f' ; g"));
                            }
                        }
                    }
                }
                for f in 0..h_ij {
                    let f_then = then(f);
                    for (g, &fg) in f_then.iter().enumerate() {
                        let (g_plus, fg_plus) = (row(add_jk, h_jk, g), row(add_ik, h_ik, fg));
                        for (&sum, &fg2) in g_plus.iter().zip(f_then) {
                            if f_then[sum] != fg_plus[fg2] {
                                return Err(axiom("f ; (g + g') ≠ f ; g + f ; g'"));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// A direct sum by definition: the biproduct equations `ι_i ; π_j = δ_ij`
/// (identity or zero) and `Σ_i π_i ; ι_i = id`, the universal property of
/// the projections as a product, and that of the injections as a
/// coproduct (a product in the opposite category).
pub fn direct_sum<C: FiniteHomSets + HasDirectSums + Clone>(
    c: &C,
    summands: &[C::Object],
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let sum = c.direct_sum(summands)?;
    if sum.projections.len() != summands.len() || sum.injections.len() != summands.len() {
        return Err(fails(
            "a direct sum has not one projection and one injection per summand",
        ));
    }
    for (i, (a, inj)) in summands.iter().zip(&sum.injections).enumerate() {
        for (j, (b, proj)) in summands.iter().zip(&sum.projections).enumerate() {
            let expected = if i == j {
                c.identity_morphism(a)
            } else {
                c.zero_morphism(a, b)?
            };
            if !c.is_equal_for_morphisms(&c.pre_compose(inj, proj)?, &expected) {
                return Err(fails("biproduct: ι_i ; π_j ≠ δ_ij"));
            }
        }
    }
    let mut total = c.zero_morphism(&sum.vertex, &sum.vertex)?;
    for (proj, inj) in sum.projections.iter().zip(&sum.injections) {
        total = c.addition_for_morphisms(&total, &c.pre_compose(proj, inj)?)?;
    }
    if !c.is_equal_for_morphisms(&total, &c.identity_morphism(&sum.vertex)) {
        return Err(fails("biproduct: Σ π_i ; ι_i ≠ id"));
    }
    let projections = Cone {
        vertex: sum.vertex.clone(),
        legs: sum.projections.clone(),
    };
    limit_for(
        c,
        &projections,
        &ConeCondition::product(summands),
        &|test, tau| c.universal_morphism_into_direct_sum(&sum, test, tau),
        tests,
        limit,
    )?;
    let injections = Cone {
        vertex: sum.vertex.clone(),
        legs: sum.injections.clone(),
    };
    limit_for(
        &Opposite(c.clone()),
        &injections,
        &ConeCondition::product(summands),
        &|test, tau| c.universal_morphism_from_direct_sum(&sum, test, tau),
        tests,
        limit,
    )
}

/// The kernel of `f: A → B` as the equalizer of `f` and `0`, with the
/// kernel lift as its universal morphism.
pub fn kernel<C: FiniteHomSets + HasKernels>(
    c: &C,
    f: &C::Morphism,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cone = c.kernel(f)?;
    let zero = c.zero_morphism(&c.source(f), &c.range(f))?;
    let condition = ConeCondition::equalizer(c, &[f.clone(), zero])?;
    limit_for(
        c,
        &cone,
        &condition,
        &|_, tau| c.kernel_lift(f, &cone, &tau[0]),
        tests,
        limit,
    )
}

/// The cokernel, as a kernel in the opposite category.
pub fn cokernel<C: FiniteHomSets + HasCokernels + Clone>(
    c: &C,
    f: &C::Morphism,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    kernel(&Opposite(c.clone()), f, tests, limit)
}

/// The laws of a homomorphism structure on the given objects (see
/// [`crate::hom_structure`]): `ν` is a bijection `Hom(a, b) →
/// Hom_V(1, H(a, b))` (injective on the listed morphisms, onto as both have
/// as many, and inverted by `interpret_as_morphism`); it is natural, `ν(alpha
/// ; h ; beta) = ν(h) ; H(alpha, beta)` for all listed `alpha: a' → a`, `h: a
/// → b`, `beta: b → b'`; and `H` is a functor `C^op × C → V`, `H(id, id) =
/// id` and `H(alpha' ; alpha, beta ; beta') = H(alpha, beta) ; H(alpha',
/// beta')`, the last over the listed pairs of composable pairs among the
/// objects.
pub fn homomorphism_structure<C>(c: &C, objects: &[C::Object], limit: usize) -> Result<()>
where
    C: FiniteHomSets + HasHomomorphismStructure,
    C::Values: FiniteHomSets,
{
    let v = c.hom_structure_category();
    let one = c.distinguished_object()?;
    let axiom = Error::AxiomFails;
    let n = objects.len();
    let mut homs = Vec::with_capacity(n * n);
    for a in objects {
        for b in objects {
            let listed = c.morphisms(a, b, limit)?;
            let h = c.hom_structure_on_objects(a, b)?;
            let points = v.morphisms(&one, &h, limit)?;
            if points.len() != listed.len() {
                return Err(axiom("|Hom_V(1, H(a, b))| ≠ |Hom(a, b)|"));
            }
            let mut images = Vec::with_capacity(listed.len());
            for f in &listed {
                let x = c.interpret_morphism(f)?;
                if !v.is_well_defined_morphism(&x) || v.source(&x) != one || v.range(&x) != h {
                    return Err(axiom("ν(f) is not a morphism 1 → H(a, b)"));
                }
                if !c.is_equal_for_morphisms(&c.interpret_as_morphism(a, b, &x)?, f) {
                    return Err(axiom("interpreting ν(f) back does not give f"));
                }
                if images.iter().any(|y| v.is_equal_for_morphisms(y, &x)) {
                    return Err(axiom("ν is not injective"));
                }
                images.push(x);
            }
            let id =
                c.hom_structure_on_morphisms(&c.identity_morphism(a), &c.identity_morphism(b))?;
            if !v.is_equal_for_morphisms(&id, &v.identity_morphism(&h)) {
                return Err(axiom("H(id_a, id_b) ≠ id"));
            }
            homs.push((listed, images));
        }
    }
    let hom = |i: usize, j: usize| &homs[i * n + j];
    // Naturality and functoriality, for `alpha: a' → a` and `beta: b → b'`.
    for (i2, i) in (0..n).flat_map(|x| (0..n).map(move |y| (x, y))) {
        for (j, j2) in (0..n).flat_map(|x| (0..n).map(move |y| (x, y))) {
            for alpha in &hom(i2, i).0 {
                for beta in &hom(j, j2).0 {
                    let h_ab = c.hom_structure_on_morphisms(alpha, beta)?;
                    for (h, x) in hom(i, j).0.iter().zip(&hom(i, j).1) {
                        let moved =
                            c.pre_compose_list(&[alpha.clone(), h.clone(), beta.clone()])?;
                        let left = c.interpret_morphism(&moved)?;
                        if !v.is_equal_for_morphisms(&left, &v.pre_compose(x, &h_ab)?) {
                            return Err(axiom("naturality: ν(α ; h ; β) ≠ ν(h) ; H(α, β)"));
                        }
                    }
                    // `H(alpha' ; alpha, beta ; beta')` for `alpha': a'' → a'`
                    // and `beta': b' → b''`.
                    for i3 in 0..n {
                        for j3 in 0..n {
                            for alpha2 in &hom(i3, i2).0 {
                                for beta2 in &hom(j2, j3).0 {
                                    let whole = c.hom_structure_on_morphisms(
                                        &c.pre_compose(alpha2, alpha)?,
                                        &c.pre_compose(beta, beta2)?,
                                    )?;
                                    let parts = v.pre_compose(
                                        &h_ab,
                                        &c.hom_structure_on_morphisms(alpha2, beta2)?,
                                    )?;
                                    if !v.is_equal_for_morphisms(&whole, &parts) {
                                        return Err(axiom(
                                            "H(α' ; α, β ; β') ≠ H(α, β) ; H(α', β')",
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// The limit of a finite diagram, by definition: its cones are tested
/// family by family with [`crate::Diagram::is_cone`] (the equations of a
/// diagram are not those of one [`ConeCondition`]), and its universal
/// morphism is [`HasFiniteLimits::universal_morphism_into_limit`].
pub fn limit_of_diagram<C: FiniteHomSets + HasFiniteLimits>(
    c: &C,
    diagram: &DiagramOf<C>,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cone = c.limit(diagram)?;
    universal_cone(
        c,
        &cone,
        diagram.objects(),
        &|family| diagram.is_cone(c, family),
        &|test, tau| c.universal_morphism_into_limit(diagram, &cone, test, tau),
        tests,
        limit,
    )
}

/// The colimit of a finite diagram, as a limit in the opposite category
/// (with the cocone condition [`crate::Diagram::is_cocone`]).
pub fn colimit_of_diagram<C: FiniteHomSets + HasFiniteColimits + Clone>(
    c: &C,
    diagram: &DiagramOf<C>,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    let cocone = c.colimit(diagram)?;
    universal_cone(
        &Opposite(c.clone()),
        &cocone,
        diagram.objects(),
        &|family| diagram.is_cocone(c, family),
        &|test, tau| c.universal_morphism_from_colimit(diagram, &cocone, test, tau),
        tests,
        limit,
    )
}

/// Whether `f` is a well-defined morphism from `a` to `b`.
fn goes<C: Category>(c: &C, f: &C::Morphism, a: &C::Object, b: &C::Object) -> bool {
    c.is_well_defined_morphism(f) && c.source(f) == *a && c.range(f) == *b
}

/// Whether `f: a → b` and `g: b → a` are inverse.
fn inverse_pair<C: Category>(
    c: &C,
    f: &C::Morphism,
    g: &C::Morphism,
    a: &C::Object,
    b: &C::Object,
) -> Result<bool> {
    Ok(goes(c, f, a, b)
        && goes(c, g, b, a)
        && c.is_equal_for_morphisms(&c.pre_compose(f, g)?, &c.identity_morphism(a))
        && c.is_equal_for_morphisms(&c.pre_compose(g, f)?, &c.identity_morphism(b)))
}

/// The listed morphisms among the objects, with their ends.
fn listed_among<C: FiniteHomSets>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<Vec<(usize, usize, C::Morphism)>> {
    let mut out = Vec::new();
    for (i, a) in objects.iter().enumerate() {
        for (j, b) in objects.iter().enumerate() {
            out.extend(c.morphisms(a, b, limit)?.into_iter().map(|f| (i, j, f)));
        }
    }
    Ok(out)
}

/// The axioms of a monoidal category on the given objects: the unitors and
/// associators are inverse pairs between the right objects; the triangle
/// `α_{a,1,b} ; (id_a ⊗ λ_b) = ρ_a ⊗ id_b` and the pentagon `(α_{a,b,c} ⊗
/// id_d) ; α_{a,b⊗c,d} ; (id_a ⊗ α_{b,c,d}) = α_{a⊗b,c,d} ; α_{a,b,c⊗d}`
/// hold for all pairs and quadruples of the objects; `⊗` is a bifunctor on
/// the listed morphisms among them (ends, `id ⊗ id = id`, `(f ⊗ g) ; (f' ⊗
/// g') = (f ; f') ⊗ (g ; g')`); and the associators and unitors are natural
/// in them.
pub fn monoidal_axioms<C: FiniteHomSets + MonoidalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let axiom = Error::AxiomFails;
    let t = |a: &C::Object, b: &C::Object| c.tensor_product_on_objects(a, b);
    let tm = |f: &C::Morphism, g: &C::Morphism| c.tensor_product_on_morphisms(f, g);
    let id = |a: &C::Object| c.identity_morphism(a);
    let eq = |f: &C::Morphism, g: &C::Morphism| c.is_equal_for_morphisms(f, g);
    let unit = c.tensor_unit()?;
    if !c.is_well_defined_object(&unit) {
        return Err(axiom("the tensor unit is not a well-defined object"));
    }
    for a in objects {
        if !inverse_pair(
            c,
            &c.left_unitor(a)?,
            &c.left_unitor_inverse(a)?,
            &t(&unit, a)?,
            a,
        )? {
            return Err(axiom(
                "the left unitor λ: 1 ⊗ a → a and its inverse are not inverse",
            ));
        }
        if !inverse_pair(
            c,
            &c.right_unitor(a)?,
            &c.right_unitor_inverse(a)?,
            &t(a, &unit)?,
            a,
        )? {
            return Err(axiom(
                "the right unitor ρ: a ⊗ 1 → a and its inverse are not inverse",
            ));
        }
        for b in objects {
            let triangle = c.pre_compose(
                &c.associator_left_to_right(a, &unit, b)?,
                &tm(&id(a), &c.left_unitor(b)?)?,
            )?;
            if !eq(&triangle, &tm(&c.right_unitor(a)?, &id(b))?) {
                return Err(axiom("triangle: α ; (id ⊗ λ) ≠ ρ ⊗ id"));
            }
            for x in objects {
                let (left, right) = (t(&t(a, b)?, x)?, t(a, &t(b, x)?)?);
                let alpha = c.associator_left_to_right(a, b, x)?;
                if !inverse_pair(
                    c,
                    &alpha,
                    &c.associator_right_to_left(a, b, x)?,
                    &left,
                    &right,
                )? {
                    return Err(axiom(
                        "the associator α: (a ⊗ b) ⊗ c → a ⊗ (b ⊗ c) and its inverse are not inverse",
                    ));
                }
                for d in objects {
                    let one_way = c.pre_compose_list(&[
                        tm(&alpha, &id(d))?,
                        c.associator_left_to_right(a, &t(b, x)?, d)?,
                        tm(&id(a), &c.associator_left_to_right(b, x, d)?)?,
                    ])?;
                    let other_way = c.pre_compose(
                        &c.associator_left_to_right(&t(a, b)?, x, d)?,
                        &c.associator_left_to_right(a, b, &t(x, d)?)?,
                    )?;
                    if !eq(&one_way, &other_way) {
                        return Err(axiom("pentagon"));
                    }
                }
            }
        }
    }
    let listed = listed_among(c, objects, limit)?;
    for (i, i2, f) in &listed {
        let lambda = c.pre_compose(&tm(&id(&unit), f)?, &c.left_unitor(&objects[*i2])?)?;
        if !eq(&lambda, &c.pre_compose(&c.left_unitor(&objects[*i])?, f)?) {
            return Err(axiom("naturality of λ"));
        }
        let rho = c.pre_compose(&tm(f, &id(&unit))?, &c.right_unitor(&objects[*i2])?)?;
        if !eq(&rho, &c.pre_compose(&c.right_unitor(&objects[*i])?, f)?) {
            return Err(axiom("naturality of ρ"));
        }
        for (j, j2, g) in &listed {
            let fg = tm(f, g)?;
            let (a, a2, b, b2) = (&objects[*i], &objects[*i2], &objects[*j], &objects[*j2]);
            if !goes(c, &fg, &t(a, b)?, &t(a2, b2)?) {
                return Err(axiom(
                    "f ⊗ g is not a well-defined morphism a ⊗ b → a' ⊗ b'",
                ));
            }
            if !eq(&tm(&id(a), &id(b))?, &id(&t(a, b)?)) {
                return Err(axiom("id ⊗ id ≠ id"));
            }
            for (k, _, f2) in listed.iter().filter(|(k, _, _)| k == i2) {
                debug_assert_eq!(k, i2);
                for (_, _, g2) in listed.iter().filter(|(l, _, _)| l == j2) {
                    let left = c.pre_compose(&fg, &tm(f2, g2)?)?;
                    let right = tm(&c.pre_compose(f, f2)?, &c.pre_compose(g, g2)?)?;
                    if !eq(&left, &right) {
                        return Err(axiom("(f ⊗ g) ; (f' ⊗ g') ≠ (f ; f') ⊗ (g ; g')"));
                    }
                }
            }
            for (l, l2, h) in &listed {
                let (x, x2) = (&objects[*l], &objects[*l2]);
                let left = c.pre_compose(&tm(&fg, h)?, &c.associator_left_to_right(a2, b2, x2)?)?;
                let right =
                    c.pre_compose(&c.associator_left_to_right(a, b, x)?, &tm(f, &tm(g, h)?)?)?;
                if !eq(&left, &right) {
                    return Err(axiom("naturality of α"));
                }
            }
        }
    }
    Ok(())
}

/// The axioms of a braiding on the given objects: `σ_{a,b}: a ⊗ b → b ⊗ a`
/// and its inverse are inverse; the hexagons `α ; σ_{a,b⊗c} ; α = (σ_{a,b} ⊗
/// id) ; α ; (id ⊗ σ_{a,c})` and `α⁻¹ ; σ_{a⊗b,c} ; α⁻¹ = (id ⊗ σ_{b,c}) ; α⁻¹
/// ; (σ_{a,c} ⊗ id)` hold; and `σ` is natural on the listed morphisms. With
/// `symmetric`, also `σ_{a,b} ; σ_{b,a} = id`.
pub fn braided_axioms<C: FiniteHomSets + BraidedMonoidalCategory>(
    c: &C,
    objects: &[C::Object],
    symmetric: bool,
    limit: usize,
) -> Result<()> {
    let axiom = Error::AxiomFails;
    let t = |a: &C::Object, b: &C::Object| c.tensor_product_on_objects(a, b);
    let tm = |f: &C::Morphism, g: &C::Morphism| c.tensor_product_on_morphisms(f, g);
    let id = |a: &C::Object| c.identity_morphism(a);
    let eq = |f: &C::Morphism, g: &C::Morphism| c.is_equal_for_morphisms(f, g);
    let (lr, rl) = (
        |a: &C::Object, b: &C::Object, x: &C::Object| c.associator_left_to_right(a, b, x),
        |a: &C::Object, b: &C::Object, x: &C::Object| c.associator_right_to_left(a, b, x),
    );
    for a in objects {
        for b in objects {
            let sigma = c.braiding(a, b)?;
            if !inverse_pair(c, &sigma, &c.braiding_inverse(a, b)?, &t(a, b)?, &t(b, a)?)? {
                return Err(axiom(
                    "the braiding σ: a ⊗ b → b ⊗ a and its inverse are not inverse",
                ));
            }
            if symmetric && !eq(&c.pre_compose(&sigma, &c.braiding(b, a)?)?, &id(&t(a, b)?)) {
                return Err(axiom("symmetry: σ_{a,b} ; σ_{b,a} ≠ id"));
            }
            for x in objects {
                let one =
                    c.pre_compose_list(&[lr(a, b, x)?, c.braiding(a, &t(b, x)?)?, lr(b, x, a)?])?;
                let two = c.pre_compose_list(&[
                    tm(&sigma, &id(x))?,
                    lr(b, a, x)?,
                    tm(&id(b), &c.braiding(a, x)?)?,
                ])?;
                if !eq(&one, &two) {
                    return Err(axiom("first hexagon"));
                }
                let one =
                    c.pre_compose_list(&[rl(a, b, x)?, c.braiding(&t(a, b)?, x)?, rl(x, a, b)?])?;
                let two = c.pre_compose_list(&[
                    tm(&id(a), &c.braiding(b, x)?)?,
                    rl(a, x, b)?,
                    tm(&c.braiding(a, x)?, &id(b))?,
                ])?;
                if !eq(&one, &two) {
                    return Err(axiom("second hexagon"));
                }
            }
        }
    }
    let listed = listed_among(c, objects, limit)?;
    for (i, i2, f) in &listed {
        for (j, j2, g) in &listed {
            let (a, a2, b, b2) = (&objects[*i], &objects[*i2], &objects[*j], &objects[*j2]);
            let left = c.pre_compose(&tm(f, g)?, &c.braiding(a2, b2)?)?;
            let right = c.pre_compose(&c.braiding(a, b)?, &tm(g, f)?)?;
            if !eq(&left, &right) {
                return Err(axiom("naturality of σ"));
            }
        }
    }
    Ok(())
}

/// The tensor–hom adjunction on the given objects: `ev: [a, b] ⊗ a → b` is
/// well defined, and the transpose and its inverse are inverse bijections
/// `Hom(x ⊗ a, b) ≅ Hom(x, [a, b])` on the listed morphisms, for all `x`,
/// `a`, `b` among the objects.
pub fn closed_monoidal_axioms<C: FiniteHomSets + ClosedMonoidalCategory>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let axiom = Error::AxiomFails;
    for a in objects {
        for b in objects {
            let hom = c.internal_hom_on_objects(a, b)?;
            let ev = c.closed_monoidal_evaluation(a, b)?;
            if !goes(c, &ev, &c.tensor_product_on_objects(&hom, a)?, b) {
                return Err(axiom("ev is not a well-defined morphism [a, b] ⊗ a → b"));
            }
            for x in objects {
                let xa = c.tensor_product_on_objects(x, a)?;
                for f in c.morphisms(&xa, b, limit)? {
                    let g = c.tensor_product_to_internal_hom_adjunction(x, a, b, &f)?;
                    if !goes(c, &g, x, &hom) {
                        return Err(axiom(
                            "the transpose of f: x ⊗ a → b is not a morphism x → [a, b]",
                        ));
                    }
                    let back = c.internal_hom_to_tensor_product_adjunction(a, b, &g)?;
                    if !c.is_equal_for_morphisms(&back, &f) {
                        return Err(axiom("(λf ⊗ id) ; ev ≠ f"));
                    }
                }
                for g in c.morphisms(x, &hom, limit)? {
                    let f = c.internal_hom_to_tensor_product_adjunction(a, b, &g)?;
                    let again = c.tensor_product_to_internal_hom_adjunction(x, a, b, &f)?;
                    if !c.is_equal_for_morphisms(&again, &g) {
                        return Err(axiom("λ((g ⊗ id) ; ev) ≠ g"));
                    }
                }
            }
        }
    }
    Ok(())
}

/// The subobject classifier by definition, on the given objects: `true: 1
/// → Ω` is well defined; for every listed `χ: a → Ω`, its subobject `m: S →
/// a` makes `m ; χ = ! ; true` a pullback (checked as a limit against
/// `tests`, see [`limit_cone`]; a pullback of the monomorphism `true` is a
/// monomorphism) and is classified by `χ` again (so `χ ↦ m` is injective);
/// and every listed monomorphism `m: s → a` among the objects (a morphism
/// whose kernel pair is trivial, by [`limit_cone`] of `(s, [id, id])`) is
/// the pullback of `true` along its classifying morphism (so `χ ↦ m` is
/// onto the listed subobjects).
pub fn subobject_classifier<C>(
    c: &C,
    objects: &[C::Object],
    tests: &[C::Object],
    limit: usize,
) -> Result<()>
where
    C: FiniteHomSets + HasSubobjectClassifier,
{
    let omega = c.subobject_classifier()?;
    let one = c.terminal_object()?;
    let truth = c.truth_morphism()?;
    if !goes(c, &truth, &one, &omega) {
        return Err(Error::AxiomFails(
            "true is not a well-defined morphism 1 → Ω",
        ));
    }
    let pullback = |m: &C::Morphism, chi: &C::Morphism| -> Result<bool> {
        let s = c.source(m);
        let cone = Cone {
            vertex: s.clone(),
            legs: vec![
                m.clone(),
                c.universal_morphism_into_terminal_object(&one, &s)?,
            ],
        };
        let condition = ConeCondition::fiber_product(c, &[chi.clone(), truth.clone()])?;
        if !condition.is_cone(c, &cone.legs) {
            return Ok(false);
        }
        limit_cone(c, &cone, &condition, tests, limit)
    };
    for a in objects {
        for chi in c.morphisms(a, &omega, limit)? {
            let m = c.subobject(&chi)?;
            if c.range(&m) != *a || !pullback(&m, &chi)? {
                return Err(Error::AxiomFails(
                    "the subobject of χ is not the pullback of true along χ",
                ));
            }
            if !c.is_equal_for_morphisms(&c.classifying_morphism(&m)?, &chi) {
                return Err(Error::AxiomFails(
                    "the subobject of χ is not classified by χ",
                ));
            }
        }
        for s in objects {
            for m in c.morphisms(s, a, limit)? {
                let pair = Cone {
                    vertex: s.clone(),
                    legs: vec![c.identity_morphism(s), c.identity_morphism(s)],
                };
                let kernel_pair = ConeCondition::fiber_product(c, &[m.clone(), m.clone()])?;
                if !limit_cone(c, &pair, &kernel_pair, tests, limit)? {
                    continue;
                }
                let chi = c.classifying_morphism(&m)?;
                if !goes(c, &chi, a, &omega) || !pullback(&m, &chi)? {
                    return Err(Error::AxiomFails(
                        "a monomorphism is not the pullback of true along its classifying morphism",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The Heyting algebra of subobjects by definition, against `subobjects`
/// (monomorphisms into one object `a`, say all of them): `m ≤ n` is that
/// some listed `u` has `u ; n = m`, and `is_subobject_contained` must agree
/// with it on every pair (also of the results below). Then, for all `m`,
/// `n`, `k` of the list: `k ≤ ⊤` and `⊥ ≤ k`; `m ∧ n` is below `m` and `n`
/// and above every `k` below both; `m ∨ n` dually; `k ≤ (m ⇒ n)` iff `k ∧
/// m ≤ n`; and `k ≤ ¬m` iff `k ∧ m ≤ ⊥`. With every subobject in the list,
/// these determine each operation up to isomorphism.
pub fn subobject_lattice<C>(c: &C, subobjects: &[C::Morphism], limit: usize) -> Result<()>
where
    C: FiniteHomSets + HasSubobjectLattice,
{
    let Some(first) = subobjects.first() else {
        return Ok(());
    };
    let a = c.range(first);
    if subobjects.iter().any(|m| c.range(m) != a) {
        return Err(Error::NotADiagram);
    }
    let below = |m: &C::Morphism, n: &C::Morphism| -> Result<bool> {
        let defined = c
            .morphisms(&c.source(m), &c.source(n), limit)?
            .iter()
            .any(|u| {
                c.pre_compose(u, n)
                    .is_ok_and(|un| c.is_equal_for_morphisms(&un, m))
            });
        if defined != c.is_subobject_contained(m, n)? {
            return Err(Error::AxiomFails(
                "is_subobject_contained disagrees with factoring through",
            ));
        }
        Ok(defined)
    };
    let axiom = Error::AxiomFails;
    let (top, bottom) = (c.top_subobject(&a)?, c.bottom_subobject(&a)?);
    for k in subobjects {
        if !below(k, &top)? || !below(&bottom, k)? {
            return Err(axiom("⊥ ≤ k ≤ ⊤ fails"));
        }
    }
    for m in subobjects {
        let negation = c.pseudo_complement_subobject(m)?;
        for n in subobjects {
            let (meet, join) = (c.intersection_subobject(m, n)?, c.union_subobject(m, n)?);
            let implication = c.implication_subobject(m, n)?;
            if !below(&meet, m)? || !below(&meet, n)? || !below(m, &join)? || !below(n, &join)? {
                return Err(axiom("m ∧ n ≤ m, n ≤ m ∨ n fails"));
            }
            for k in subobjects {
                if below(k, m)? && below(k, n)? && !below(k, &meet)? {
                    return Err(axiom("m ∧ n is not the greatest lower bound"));
                }
                if below(m, k)? && below(n, k)? && !below(&join, k)? {
                    return Err(axiom("m ∨ n is not the least upper bound"));
                }
                let k_and_m = c.intersection_subobject(k, m)?;
                if below(k, &implication)? != below(&k_and_m, n)? {
                    return Err(axiom("k ≤ (m ⇒ n) iff k ∧ m ≤ n fails"));
                }
                if below(k, &negation)? != below(&k_and_m, &bottom)? {
                    return Err(axiom("k ≤ ¬m iff k ∧ m ≤ ⊥ fails"));
                }
            }
        }
    }
    Ok(())
}
