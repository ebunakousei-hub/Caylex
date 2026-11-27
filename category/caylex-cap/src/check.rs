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
use crate::additive::{HasCokernels, HasDirectSums, HasKernels, PreAdditive};
use crate::category::{Category, FiniteHomSets, Opposite};
use crate::error::{Error, Result};
use crate::functor::{DomainOf, Functor, NaturalTransformation, ObjectOf, OppositeFunctor};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject,
};
use crate::search::{ConeCondition, Families, same_family};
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
    verify_cone(c, cone, ends, is_cone, Some(universal), tests, limit)?.map_err(fails)
}

/// Whether `cone`, a cone for `condition`, is a limit against every
/// object of `tests`: whether steps 2 and 3 of the module documentation
/// hold (uniqueness and existence; they need no universal morphism).
/// [`Error::UniversalPropertyFails`] if `cone` is not a cone or step 1
/// fails.
///
/// This is what a functor must do to a limit cone to preserve it (see
/// [`preserves_limit`]). `false` is conclusive: the cone is not a limit.
/// `true` is, in general, only the necessary condition for the objects of
/// `tests`; it is sufficient when a limit `L` exists and the test objects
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
    let verdict = verify_cone(
        c,
        cone,
        condition.ends(),
        &|family| condition.is_cone(c, family),
        None,
        tests,
        limit,
    )?;
    Ok(verdict.is_ok())
}

/// Whether a cone is a limit: `Err(what)` names the step that fails, 2 or
/// 3, the answer "not a limit"; any other failure is an [`Error`].
type Verdict = std::result::Result<(), &'static str>;

/// Steps 1 to 3, and 4 and 5 when `universal` is given.
fn verify_cone<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    ends: &[C::Object],
    is_cone: &dyn Fn(&[C::Morphism]) -> bool,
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
    if !is_cone(&cone.legs) {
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
        if !images.iter().all(|image| is_cone(image)) {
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
        // morphisms into the vertex, and a bijection iff as many.
        let lists = || homs.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let flags: Vec<bool> = Families::new(lists()).map(|f| is_cone(&f)).collect();
        if flags.iter().filter(|&&f| f).count() != into_vertex.len() {
            return Ok(Err(
                "existence: a test object has more cones than morphisms to the vertex",
            ));
        }
        // 4 and 5. The universal morphisms.
        let Some(universal) = universal else {
            continue;
        };
        for (family, cone_flag) in Families::new(lists()).zip(flags) {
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
    universal_cone(
        c,
        cone,
        condition.ends(),
        &|family| condition.is_cone(c, family),
        universal,
        tests,
        limit,
    )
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

/// The category axioms on the given objects, over every morphism among
/// them: the listed morphisms are well defined with the ends of their
/// hom-set; identities are well-defined endomorphisms and neutral on both
/// sides; composites are well defined with the right ends; and composition
/// is associative. Associativity is checked around each middle morphism
/// `g: b → c`: the composites `f ; g` and `g ; h`, for every `f` into `b`
/// and `h` out of `c`, are computed once and `(f ; g) ; h = f ; (g ; h)`
/// is compared for every pair.
pub fn category_axioms<C: FiniteHomSets>(c: &C, objects: &[C::Object], limit: usize) -> Result<()> {
    let hom: Vec<Vec<Vec<C::Morphism>>> = objects
        .iter()
        .map(|a| {
            objects
                .iter()
                .map(|b| c.morphisms(a, b, limit))
                .collect::<Result<_>>()
        })
        .collect::<Result<_>>()?;
    for (row, a) in hom.iter().zip(objects) {
        for (fs, b) in row.iter().zip(objects) {
            if fs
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
    for (row, id) in hom.iter().zip(&identities) {
        for (fs, id_b) in row.iter().zip(&identities) {
            for f in fs {
                if !c.is_equal_for_morphisms(&c.pre_compose(id, f)?, f) {
                    return Err(Error::AxiomFails("left identity law: id ; f ≠ f"));
                }
                if !c.is_equal_for_morphisms(&c.pre_compose(f, id_b)?, f) {
                    return Err(Error::AxiomFails("right identity law: f ; id ≠ f"));
                }
            }
        }
    }
    let n = objects.len();
    for j in 0..n {
        for k in 0..n {
            for g in &hom[j][k] {
                // `f ; g` for every `f` into `objects[j]`.
                let mut before = Vec::new();
                for (i, a) in objects.iter().enumerate() {
                    for f in &hom[i][j] {
                        let fg = c.pre_compose(f, g)?;
                        if !c.is_well_defined_morphism(&fg)
                            || c.source(&fg) != *a
                            || c.range(&fg) != objects[k]
                        {
                            return Err(Error::AxiomFails(
                                "a composite f ; g is not a well-defined morphism from the source of f to the range of g",
                            ));
                        }
                        before.push((f, fg));
                    }
                }
                // `g ; h` for every `h` out of `objects[k]`.
                let after: Vec<(&C::Morphism, C::Morphism)> = hom[k]
                    .iter()
                    .flatten()
                    .map(|h| Ok((h, c.pre_compose(g, h)?)))
                    .collect::<Result<_>>()?;
                for (f, fg) in &before {
                    for (h, gh) in &after {
                        let left = c.pre_compose(fg, h)?;
                        let right = c.pre_compose(f, gh)?;
                        if !c.is_equal_for_morphisms(&left, &right) {
                            return Err(Error::AxiomFails(
                                "associativity: (f ; g) ; h ≠ f ; (g ; h)",
                            ));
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
/// composable pair (each `F f` computed once).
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
    // `hom[i][j]`: the morphisms `objects[i] → objects[j]` with their images.
    let mut hom = Vec::with_capacity(objects.len());
    for (a, fa) in objects.iter().zip(&images) {
        let mut row = Vec::with_capacity(objects.len());
        for (b, fb) in objects.iter().zip(&images) {
            let mut pairs = Vec::new();
            for f in c.morphisms(a, b, limit)? {
                let image = functor.apply_morphism(&f)?;
                if !d.is_well_defined_morphism(&image)
                    || d.source(&image) != *fa
                    || d.range(&image) != *fb
                {
                    return Err(Error::AxiomFails(
                        "F f is not a well-defined morphism from F a to F b",
                    ));
                }
                pairs.push((f, image));
            }
            row.push(pairs);
        }
        hom.push(row);
    }
    let n = objects.len();
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                for (f, ff) in &hom[i][j] {
                    for (g, fg) in &hom[j][k] {
                        let left = functor.apply_morphism(&c.pre_compose(f, g)?)?;
                        if !d.is_equal_for_morphisms(&left, &d.pre_compose(ff, fg)?) {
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
/// `F` preserves it (with the caveat of [`limit_cone`] on the test
/// objects). [`Error::NotACone`] if `cone` is not a cone, and
/// [`Error::AxiomFails`] if its image is not one, which no functor does.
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
    if !condition.is_cone(c, &cone.legs) {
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
    if image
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
/// f') ; g = f ; g + f' ; g` and `f ; (g + g') = f ; g + f ; g'`.
pub fn preadditive_axioms<C: FiniteHomSets + PreAdditive>(
    c: &C,
    objects: &[C::Object],
    limit: usize,
) -> Result<()> {
    let axiom = Error::AxiomFails;
    let mut hom = Vec::with_capacity(objects.len());
    for a in objects {
        let mut row = Vec::with_capacity(objects.len());
        for b in objects {
            let fs = c.morphisms(a, b, limit)?;
            let zero = c.zero_morphism(a, b)?;
            if !c.is_well_defined_morphism(&zero) || c.source(&zero) != *a || c.range(&zero) != *b {
                return Err(axiom("0 is not a well-defined morphism a → b"));
            }
            for f in &fs {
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
                for g in &fs {
                    let sum = c.addition_for_morphisms(f, g)?;
                    if !c.is_well_defined_morphism(&sum) || !c.is_parallel(&sum, f) {
                        return Err(axiom("f + g is not a well-defined morphism parallel to f"));
                    }
                    if !c.is_equal_for_morphisms(&sum, &c.addition_for_morphisms(g, f)?) {
                        return Err(axiom("f + g ≠ g + f"));
                    }
                    let minus_g = c.additive_inverse_for_morphisms(g)?;
                    if !c.is_equal_for_morphisms(
                        &c.subtraction_for_morphisms(f, g)?,
                        &c.addition_for_morphisms(f, &minus_g)?,
                    ) {
                        return Err(axiom("f − g ≠ f + (−g)"));
                    }
                    for h in &fs {
                        let left = c.addition_for_morphisms(&sum, h)?;
                        let right =
                            c.addition_for_morphisms(f, &c.addition_for_morphisms(g, h)?)?;
                        if !c.is_equal_for_morphisms(&left, &right) {
                            return Err(axiom("(f + g) + h ≠ f + (g + h)"));
                        }
                    }
                }
            }
            row.push(fs);
        }
        hom.push(row);
    }
    let n = objects.len();
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                let (fs, gs) = (&hom[i][j], &hom[j][k]);
                for f in fs {
                    for g in gs {
                        let fg = c.pre_compose(f, g)?;
                        for f2 in fs {
                            let left = c.pre_compose(&c.addition_for_morphisms(f, f2)?, g)?;
                            let right = c.addition_for_morphisms(&fg, &c.pre_compose(f2, g)?)?;
                            if !c.is_equal_for_morphisms(&left, &right) {
                                return Err(axiom("(f + f') ; g ≠ f ; g + f' ; g"));
                            }
                        }
                        for g2 in gs {
                            let left = c.pre_compose(f, &c.addition_for_morphisms(g, g2)?)?;
                            let right = c.addition_for_morphisms(&fg, &c.pre_compose(f, g2)?)?;
                            if !c.is_equal_for_morphisms(&left, &right) {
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
