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
use crate::category::{Category, FiniteHomSets, Opposite};
use crate::error::{Error, Result};
use crate::limits::{
    ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts,
    HasInitialObject, HasPushouts, HasTerminalObject,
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
            return Err(fails(
                "uniqueness: two morphisms from a test object to the vertex give the same cone",
            ));
        }
        // 3. Existence: by 1 and 2 there are at least as many cones as
        // morphisms into the vertex, and a bijection iff as many.
        let lists = || homs.iter().map(Vec::as_slice).collect::<Vec<_>>();
        let flags: Vec<bool> = Families::new(lists()).map(|f| is_cone(&f)).collect();
        if flags.iter().filter(|&&f| f).count() != into_vertex.len() {
            return Err(fails(
                "existence: a test object has more cones than morphisms to the vertex",
            ));
        }
        // 4 and 5. The universal morphisms.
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
    Ok(())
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
