//! Universal properties and category axioms checked by definition, in
//! categories whose hom-sets can be listed ([`FiniteHomSets`]). The tests
//! certify every construction of this crate with these checks.
//!
//! **Limits.** A cone `(P, λ_i: P → D_i)` is a limit iff for every test
//! object `T` the map `Φ_T: Hom(T, P) → {cones from T}`, `u ↦ (u ; λ_i)`,
//! is a bijection. It is checked as stated: every `Φ_T(u)` is a cone,
//! `Φ_T` is injective, and the cones from `T` (listed as the families
//! `(τ_i ∈ Hom(T, D_i))` satisfying the cone condition) are as many as the
//! morphisms `T → P`. Then the universal morphism of each cone must be its
//! preimage. Colimits are limits in the opposite category, so the same
//! check runs on [`Opposite`].
use crate::category::{Category, FiniteHomSets, Opposite};
use crate::error::{Error, Result};
use crate::limits::{
    ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts,
    HasInitialObject, HasPushouts, HasTerminalObject,
};

/// The universal morphism of a cone from a test object.
pub type Universal<'a, C> = dyn Fn(&<C as Category>::Object, &[<C as Category>::Morphism]) -> Result<<C as Category>::Morphism>
    + 'a;

/// The universal property of `cone` over the objects `ends` (where the legs
/// go), for each object of `tests` (see the module documentation).
/// `is_cone` is the cone condition on a family of morphisms from a test
/// object; `universal` computes the universal morphism of a cone. Hom-sets
/// larger than `limit` are an error.
pub fn universal_cone<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    ends: &[C::Object],
    is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    universal: &Universal<'_, C>,
    tests: &[C::Object],
    limit: usize,
) -> Result<()> {
    if cone.legs.len() != ends.len()
        || cone
            .legs
            .iter()
            .zip(ends)
            .any(|(l, e)| c.source(l) != cone.vertex || c.range(l) != *e)
    {
        return Err(Error::UniversalPropertyFails("the legs"));
    }
    if !is_cone(&cone.legs) {
        return Err(Error::UniversalPropertyFails("the legs do not form a cone"));
    }
    for t in tests {
        let into_vertex = c.morphisms(t, &cone.vertex, limit)?;
        let images: Vec<Vec<C::Morphism>> = into_vertex
            .iter()
            .map(|u| {
                cone.legs
                    .iter()
                    .map(|l| c.pre_compose(u, l))
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<_>>()?;
        if images.iter().any(|family| !is_cone(family)) {
            return Err(Error::UniversalPropertyFails("a composite is not a cone"));
        }
        for (i, a) in images.iter().enumerate() {
            if images[..i].iter().any(|b| same_family(c, a, b)) {
                return Err(Error::UniversalPropertyFails("uniqueness"));
            }
        }
        let homs: Vec<Vec<C::Morphism>> = ends
            .iter()
            .map(|e| c.morphisms(t, e, limit))
            .collect::<Result<_>>()?;
        let mut cones = 0usize;
        let mut position = vec![0usize; homs.len()];
        if homs.iter().all(|h| !h.is_empty()) {
            'families: loop {
                let family: Vec<C::Morphism> = position
                    .iter()
                    .zip(&homs)
                    .map(|(&p, h)| h[p].clone())
                    .collect();
                if is_cone(&family) {
                    cones += 1;
                    let u = universal(t, &family)?;
                    if c.source(&u) != *t || c.range(&u) != cone.vertex {
                        return Err(Error::UniversalPropertyFails(
                            "the universal morphism has the wrong ends",
                        ));
                    }
                    let image = cone
                        .legs
                        .iter()
                        .map(|l| c.pre_compose(&u, l))
                        .collect::<Result<Vec<_>>>()?;
                    if !same_family(c, &image, &family) {
                        return Err(Error::UniversalPropertyFails("the universal morphism"));
                    }
                } else if universal(t, &family).is_ok() {
                    return Err(Error::UniversalPropertyFails(
                        "a universal morphism of a non-cone",
                    ));
                }
                let mut i = position.len();
                while i > 0 {
                    i -= 1;
                    position[i] += 1;
                    if position[i] < homs[i].len() {
                        continue 'families;
                    }
                    position[i] = 0;
                }
                break;
            }
        }
        if cones != into_vertex.len() {
            return Err(Error::UniversalPropertyFails("existence"));
        }
    }
    Ok(())
}

fn same_family<C: Category>(c: &C, a: &[C::Morphism], b: &[C::Morphism]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| c.is_equal_for_morphisms(x, y))
}
/// All morphisms of a family have the same source.
fn common_source<C: Category>(c: &C, family: &[C::Morphism]) -> bool {
    family
        .windows(2)
        .all(|w| c.source(&w[0]) == c.source(&w[1]))
}
/// `family[i] ; diagram[i]` is the same morphism for every `i`.
fn commutes<C: Category>(c: &C, family: &[C::Morphism], diagram: &[C::Morphism]) -> bool {
    let composites: Option<Vec<C::Morphism>> = family
        .iter()
        .zip(diagram)
        .map(|(t, f)| c.pre_compose(t, f).ok())
        .collect();
    composites.is_some_and(|cs| {
        cs.windows(2)
            .all(|w| c.is_equal_for_morphisms(&w[0], &w[1]))
    })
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
    universal_cone(
        c,
        &cone,
        &[],
        &|_| true,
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
    universal_cone(
        c,
        &cone,
        factors,
        &|family| common_source(c, family),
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
    let a = c.source(&morphisms[0]);
    universal_cone(
        c,
        &cone,
        &[a],
        &|family| {
            let composites: Option<Vec<C::Morphism>> = morphisms
                .iter()
                .map(|f| c.pre_compose(&family[0], f).ok())
                .collect();
            composites.is_some_and(|cs| {
                cs.windows(2)
                    .all(|w| c.is_equal_for_morphisms(&w[0], &w[1]))
            })
        },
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
    let ends: Vec<C::Object> = diagram.iter().map(|f| c.source(f)).collect();
    universal_cone(
        c,
        &cone,
        &ends,
        &|family| common_source(c, family) && commutes(c, family, diagram),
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

/// The category axioms on the given objects: identities have the right
/// ends and are neutral, composites have the right ends, and composition is
/// associative, over every morphism among `objects`.
pub fn category_axioms<C: FiniteHomSets>(c: &C, objects: &[C::Object], limit: usize) -> Result<()> {
    let mut hom = Vec::new();
    for a in objects {
        let mut row = Vec::new();
        for b in objects {
            row.push(c.morphisms(a, b, limit)?);
        }
        hom.push(row);
    }
    let n = objects.len();
    for (i, a) in objects.iter().enumerate() {
        let id = c.identity_morphism(a);
        if c.source(&id) != *a || c.range(&id) != *a || !c.is_well_defined_morphism(&id) {
            return Err(Error::AxiomFails("identity"));
        }
        for j in 0..n {
            for f in &hom[i][j] {
                let left = c.pre_compose(&id, f)?;
                let right = c.pre_compose(f, &c.identity_morphism(&objects[j]))?;
                if !c.is_equal_for_morphisms(&left, f) || !c.is_equal_for_morphisms(&right, f) {
                    return Err(Error::AxiomFails("identity law"));
                }
            }
        }
    }
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                for f in &hom[i][j] {
                    for g in &hom[j][k] {
                        let fg = c.pre_compose(f, g)?;
                        if c.source(&fg) != objects[i] || c.range(&fg) != objects[k] {
                            return Err(Error::AxiomFails("ends of a composite"));
                        }
                        for h in hom[k].iter().flatten() {
                            let left = c.pre_compose(&fg, h)?;
                            let right = c.pre_compose(f, &c.pre_compose(g, h)?)?;
                            if !c.is_equal_for_morphisms(&left, &right) {
                                return Err(Error::AxiomFails("associativity"));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
