//! Limits in a category with finitely many objects and finite hom-sets,
//! found by search: a cone is a limit iff, for every object `T`, the map
//! `Hom(T, P) → {cones from T}` is a bijection (see [`crate::check`]), and
//! there are finitely many candidates `(P, legs)`. Colimits are limits in
//! [`crate::Opposite`]. This decides existence, so a finite category
//! without, say, a product of two objects is told so.
use crate::category::{Category, FiniteHomSets, FiniteObjects};
use crate::error::{Error, Result};
use crate::limits::{Cone, ConeOf};

/// The first limit `(P, legs)` over `ends` (in the order of the objects and
/// of the families of legs), or `None`; `is_cone` is the cone condition.
pub fn limit<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    ends: &[C::Object],
    is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    limit: usize,
) -> Result<Option<ConeOf<C>>> {
    let objects = c.objects();
    // The cones from every object, computed once.
    let mut cones_from: Vec<Vec<Vec<C::Morphism>>> = Vec::with_capacity(objects.len());
    for t in &objects {
        cones_from.push(cones(c, t, ends, is_cone, limit)?);
    }
    for (p, candidates) in objects.iter().zip(&cones_from) {
        'legs: for legs in candidates {
            for (t, cones) in objects.iter().zip(&cones_from) {
                let into = c.morphisms(t, p, limit)?;
                if into.len() != cones.len() {
                    continue 'legs;
                }
                // Injective on `Hom(T, P)`, into the cones, so a bijection.
                let images: Vec<Vec<C::Morphism>> = into
                    .iter()
                    .map(|u| {
                        legs.iter()
                            .map(|l| c.pre_compose(u, l))
                            .collect::<Result<Vec<_>>>()
                    })
                    .collect::<Result<_>>()?;
                for (i, a) in images.iter().enumerate() {
                    if images[..i].iter().any(|b| same(c, a, b)) {
                        continue 'legs;
                    }
                }
            }
            return Ok(Some(Cone {
                vertex: p.clone(),
                legs: legs.clone(),
            }));
        }
    }
    Ok(None)
}

/// The unique `u: T → P` with `u ; legs[i] = tau[i]` (a universal morphism
/// into a limit found by [`limit`]), or [`Error::NotACone`].
pub fn universal_morphism<C: FiniteHomSets>(
    c: &C,
    cone: &ConeOf<C>,
    test: &C::Object,
    tau: &[C::Morphism],
    limit: usize,
) -> Result<C::Morphism> {
    if tau.len() != cone.legs.len() {
        return Err(Error::NotACone);
    }
    for u in c.morphisms(test, &cone.vertex, limit)? {
        let image = cone
            .legs
            .iter()
            .map(|l| c.pre_compose(&u, l))
            .collect::<Result<Vec<_>>>()?;
        if same(c, &image, tau) {
            return Ok(u);
        }
    }
    Err(Error::NotACone)
}

/// The families `(τ_i: T → ends[i])` that are cones.
fn cones<C: FiniteHomSets>(
    c: &C,
    t: &C::Object,
    ends: &[C::Object],
    is_cone: &dyn Fn(&[C::Morphism]) -> bool,
    limit: usize,
) -> Result<Vec<Vec<C::Morphism>>> {
    let homs: Vec<Vec<C::Morphism>> = ends
        .iter()
        .map(|e| c.morphisms(t, e, limit))
        .collect::<Result<_>>()?;
    let mut out = Vec::new();
    if homs.iter().any(Vec::is_empty) {
        return Ok(out);
    }
    let mut position = vec![0usize; homs.len()];
    'families: loop {
        let family: Vec<C::Morphism> = position
            .iter()
            .zip(&homs)
            .map(|(&p, h)| h[p].clone())
            .collect();
        if is_cone(&family) {
            if out.len() == limit {
                return Err(Error::LimitExceeded { limit });
            }
            out.push(family);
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
        return Ok(out);
    }
}

fn same<C: Category>(c: &C, a: &[C::Morphism], b: &[C::Morphism]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| c.is_equal_for_morphisms(x, y))
}

/// `tau ; f` is the same for every `f` in `morphisms`.
fn equalizes<C: Category>(c: &C, morphisms: &[C::Morphism], tau: &C::Morphism) -> bool {
    let composites: Option<Vec<C::Morphism>> = morphisms
        .iter()
        .map(|f| c.pre_compose(tau, f).ok())
        .collect();
    composites.is_some_and(|cs| {
        cs.windows(2)
            .all(|w| c.is_equal_for_morphisms(&w[0], &w[1]))
    })
}
/// The family has one source and `family[i] ; diagram[i]` is the same for
/// every `i`.
fn commutes<C: Category>(c: &C, family: &[C::Morphism], diagram: &[C::Morphism]) -> bool {
    family.len() == diagram.len()
        && family
            .windows(2)
            .all(|w| c.source(&w[0]) == c.source(&w[1]))
        && {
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
}

/// A terminal object, by search.
pub fn terminal_object<C: FiniteHomSets + FiniteObjects>(c: &C, bound: usize) -> Result<C::Object> {
    limit(c, &[], &|_| true, bound)?
        .map(|cone| cone.vertex)
        .ok_or(Error::DoesNotExist("terminal object"))
}
/// The morphism into a terminal object found by search.
pub fn into_terminal<C: FiniteHomSets>(
    c: &C,
    t: &C::Object,
    a: &C::Object,
    bound: usize,
) -> Result<C::Morphism> {
    let cone = Cone {
        vertex: t.clone(),
        legs: Vec::new(),
    };
    universal_morphism(c, &cone, a, &[], bound)
}
/// A direct product of `factors`, by search.
pub fn direct_product<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    factors: &[C::Object],
    bound: usize,
) -> Result<ConeOf<C>> {
    limit(
        c,
        factors,
        &|family| {
            family
                .windows(2)
                .all(|w| c.source(&w[0]) == c.source(&w[1]))
        },
        bound,
    )?
    .ok_or(Error::DoesNotExist("direct product"))
}
/// An equalizer of parallel `morphisms`, by search.
pub fn equalizer<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    morphisms: &[C::Morphism],
    bound: usize,
) -> Result<ConeOf<C>> {
    let first = morphisms.first().ok_or(Error::NotParallel)?;
    if morphisms.iter().any(|f| !c.is_parallel(f, first)) {
        return Err(Error::NotParallel);
    }
    limit(
        c,
        &[c.source(first)],
        &|family| equalizes(c, morphisms, &family[0]),
        bound,
    )?
    .ok_or(Error::DoesNotExist("equalizer"))
}
/// The universal morphism into an equalizer found by search.
pub fn into_equalizer<C: FiniteHomSets>(
    c: &C,
    morphisms: &[C::Morphism],
    equalizer: &ConeOf<C>,
    tau: &C::Morphism,
    bound: usize,
) -> Result<C::Morphism> {
    if !equalizes(c, morphisms, tau) {
        return Err(Error::NotACone);
    }
    universal_morphism(
        c,
        equalizer,
        &c.source(tau),
        std::slice::from_ref(tau),
        bound,
    )
}
/// A fiber product of a cospan, by search.
pub fn fiber_product<C: FiniteHomSets + FiniteObjects>(
    c: &C,
    diagram: &[C::Morphism],
    bound: usize,
) -> Result<ConeOf<C>> {
    let first = diagram.first().ok_or(Error::NotADiagram)?;
    if diagram.iter().any(|f| c.range(f) != c.range(first)) {
        return Err(Error::NotADiagram);
    }
    let ends: Vec<C::Object> = diagram.iter().map(|f| c.source(f)).collect();
    limit(c, &ends, &|family| commutes(c, family, diagram), bound)?
        .ok_or(Error::DoesNotExist("fiber product"))
}
/// The universal morphism into a fiber product found by search.
pub fn into_fiber_product<C: FiniteHomSets>(
    c: &C,
    diagram: &[C::Morphism],
    fiber_product: &ConeOf<C>,
    tau: &[C::Morphism],
    bound: usize,
) -> Result<C::Morphism> {
    if tau.is_empty() || !commutes(c, tau, diagram) {
        return Err(Error::NotACone);
    }
    universal_morphism(c, fiber_product, &c.source(&tau[0]), tau, bound)
}
