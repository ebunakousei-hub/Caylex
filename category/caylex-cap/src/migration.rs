//! Data migration along a functor `F: C → D` as functors between the
//! categories of `C`-sets and `D`-sets (Catlab's `DataMigrations`, `Δ`, `Σ`
//! and `Π`, from my knowledge of it): `Σ_F ⊣ Δ_F ⊣ Π_F`, with [`Restriction`]
//! for `Δ_F` and the units and counits of both adjunctions as natural
//! transformations. The objects are computed by `caylex_fincat`
//! (`Copresheaf::left_kan`, `Copresheaf::right_kan`, the pointwise Kan
//! extension formulas); here are the actions on morphisms, from the
//! universal properties.
//!
//! **`Σ_F` on morphisms.** `Σ_F X` comes with the unit `η_X: X → Δ_F Σ_F
//! X`, and every element of `(Σ_F X)(d)` is `(Σ_F X)(g)(η_c x)` for some `g:
//! F c → d` and `x ∈ X(c)` (its classes are those of the triples `(c, g,
//! x)`). For `α: X → X'`, `Σ_F α` is the unique natural map with `η_X ; Δ_F
//! (Σ_F α) = α ; η_{X'}`, so it sends `(Σ_F X)(g)(η_c x)` to `(Σ_F X')(g)(η'_c
//! (α_c x))`. It is computed on every triple; that the triples agree on
//! each element, and reach every element, is checked (an error
//! otherwise), and the result is checked to be natural.
//!
//! **`Π_F` on morphisms.** `Π_F X` comes with the counit `ε_X: Δ_F Π_F X →
//! X`, and an element `y` of `(Π_F X)(e)` is determined by its coordinates
//! `ε_c((Π_F X)(g) y)` for `g: e → F c` (it is the family of them). So `Π_F
//! α` sends `y` to the element of `(Π_F X')(e)` whose coordinates are the
//! images under `α_c` of those of `y`, looked up (an error if there is none,
//! which the limit formula excludes).
//!
//! **Units and counits.** `Σ_F ⊣ Δ_F`: `η_X` from `left_kan`, `ε_Y: Σ_F Δ_F
//! Y → Y`, `(Σ_F Δ_F Y)(g)(η_c y) ↦ Y(g) y`. `Δ_F ⊣ Π_F`: `η_Y: Y → Π_F Δ_F
//! Y`, the family `(c, g) ↦ Y(g) y`, and `ε_X` from `right_kan`. The tests
//! check naturality, the triangle identities and the hom-set bijections
//! (by counting).
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::functor::instances::Restriction;
use crate::functor::{Composite, Functor, IdentityFunctor, NaturalTransformation};
use caylex_fincat::{Copresheaf, FinFunctor};
use std::collections::HashMap;
use std::sync::Arc;

/// `Σ_F`: `C`-sets → `D`-sets, the left adjoint of `Δ_F`.
#[derive(Clone, Debug)]
pub struct LeftPushforward {
    along: FinFunctor,
    source: Copresheaves,
    range: Copresheaves,
}

/// `Π_F`: `C`-sets → `D`-sets, the right adjoint of `Δ_F`; its sets have at
/// most `limit` elements ([`Error::LimitExceeded`] otherwise).
#[derive(Clone, Debug)]
pub struct RightPushforward {
    along: FinFunctor,
    source: Copresheaves,
    range: Copresheaves,
    limit: usize,
}

impl LeftPushforward {
    pub fn new(along: FinFunctor) -> Self {
        Self {
            source: Copresheaves::new(Arc::clone(along.source())),
            range: Copresheaves::new(Arc::clone(along.target())),
            along,
        }
    }
    /// `Σ_F X` and the unit `η_X`.
    fn kan(&self, x: &CSet) -> Result<(CSet, Vec<Vec<u32>>)> {
        self.source.check(x)?;
        let (sigma, unit) = x.left_kan(&self.along)?;
        Ok((Arc::new(sigma), unit))
    }
}

impl RightPushforward {
    pub fn new(along: FinFunctor, limit: usize) -> Self {
        Self {
            source: Copresheaves::new(Arc::clone(along.source())),
            range: Copresheaves::new(Arc::clone(along.target())),
            along,
            limit,
        }
    }
    /// `Π_F X` and the counit `ε_X`.
    fn kan(&self, x: &CSet) -> Result<(CSet, Vec<Vec<u32>>)> {
        self.source.check(x)?;
        let (pi, counit) = x.right_kan(&self.along, self.limit).map_err(|e| match e {
            caylex_fincat::Error::LimitExceeded { limit, .. } => Error::LimitExceeded { limit },
            e => Error::FinCat(e),
        })?;
        Ok((Arc::new(pi), counit))
    }
    /// The coordinates `ε_c((Π_F X)(g) y)` of every `y ∈ (Π_F X)(e)`, for the
    /// pairs `(g: e → F c, c)` in a fixed order.
    fn coordinates(&self, pi: &Copresheaf, counit: &[Vec<u32>], e: u32) -> Vec<Vec<u32>> {
        let (c, d) = (&**self.along.source(), &**self.along.target());
        let pairs: Vec<(u32, u32)> = d
            .leaving(e)
            .iter()
            .flat_map(|&g| {
                (0..c.object_count() as u32)
                    .filter(move |&a| self.along.object(a) == d.cod(g))
                    .map(move |a| (g, a))
            })
            .collect();
        (0..pi.size(e) as u32)
            .map(|y| {
                pairs
                    .iter()
                    .map(|&(g, a)| counit[a as usize][pi.map(g)[y as usize] as usize])
                    .collect()
            })
            .collect()
    }
}

/// The natural map `Σ → T` (both `D`-sets) sending `Σ(g)(η_c x)` to
/// `value(c, g, x)` for the triples `(c, g: F c → d, x ∈ source(c))`,
/// checked to be well defined and everywhere defined.
fn from_generated(
    along: &FinFunctor,
    sigma: &CSet,
    unit: &[Vec<u32>],
    sizes: &[usize],
    target: &CSet,
    value: impl Fn(u32, u32, u32) -> u32,
) -> Result<NaturalMap> {
    let (c, d) = (&**along.source(), &**along.target());
    let mut out: Vec<Vec<u32>> = (0..d.object_count())
        .map(|e| vec![u32::MAX; sigma.size(e as u32)])
        .collect();
    for a in 0..c.object_count() as u32 {
        for &g in d.leaving(along.object(a)) {
            let e = d.cod(g) as usize;
            for x in 0..sizes[a as usize] as u32 {
                let y = sigma.map(g)[unit[a as usize][x as usize] as usize] as usize;
                let v = value(a, g, x);
                match out[e][y] {
                    u32::MAX => out[e][y] = v,
                    w if w != v => {
                        return Err(Error::UniversalPropertyFails(
                            "a map out of a left Kan extension is not well defined",
                        ));
                    }
                    _ => {}
                }
            }
        }
    }
    if out.iter().flatten().any(|&v| v == u32::MAX) {
        return Err(Error::UniversalPropertyFails(
            "a left Kan extension is not generated by its unit",
        ));
    }
    NaturalMap::new(Arc::clone(sigma), Arc::clone(target), out)
}

impl Functor for LeftPushforward {
    type Source = Copresheaves;
    type Range = Copresheaves;
    fn source_category(&self) -> &Copresheaves {
        &self.source
    }
    fn range_category(&self) -> &Copresheaves {
        &self.range
    }
    fn apply_object(&self, x: &CSet) -> Result<CSet> {
        Ok(self.kan(x)?.0)
    }
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let (x, y) = (alpha.source(), alpha.range());
        let (sx, ux) = self.kan(x)?;
        let (sy, uy) = self.kan(y)?;
        from_generated(&self.along, &sx, &ux, x.sizes(), &sy, |a, g, e| {
            let image = alpha.components()[a as usize][e as usize];
            sy.map(g)[uy[a as usize][image as usize] as usize]
        })
    }
}

impl Functor for RightPushforward {
    type Source = Copresheaves;
    type Range = Copresheaves;
    fn source_category(&self) -> &Copresheaves {
        &self.source
    }
    fn range_category(&self) -> &Copresheaves {
        &self.range
    }
    fn apply_object(&self, x: &CSet) -> Result<CSet> {
        Ok(self.kan(x)?.0)
    }
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let (px, cx) = self.kan(alpha.source())?;
        let (py, cy) = self.kan(alpha.range())?;
        let d = &**self.along.target();
        let c = &**self.along.source();
        let components = (0..d.object_count() as u32)
            .map(|e| {
                let targets: HashMap<Vec<u32>, u32> = self
                    .coordinates(&py, &cy, e)
                    .into_iter()
                    .enumerate()
                    .map(|(i, k)| (k, i as u32))
                    .collect();
                // The objects of the coordinates, in their order.
                let objects: Vec<u32> = d
                    .leaving(e)
                    .iter()
                    .flat_map(|&g| {
                        (0..c.object_count() as u32)
                            .filter(move |&a| self.along.object(a) == d.cod(g))
                    })
                    .collect();
                self.coordinates(&px, &cx, e)
                    .into_iter()
                    .map(|key| {
                        let moved: Vec<u32> = key
                            .iter()
                            .zip(&objects)
                            .map(|(&v, &a)| alpha.components()[a as usize][v as usize])
                            .collect();
                        targets
                            .get(&moved)
                            .copied()
                            .ok_or(Error::UniversalPropertyFails(
                                "a family of a right Kan extension has no image",
                            ))
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(px, py, components)
    }
}

/// The unit `η_X: X → Δ_F Σ_F X` of `Σ_F ⊣ Δ_F`.
#[derive(Clone, Debug)]
pub struct SigmaUnit {
    identity: IdentityFunctor<Copresheaves>,
    composite: Composite<LeftPushforward, Restriction>,
}

impl SigmaUnit {
    pub fn new(along: FinFunctor) -> Result<Self> {
        let sigma = LeftPushforward::new(along.clone());
        Ok(Self {
            identity: IdentityFunctor(sigma.source.clone()),
            composite: Composite::new(sigma, Restriction::new(along))?,
        })
    }
}

impl NaturalTransformation for SigmaUnit {
    type SourceFunctor = IdentityFunctor<Copresheaves>;
    type RangeFunctor = Composite<LeftPushforward, Restriction>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.identity
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.composite
    }
    fn component(&self, x: &CSet) -> Result<NaturalMap> {
        let (_, unit) = self.composite.first().kan(x)?;
        let target = self.composite.apply_object(x)?;
        NaturalMap::new(Arc::clone(x), target, unit)
    }
}

/// The counit `ε_Y: Σ_F Δ_F Y → Y` of `Σ_F ⊣ Δ_F`.
#[derive(Clone, Debug)]
pub struct SigmaCounit {
    identity: IdentityFunctor<Copresheaves>,
    composite: Composite<Restriction, LeftPushforward>,
}

impl SigmaCounit {
    pub fn new(along: FinFunctor) -> Result<Self> {
        let sigma = LeftPushforward::new(along.clone());
        Ok(Self {
            identity: IdentityFunctor(sigma.range.clone()),
            composite: Composite::new(Restriction::new(along), sigma)?,
        })
    }
}

impl NaturalTransformation for SigmaCounit {
    type SourceFunctor = Composite<Restriction, LeftPushforward>;
    type RangeFunctor = IdentityFunctor<Copresheaves>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.composite
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.identity
    }
    fn component(&self, y: &CSet) -> Result<NaturalMap> {
        let delta = self.composite.first().apply_object(y)?;
        let sigma = self.composite.second();
        let (s, unit) = sigma.kan(&delta)?;
        from_generated(&sigma.along, &s, &unit, delta.sizes(), y, |_, g, v| {
            y.map(g)[v as usize]
        })
    }
}

/// The unit `η_Y: Y → Π_F Δ_F Y` of `Δ_F ⊣ Π_F`.
#[derive(Clone, Debug)]
pub struct PiUnit {
    identity: IdentityFunctor<Copresheaves>,
    composite: Composite<Restriction, RightPushforward>,
}

impl PiUnit {
    pub fn new(along: FinFunctor, limit: usize) -> Result<Self> {
        let pi = RightPushforward::new(along.clone(), limit);
        Ok(Self {
            identity: IdentityFunctor(pi.range.clone()),
            composite: Composite::new(Restriction::new(along), pi)?,
        })
    }
}

impl NaturalTransformation for PiUnit {
    type SourceFunctor = IdentityFunctor<Copresheaves>;
    type RangeFunctor = Composite<Restriction, RightPushforward>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.identity
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.composite
    }
    /// `y ↦` the family `(g: e → F c, c) ↦ Y(g) y`, looked up by its
    /// coordinates.
    fn component(&self, y: &CSet) -> Result<NaturalMap> {
        let delta = self.composite.first().apply_object(y)?;
        let pi = self.composite.second();
        let (p, counit) = pi.kan(&delta)?;
        let (c, d) = (&**pi.along.source(), &**pi.along.target());
        let components = (0..d.object_count() as u32)
            .map(|e| {
                let index: HashMap<Vec<u32>, u32> = pi
                    .coordinates(&p, &counit, e)
                    .into_iter()
                    .enumerate()
                    .map(|(i, k)| (k, i as u32))
                    .collect();
                (0..y.size(e) as u32)
                    .map(|v| {
                        let key: Vec<u32> = d
                            .leaving(e)
                            .iter()
                            .flat_map(|&g| {
                                (0..c.object_count() as u32)
                                    .filter(move |&a| pi.along.object(a) == d.cod(g))
                                    .map(move |_| y.map(g)[v as usize])
                            })
                            .collect();
                        index
                            .get(&key)
                            .copied()
                            .ok_or(Error::UniversalPropertyFails(
                                "the unit of Δ ⊣ Π has no image",
                            ))
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(Arc::clone(y), p, components)
    }
}

/// The counit `ε_X: Δ_F Π_F X → X` of `Δ_F ⊣ Π_F`.
#[derive(Clone, Debug)]
pub struct PiCounit {
    identity: IdentityFunctor<Copresheaves>,
    composite: Composite<RightPushforward, Restriction>,
}

impl PiCounit {
    pub fn new(along: FinFunctor, limit: usize) -> Result<Self> {
        let pi = RightPushforward::new(along.clone(), limit);
        Ok(Self {
            identity: IdentityFunctor(pi.source.clone()),
            composite: Composite::new(pi, Restriction::new(along))?,
        })
    }
}

impl NaturalTransformation for PiCounit {
    type SourceFunctor = Composite<RightPushforward, Restriction>;
    type RangeFunctor = IdentityFunctor<Copresheaves>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.composite
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.identity
    }
    fn component(&self, x: &CSet) -> Result<NaturalMap> {
        let (_, counit) = self.composite.first().kan(x)?;
        let source = self.composite.apply_object(x)?;
        NaturalMap::new(source, Arc::clone(x), counit)
    }
}
