//! Data migration along a functor `F: C → D` as functors between the
//! categories of `C`-sets and `D`-sets (Catlab's `DataMigrations`, `Δ`, `Σ`
//! and `Π`, from my knowledge of it): `Σ_F ⊣ Δ_F ⊣ Π_F`, with [`Restriction`]
//! for `Δ_F` and the units and counits of both adjunctions as natural
//! transformations. The objects are computed by `caylex_fincat`
//! (`Copresheaf::left_kan`, `Copresheaf::right_kan`, the pointwise Kan
//! extension formulas); here are the actions on morphisms, from the
//! universal properties. The arguments below use only those universal
//! properties (and the Yoneda lemma), not the formulas, so the checks they
//! license also test `caylex_fincat`.
//!
//! **`Σ_F`.** `(Σ_F X, η_X)` is a left Kan extension: for every `D`-set `Z`
//! and natural map `β: X → Δ_F Z` there is a unique `u: Σ_F X → Z` with `η_X
//! ; Δ_F u = β`.
//!
//! - *The unit generates.* Every element of `(Σ_F X)(d)` is `(Σ_F X)(g)(η_c
//!   x)` for some `g: F c → d` and `x ∈ X(c)`. These elements form a
//!   sub-`D`-set `S` (closed under the action, `(Σ_F X)(h)` taking it to
//!   `(Σ_F X)(g ; h)(η_c x)`), through which `η_X` factors as `η' ; Δ_F i`.
//!   Let `u: Σ_F X → S` be the map with `η_X ; Δ_F u = η'`. Then `u ; i`
//!   and the identity both satisfy the equation for `β = η_X`, so `u ; i =
//!   id` and `i` is onto: `S = Σ_F X`.
//! - *On morphisms.* For `α: X → X'`, `Σ_F α` is the unique `u` with `η_X
//!   ; Δ_F u = α ; η_{X'}`. By naturality it sends `(Σ_F X)(g)(η_c x)` to
//!   `(Σ_F X')(g)(η_{X', c}(α_c x))`, which determines it (the unit
//!   generates). It is computed on every triple `(c, g, x)`; that the
//!   triples agree on each element and reach every element is checked (an
//!   error otherwise, which the universal property excludes), and the
//!   result is checked to be natural.
//! - *The counit* `ε_Y: Σ_F Δ_F Y → Y` is the unique map with `η_{Δ_F Y} ;
//!   Δ_F ε_Y = id`, so it sends `(Σ_F Δ_F Y)(g)(η_c y)` to `Y(g)(y)`.
//!
//! **`Π_F`.** `(Π_F X, ε_X)` is a right Kan extension: for every `D`-set `Z`
//! and `β: Δ_F Z → X` there is a unique `u: Z → Π_F X` with `Δ_F u ; ε_X =
//! β`.
//!
//! - *Coordinates.* The coordinates of `y ∈ (Π_F X)(e)` are `ε_c((Π_F X)(g)
//!   y)` for the pairs `(g: e → F c, c)`, and they determine `y`. By the
//!   Yoneda lemma, `y ↦ (g ↦ (Π_F X)(g) y)` is a bijection from `(Π_F
//!   X)(e)` to the natural maps `D(e, −) → Π_F X`; by the universal
//!   property, composing with `ε_X` is a bijection from those to the
//!   natural maps `Δ_F D(e, −) → X`. The composite sends `y` to its
//!   coordinates.
//! - *On morphisms.* `Π_F α` is the unique `u` with `Δ_F u ; ε_{X'} = ε_X
//!   ; α`. The coordinates of `u(y)` are `ε_{X', c}(u((Π_F X)(g) y)) =
//!   α_c(ε_{X, c}((Π_F X)(g) y))`: the images under `α_c` of those of `y`.
//!   So `u(y)` is the element with those coordinates, looked up (it exists,
//!   as `u` does; an error otherwise).
//! - *The unit* `η_Y: Y → Π_F Δ_F Y` is the unique map with `Δ_F η_Y ;
//!   ε_{Δ_F Y} = id`, so the coordinates of `η_Y(y)` are `ε_c(η_Y(Y(g) y)) =
//!   Y(g) y`: it is the family `(g, c) ↦ Y(g) y`, looked up.
//!
//! The tests check naturality, the triangle identities and the hom-set
//! bijections (by counting), and compare with independent counts (sums and
//! products along functors between discrete categories, orbits and fixed
//! points of `Z/n`-sets).
//!
//! **Cost.** An action on a morphism computes the Kan extensions of its
//! source and range, once for both when they are the same `C`-set (an
//! `Arc` shared, as by an identity); a unit or counit computes one Kan
//! extension and restricts it.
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

/// A Kan extension of a `C`-set and its unit (`Σ_F`) or counit (`Π_F`),
/// `components[c][x]`.
type Kan = (CSet, Vec<Vec<u32>>);

/// The Kan extensions of the source and the range of `alpha`, by `kan`:
/// once for both when they are the same `C`-set.
fn both_ends(alpha: &NaturalMap, kan: impl Fn(&CSet) -> Result<Kan>) -> Result<(Kan, Kan)> {
    let (x, y) = (alpha.source(), alpha.range());
    let source = kan(x)?;
    let range = if Arc::ptr_eq(x, y) {
        source.clone()
    } else {
        kan(y)?
    };
    Ok((source, range))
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
    fn kan(&self, x: &CSet) -> Result<Kan> {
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
    fn kan(&self, x: &CSet) -> Result<Kan> {
        self.source.check(x)?;
        let (pi, counit) = x.right_kan(&self.along, self.limit).map_err(|e| match e {
            caylex_fincat::Error::LimitExceeded { limit, .. } => Error::LimitExceeded { limit },
            e => Error::FinCat(e),
        })?;
        Ok((Arc::new(pi), counit))
    }
    /// The pairs `(g: e → F c, c)` of the coordinates at `e`, in a fixed
    /// order: `g` in the order of `leaving(e)`, then `c` increasing.
    fn pairs(&self, e: u32) -> Vec<(u32, u32)> {
        let (c, d) = (&**self.along.source(), &**self.along.target());
        d.leaving(e)
            .iter()
            .flat_map(|&g| {
                (0..c.object_count() as u32)
                    .filter(move |&a| self.along.object(a) == d.cod(g))
                    .map(move |a| (g, a))
            })
            .collect()
    }
    /// The coordinates `ε_c((Π_F X)(g) y)` of every `y ∈ (Π_F X)(e)`, for
    /// `pairs` (see the module documentation), and the number of each `y`
    /// by its coordinates.
    fn coordinates(
        pi: &Copresheaf,
        counit: &[Vec<u32>],
        e: u32,
        pairs: &[(u32, u32)],
    ) -> HashMap<Vec<u32>, u32> {
        (0..pi.size(e) as u32)
            .map(|y| {
                let key = pairs
                    .iter()
                    .map(|&(g, a)| counit[a as usize][pi.map(g)[y as usize] as usize])
                    .collect();
                (key, y)
            })
            .collect()
    }
    /// The natural map `Z → Π_F X` (`(pi, counit)`) sending `z ∈ Z(e)` to
    /// the element with coordinates `coordinate(e, g, c, z)` for the pairs
    /// `(g, c)` ([`Error::UniversalPropertyFails`] naming `what` if there is
    /// none).
    fn map_to_kan(
        &self,
        z: &CSet,
        (pi, counit): &Kan,
        coordinate: impl Fn(u32, u32, u32) -> u32,
        what: &'static str,
    ) -> Result<NaturalMap> {
        let components = (0..self.along.target().object_count() as u32)
            .map(|e| {
                let pairs = self.pairs(e);
                let index = Self::coordinates(pi, counit, e, &pairs);
                let mut key = Vec::with_capacity(pairs.len());
                (0..z.size(e) as u32)
                    .map(|v| {
                        key.clear();
                        key.extend(pairs.iter().map(|&(g, a)| coordinate(g, a, v)));
                        index
                            .get(&key)
                            .copied()
                            .ok_or(Error::UniversalPropertyFails(what))
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(Arc::clone(z), Arc::clone(pi), components)
    }
}

/// The natural map `Σ → T` (both `D`-sets) sending `Σ(g)(η_c x)` to
/// `value(c, g, x)` for the triples `(c, g: F c → d, x ∈ source(c))`,
/// checked to be well defined and everywhere defined.
fn from_generated(
    along: &FinFunctor,
    (sigma, unit): &Kan,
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
    /// `Σ_F X(g)(η_c x) ↦ Σ_F X'(g)(η_{X', c}(α_c x))` (see the module
    /// documentation).
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let (source, (sy, uy)) = both_ends(alpha, |x| self.kan(x))?;
        from_generated(
            &self.along,
            &source,
            alpha.source().sizes(),
            &sy,
            |a, g, e| {
                let image = alpha.components()[a as usize][e as usize];
                sy.map(g)[uy[a as usize][image as usize] as usize]
            },
        )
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
    /// The element whose coordinates are the images under `α` of those of
    /// `y` (see the module documentation).
    fn apply_morphism(&self, alpha: &NaturalMap) -> Result<NaturalMap> {
        let ((px, cx), range) = both_ends(alpha, |x| self.kan(x))?;
        self.map_to_kan(
            &px,
            &range,
            |g, a, y| {
                let coordinate = cx[a as usize][px.map(g)[y as usize] as usize];
                alpha.components()[a as usize][coordinate as usize]
            },
            "a family of a right Kan extension has no image",
        )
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
    /// The unit of `left_kan`, into `Δ_F` of the `Σ_F X` it came with.
    fn component(&self, x: &CSet) -> Result<NaturalMap> {
        let (sigma, unit) = self.composite.first().kan(x)?;
        let target = self.composite.second().apply_object(&sigma)?;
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
    /// `(Σ_F Δ_F Y)(g)(η_c y) ↦ Y(g) y` (see the module documentation).
    fn component(&self, y: &CSet) -> Result<NaturalMap> {
        let delta = self.composite.first().apply_object(y)?;
        let sigma = self.composite.second();
        let kan = sigma.kan(&delta)?;
        from_generated(&sigma.along, &kan, delta.sizes(), y, |_, g, v| {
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
        let kan = pi.kan(&delta)?;
        pi.map_to_kan(
            y,
            &kan,
            |g, _, v| y.map(g)[v as usize],
            "the unit of Δ ⊣ Π has no image",
        )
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
    /// The counit of `right_kan`, out of `Δ_F` of the `Π_F X` it came with.
    fn component(&self, x: &CSet) -> Result<NaturalMap> {
        let (pi, counit) = self.composite.first().kan(x)?;
        let source = self.composite.second().apply_object(&pi)?;
        NaturalMap::new(source, Arc::clone(x), counit)
    }
}
