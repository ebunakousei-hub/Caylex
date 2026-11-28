//! Double-pushout rewriting of `C`-sets (Catlab's `AlgebraicRewriting`: a
//! rule, the gluing conditions, the pushout complement, rewriting along a
//! match, and the search for matches; from my knowledge of it).
//!
//! **Rules.** A rule is a span `L ←l– K –r→ R` of `C`-sets with `l` a
//! monomorphism: `L` is the pattern, `K` the part of it that is kept, `R`
//! the replacement. A match is a natural map `m: L → G`.
//!
//! **The gluing conditions** (for `l` monic). The elements of `L` deleted by
//! the rule are `L(c) ∖ l(K(c))`, and `D(c) = G(c) ∖ m(L(c) ∖ l(K(c)))` is
//! what remains of `G`.
//!
//! - *Identification:* `m` identifies two elements of `L` only if both are
//!   kept (`x ≠ x'`, `m x = m x'` imply `x, x' ∈ l(K)`).
//! - *Dangling:* `D` is closed under the action, `G(f)(g) ∈ D(d)` for every
//!   generator `f: c → d` and `g ∈ D(c)` (closure under the generators is
//!   closure under all morphisms).
//!
//! **Pushouts along a monomorphism.** A square of `C`-sets is a pushout if
//! and only if it is one at every object (colimits are computed pointwise,
//! and a cocone is a colimit if and only if it is one pointwise). In finite
//! sets, the pushout of `D ←k– K –l→ L` with `l` injective is `D ⊔ (L ∖
//! l(K))`, with `D` included and `l(κ) ↦ k(κ)`: in `(D ⊔ L)/(k(κ) ~
//! l(κ))`, each `l(κ)` is related to the single `k(κ)` (as `l` is
//! injective), so a class is one element of `D` with some elements of
//! `l(K)`, or one element of `L ∖ l(K)` alone. In particular the leg `D →
//! P` is injective, and the other leg is injective on `L ∖ l(K)` with an
//! image disjoint from that of `D`.
//!
//! **The pushout complement.** When both conditions hold, `D` is a
//! sub-`C`-set of `G` with inclusion `d: D ↪ G`, and `k = l ; m` lands in
//! `D` (an element `m(l κ)` equal to `m(x)` for a deleted `x` would violate
//! identification), so `K –k→ D –d→ G` and `K –l→ L –m→ G` commute. The
//! square is a pushout: at each `c`, the pushout of `D(c) ← K(c) → L(c)` is
//! `D(c)` with the deleted elements of `L(c)` added (above), and `[d, m]`
//! maps it bijectively onto `G(c) = D(c) ⊔ m(deleted)`, as `m` is injective
//! on the deleted elements (identification).
//!
//! **Conversely** (so [`gluing_conditions`] decides whether a pushout
//! complement exists, and reports which condition fails). Let `K –k'→ D'
//! –d'→ G` be any pushout complement. At each object, by the description
//! above, `d'` is injective, `m` is injective on the deleted elements, and
//! `m(deleted)` is disjoint from `d'(D')`, so `G(c) = d'(D'(c)) ⊔
//! m(deleted)`.
//!
//! - *Identification.* If `x ≠ x'` and `m x = m x'`, they are not both
//!   deleted (`m` is injective there), and not one deleted and one kept
//!   (`m(l κ) = d'(k' κ)` lies in `d'(D')`, disjoint from `m(deleted)`). So
//!   both are kept.
//! - *Dangling.* `d'(D') = G ∖ m(deleted) = D` is the image of a natural
//!   map, so it is closed under the action.
//! - *Uniqueness.* `d'` is a monomorphism onto `D`, so `D' ≅ D` by `d'`,
//!   and `k'` is determined by `k' ; d' = l ; m`: the pushout complement is
//!   unique up to a unique isomorphism, and [`pushout_complement`] computes
//!   it. (This is the usual statement for adhesive categories, Ehrig et
//!   al., *Fundamentals of Algebraic Graph Transformation*, from my
//!   knowledge of it; the argument above is complete for `C`-sets.)
//!
//! The match need not be monic: [`rewrite_match`] accepts any match that
//! satisfies the gluing conditions (it may identify kept elements).
//! [`matches()`] and [`rewrite`] look for monic matches only.
//!
//! **Monic matches.** For a monic `m`, identification holds, and dangling
//! holds if and only if `|G(f)⁻¹(m y)| = |L(f)⁻¹(y)|` for every deleted `y ∈
//! L(d)` and every generator `f: c → d`. Every element of `L(f)⁻¹(y)` is
//! deleted: `l(K)` is the image of a natural map, closed under the action,
//! and `y ∉ l(K)`. Naturality gives `m(L(f)⁻¹(y)) ⊆ G(f)⁻¹(m y)`, and `m` is
//! injective, so the equation says that these sets are equal.
//!
//! - If dangling holds and `g ∈ G(f)⁻¹(m y)`, then `g ∉ D` (else `m y =
//!   G(f) g ∈ D`, but `m y` is deleted), so `g = m x` with `x` deleted, and
//!   `m(L(f) x) = G(f)(m x) = m y` gives `L(f) x = y`.
//! - If the sets are equal and `g ∈ D(c)` had `G(f) g = m y` with `y`
//!   deleted, then `g ∈ m(L(f)⁻¹(y)) ⊆ m(deleted)`, so `g ∉ D`.
//!
//! So [`matches()`] searches for monic matches with this condition on the
//! value of each deleted element (a condition on one value, checked as
//! soon as it is assigned), instead of listing every monic match and then
//! testing the gluing conditions. The condition is necessary, so the
//! search drops only branches without such matches, and the matches and
//! their order are the same. Debug builds test the gluing conditions again
//! on each match.
//!
//! **Rewriting.** The result is the pushout `H` of `D ←k– K –r→ R`
//! ([`crate::HasPushouts`] of `C`-sets), with the comatch `R → H`.
use crate::category::Category;
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::homsearch::{self, SearchOptions};
use crate::limits::{Cone, HasPushouts, IsomorphismTests};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

/// A double-pushout rule `L ←l– K –r→ R` with `l` monic.
#[derive(Clone, Debug, PartialEq)]
pub struct Rule {
    left: NaturalMap,
    right: NaturalMap,
}

impl Rule {
    /// [`Error::CategoryMismatch`] unless `l` is a natural map of `C`-sets
    /// of `c`, [`Error::NotADiagram`] unless `l` and `r` have the same
    /// source, [`Error::NotMonomorphism`] unless `l` is monic.
    pub fn new(c: &Copresheaves, left: NaturalMap, right: NaturalMap) -> Result<Self> {
        c.check(left.source())?;
        if left.source() != right.source() {
            return Err(Error::NotADiagram);
        }
        if !c.is_monomorphism(&left)? {
            return Err(Error::NotMonomorphism);
        }
        Ok(Self { left, right })
    }
    /// `l: K → L`.
    pub fn left(&self) -> &NaturalMap {
        &self.left
    }
    /// `r: K → R`.
    pub fn right(&self) -> &NaturalMap {
        &self.right
    }
    /// `L`, the pattern.
    pub fn pattern(&self) -> &CSet {
        self.left.range()
    }
    /// `K`, the interface.
    pub fn interface(&self) -> &CSet {
        self.left.source()
    }
    /// `R`, the replacement.
    pub fn replacement(&self) -> &CSet {
        self.right.range()
    }
}

/// The result of rewriting along a match.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Rewrite {
    /// `D`, what remains of `G`.
    pub context: CSet,
    /// `k: K → D`.
    pub interface_into_context: NaturalMap,
    /// `d: D ↪ G`.
    pub context_into_target: NaturalMap,
    /// `H`, the result.
    pub result: CSet,
    /// `D → H`.
    pub context_into_result: NaturalMap,
    /// The comatch `R → H`.
    pub comatch: NaturalMap,
}

/// The elements of `L` not in the image of the monic `l` (`deleted[c][x]`).
fn deleted(l: &NaturalMap) -> Vec<Vec<bool>> {
    let pattern = l.range();
    l.components()
        .iter()
        .enumerate()
        .map(|(c, image)| {
            let mut out = vec![true; pattern.size(c as u32)];
            for &x in image {
                out[x as usize] = false;
            }
            out
        })
        .collect()
}

/// Which gluing condition fails for `l: K ↪ L` and `m: L → G`, or `None`
/// if both hold (see the module documentation). [`Error::CategoryMismatch`]
/// unless `l` is a natural map of `C`-sets of `c`,
/// [`Error::NotComposable`] unless `m` starts at `L`,
/// [`Error::NotMonomorphism`] unless `l` is monic.
pub fn gluing_conditions(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
) -> Result<Option<&'static str>> {
    c.check(l.source())?;
    if m.source() != l.range() {
        return Err(Error::NotComposable);
    }
    if !c.is_monomorphism(l)? {
        return Err(Error::NotMonomorphism);
    }
    let category = c.category();
    let target = m.range();
    let gone = deleted(l);
    // `removed[c][g]`: `g = m(x)` for a deleted `x`.
    let mut removed: Vec<Vec<bool>> = (0..category.object_count())
        .map(|a| vec![false; target.size(a as u32)])
        .collect();
    for (a, images) in m.components().iter().enumerate() {
        // The owner of each value: the first preimage, and whether it is kept.
        let mut owner: Vec<Option<(u32, bool)>> = vec![None; target.size(a as u32)];
        for (x, &g) in images.iter().enumerate() {
            let kept = !gone[a][x];
            match owner[g as usize] {
                None => owner[g as usize] = Some((x as u32, kept)),
                Some((_, kept_before)) if !(kept && kept_before) => {
                    return Ok(Some(
                        "identification: the match identifies an element the rule deletes",
                    ));
                }
                Some(_) => {}
            }
            if !kept {
                removed[a][g as usize] = true;
            }
        }
    }
    for &s in category.generating_set() {
        let (a, b) = (category.dom(s) as usize, category.cod(s) as usize);
        for (g, &h) in target.map(s).iter().enumerate() {
            if !removed[a][g] && removed[b][h as usize] {
                return Ok(Some(
                    "dangling: an element that is kept maps to one the rule deletes",
                ));
            }
        }
    }
    Ok(None)
}

/// The pushout complement `K –k→ D –d→ G` of `l: K ↪ L` and `m: L → G`
/// (see the module documentation); [`Error::NotWellDefined`] naming the
/// gluing condition that fails.
pub fn pushout_complement(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
) -> Result<(NaturalMap, NaturalMap)> {
    if let Some(reason) = gluing_conditions(c, l, m)? {
        return Err(Error::NotWellDefined(reason));
    }
    let category = c.category();
    let target = m.range();
    let gone = deleted(l);
    let objects = category.object_count();
    // The kept elements of `G`, increasing, and their positions.
    let mut kept: Vec<Vec<u32>> = Vec::with_capacity(objects);
    let mut position: Vec<Vec<u32>> = Vec::with_capacity(objects);
    for (a, gone) in gone.iter().enumerate() {
        let mut removed = vec![false; target.size(a as u32)];
        for (x, &g) in m.components()[a].iter().enumerate() {
            if gone[x] {
                removed[g as usize] = true;
            }
        }
        let here: Vec<u32> = (0..target.size(a as u32) as u32)
            .filter(|&g| !removed[g as usize])
            .collect();
        let mut pos = vec![u32::MAX; target.size(a as u32)];
        for (i, &g) in here.iter().enumerate() {
            pos[g as usize] = i as u32;
        }
        kept.push(here);
        position.push(pos);
    }
    let sizes: Vec<usize> = kept.iter().map(Vec::len).collect();
    let maps = (0..category.morphism_count() as u32)
        .map(|f| {
            let (a, b) = (category.dom(f) as usize, category.cod(f) as usize);
            kept[a]
                .iter()
                .map(|&g| position[b][target.map(f)[g as usize] as usize])
                .collect()
        })
        .collect();
    let context: CSet = Arc::new(Copresheaf::new(Arc::clone(category), sizes, maps)?);
    let into_target = NaturalMap::new(Arc::clone(&context), Arc::clone(target), kept)?;
    let composite = c.pre_compose(l, m)?;
    let into_context = composite
        .components()
        .iter()
        .enumerate()
        .map(|(a, images)| images.iter().map(|&g| position[a][g as usize]).collect())
        .collect();
    let k = NaturalMap::new(Arc::clone(l.source()), Arc::clone(&context), into_context)?;
    Ok((k, into_target))
}

/// Rewrites `G` along the match `m: L → G` (see the module documentation).
pub fn rewrite_match(c: &Copresheaves, rule: &Rule, m: &NaturalMap) -> Result<Rewrite> {
    let (k, d) = pushout_complement(c, &rule.left, m)?;
    let Cone { vertex, legs } = c.pushout(&[k.clone(), rule.right.clone()])?;
    let [into_result, comatch] =
        <[NaturalMap; 2]>::try_from(legs).map_err(|legs| Error::WrongLength {
            what: "legs of a pushout of a span",
            expected: 2,
            actual: legs.len(),
        })?;
    Ok(Rewrite {
        context: Arc::clone(d.source()),
        interface_into_context: k,
        context_into_target: d,
        result: vertex,
        context_into_result: into_result,
        comatch,
    })
}

/// The preimage counts `|X(f)⁻¹(x)|` of a `C`-set, for every element `x ∈
/// X(d)` and every generator `f` into `d`: `counts[d][x · k + j]` for the
/// `j`-th of the `k` generators into `d` (in the order of the generating
/// set).
fn preimage_counts(category: &ValidatedFinCat, into: &[usize], x: &CSet) -> Vec<Vec<u32>> {
    let mut counts: Vec<Vec<u32>> = (0..category.object_count())
        .map(|d| vec![0; x.size(d as u32) * into[d]])
        .collect();
    let mut slot = vec![0usize; category.object_count()];
    for &s in category.generating_set() {
        let d = category.cod(s) as usize;
        let (j, k) = (slot[d], into[d]);
        slot[d] += 1;
        for &y in x.map(s) {
            counts[d][y as usize * k + j] += 1;
        }
    }
    counts
}

/// The condition of the module documentation on monic matches: a deleted
/// `y ∈ L(d)` may go to `g ∈ G(d)` only if `|G(f)⁻¹(g)| = |L(f)⁻¹(y)|` for
/// every generator `f` into `d`.
struct Dangling {
    deleted: Vec<Vec<bool>>,
    /// The number of generators into each object.
    into: Vec<usize>,
    pattern: Vec<Vec<u32>>,
    target: Vec<Vec<u32>>,
}

impl Dangling {
    fn new(c: &Copresheaves, l: &NaturalMap, target: &CSet) -> Self {
        let category = c.category();
        let mut into = vec![0usize; category.object_count()];
        for &s in category.generating_set() {
            into[category.cod(s) as usize] += 1;
        }
        Self {
            deleted: deleted(l),
            pattern: preimage_counts(category, &into, l.range()),
            target: preimage_counts(category, &into, target),
            into,
        }
    }
    fn allows(&self, d: u32, y: u32, g: u32) -> bool {
        let (d, y, g) = (d as usize, y as usize, g as usize);
        let k = self.into[d];
        !self.deleted[d][y]
            || self.pattern[d][y * k..(y + 1) * k] == self.target[d][g * k..(g + 1) * k]
    }
}

/// The condition on monic matches for the rule and the target, after
/// checking that both belong to `c`.
fn dangling(c: &Copresheaves, rule: &Rule, target: &CSet) -> Result<Dangling> {
    c.check(rule.pattern())?;
    c.check(target)?;
    Ok(Dangling::new(c, &rule.left, target))
}

/// Debug builds: each match satisfies the gluing conditions.
fn debug_check(c: &Copresheaves, rule: &Rule, found: &[NaturalMap]) {
    for m in found {
        debug_assert_eq!(
            gluing_conditions(c, &rule.left, m),
            Ok(None),
            "a match found by the search fails the gluing conditions"
        );
    }
}

/// The monic matches `L ↪ G` of the rule's pattern that satisfy the gluing
/// conditions, in the order of [`homsearch::homomorphisms`]
/// ([`Error::LimitExceeded`] if there are more than `limit` of them). They
/// are searched for directly (see the module documentation), not filtered
/// from all the monic matches.
pub fn matches(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    let dangling = dangling(c, rule, target)?;
    let allowed = |d: u32, y: u32, g: u32| dangling.allows(d, y, g);
    let monic = SearchOptions::monic();
    let found = homsearch::collect(c, rule.pattern(), target, &monic, Some(&allowed), limit)?;
    debug_check(c, rule, &found);
    Ok(found)
}

/// Rewrites `G` along its first monic match that satisfies the gluing
/// conditions (the first of [`matches()`]; Catlab's `rewrite`, from my
/// knowledge of it), or `None` if there is none; the match is returned with
/// the rewrite. The search stops at the first match.
pub fn rewrite(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
) -> Result<Option<(NaturalMap, Rewrite)>> {
    let dangling = dangling(c, rule, target)?;
    let allowed = |d: u32, y: u32, g: u32| dangling.allows(d, y, g);
    let monic = SearchOptions::monic();
    let first = homsearch::first(c, rule.pattern(), target, &monic, Some(&allowed))?;
    debug_check(c, rule, first.as_slice());
    match first {
        None => Ok(None),
        Some(m) => {
            let rewritten = rewrite_match(c, rule, &m)?;
            Ok(Some((m, rewritten)))
        }
    }
}
