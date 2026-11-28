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
//! **The pushout complement.** When both hold, `D` is a sub-`C`-set of `G`
//! with inclusion `d: D ↪ G`, and `k = l ; m` lands in `D` (an element `m(l
//! κ)` equal to `m(x)` for a deleted `x` would violate identification), so
//! `K –k→ D –d→ G` and `K –l→ L –m→ G` commute. The square is a pushout: at
//! each `c` (colimits are pointwise), the pushout of `D(c) ← K(c) → L(c)`
//! with `l` injective is `D(c)` with the deleted elements of `L(c)` added,
//! and `[d, m]` maps it bijectively onto `G(c) = D(c) ⊔ m(deleted)`, as `m`
//! is injective on the deleted elements (identification). Conversely, if a
//! pushout complement exists, both conditions hold (Ehrig et al.,
//! *Fundamentals of Algebraic Graph Transformation*, from my knowledge of
//! it); [`gluing_conditions`] reports which fails.
//!
//! **Rewriting.** The result is the pushout `H` of `D ←k– K –r→ R`
//! ([`crate::HasPushouts`] of `C`-sets), with the comatch `R → H`.
use crate::category::Category;
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::homsearch::{self, SearchOptions};
use crate::limits::{Cone, HasPushouts, IsomorphismTests};
use caylex_fincat::Copresheaf;
use std::sync::Arc;

/// A double-pushout rule `L ←l– K –r→ R` with `l` monic.
#[derive(Clone, Debug, PartialEq)]
pub struct Rule {
    left: NaturalMap,
    right: NaturalMap,
}

impl Rule {
    /// [`Error::NotADiagram`] unless `l` and `r` have the same source,
    /// [`Error::NotMonomorphism`] unless `l` is monic.
    pub fn new(c: &Copresheaves, left: NaturalMap, right: NaturalMap) -> Result<Self> {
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
/// if both hold (see the module documentation).
pub fn gluing_conditions(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
) -> Result<Option<&'static str>> {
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

/// The monic matches `L ↪ G` of the rule's pattern that satisfy the gluing
/// conditions, in the order of [`homsearch::homomorphisms`]
/// ([`Error::LimitExceeded`] if the monic matches are more than `limit`).
pub fn matches(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    let all = homsearch::homomorphisms(c, rule.pattern(), target, &SearchOptions::monic(), limit)?;
    let mut out = Vec::new();
    for m in all {
        if gluing_conditions(c, &rule.left, &m)?.is_none() {
            out.push(m);
        }
    }
    Ok(out)
}

/// Rewrites `G` along its first monic match that satisfies the gluing
/// conditions (Catlab's `rewrite`), or `None` if there is none; the match
/// is returned with the rewrite.
pub fn rewrite(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
    limit: usize,
) -> Result<Option<(NaturalMap, Rewrite)>> {
    match matches(c, rule, target, limit)?.into_iter().next() {
        None => Ok(None),
        Some(m) => {
            let rewritten = rewrite_match(c, rule, &m)?;
            Ok(Some((m, rewritten)))
        }
    }
}
