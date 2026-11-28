//! Rewriting of `C`-sets by double pushouts (DPO), sesqui-pushouts (SqPO)
//! and single pushouts (SPO) (Catlab's `AlgebraicRewriting`: a rule, the
//! gluing conditions, the pushout complement, the final pullback
//! complement, rewriting along a match, and the search for matches; from
//! my knowledge of it).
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
//! [`matches()`] and [`rewrite`] look for monic matches only;
//! [`matches_with`] and [`rewrite_with`] for any matches too (below).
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
//! **Any matches.** For a match `m` that need not be monic, the gluing
//! conditions hold if and only if identification holds and `|G(f)⁻¹(m y)|
//! = |L(f)⁻¹(y)|` for every deleted `y ∈ L(d)` and generator `f: c → d`.
//! Identification makes `m` injective on the deleted elements, with images
//! that no other element of `L` takes. If dangling holds too and `g ∈
//! G(f)⁻¹(m y)`, then `g ∉ D` (else `m y = G(f) g ∈ D`), so `g = m x` with
//! `x` deleted, and `m(L(f) x) = G(f)(m x) = m y`, where `m y` is taken by
//! `y` only, so `L(f) x = y`: `G(f)⁻¹(m y) = m(L(f)⁻¹(y))`, of the size of
//! `L(f)⁻¹(y)` (all deleted, as `l(K)` is closed; `m` is injective there).
//! Conversely, if the sizes are equal and `g ∈ D(c)` had `G(f) g = m y`,
//! then `m(L(f)⁻¹(y)) ⊆ G(f)⁻¹(m y)` are of equal size, so equal, and `g
//! ∈ m(deleted)`, a contradiction. So [`matches_with`] searches with two
//! conditions, each necessary: no other element takes the value of a
//! deleted element (checked against the values taken so far, on each
//! assignment), and the count condition on the value of each deleted
//! element; together they are the gluing conditions.
//!
//! **Rewriting.** The result is the pushout `H` of `D ←k– K –r→ R`
//! ([`crate::HasPushouts`] of `C`-sets), with the comatch `R → H`.
//!
//! **Sesqui-pushout rewriting** (SqPO, Corradini, Heindel, Hermann and
//! König 2006, from my knowledge of it; [`final_pullback_complement`]). The
//! left square is a *final* pullback complement of `l` and `m` instead of a
//! pushout complement, and the right square a pushout. A pullback
//! complement of `K –l→ L –m→ G` is a pair `K –k→ D –n→ G` with `k ; n = l ;
//! m` whose square is a pullback; it is *final* if for every pullback
//! square `K' –k'→ D' –n'→ G`, `K' –l'→ L –m→ G` and every `f: K' → K` with
//! `f ; l = l'` there is a unique `u: D' → D` with `u ; n = n'` and `k' ; u =
//! f ; k`. (In a presheaf topos the final pullback complement, when it
//! exists, is `Π_m(l)` for the right adjoint `Π_m` of pulling back along
//! `m`, Dyckhoff and Tholen, from my knowledge of it; the proof below does
//! not use this.) For a monic `l`, let `D = ∀_m(K)` be the largest
//! sub-`C`-set `S` of `G` with `m⁻¹(S) ⊆ l(K)`, that is, the largest one
//! that meets `m(L ∖ l(K))` nowhere (sub-`C`-sets are closed under unions,
//! so there is a largest): `g ∈ D(c)` if and only if no `G(f)(g)` (`f` out
//! of `c`, identities included) lies in `m(L ∖ l(K))`, which
//! [`final_pullback_complement`] computes by removing the elements that
//! reach a deleted image until none does.
//!
//! - *No conflict: `D` with its inclusion `n` is the final pullback
//!   complement.* `m(l(K))` is a sub-`C`-set (the image of the natural map
//!   `l ; m`), and it meets `m(L ∖ l(K))` nowhere exactly when no kept and
//!   no deleted element have one image; then `m(l(K)) ⊆ D`, so `l ; m`
//!   factors as `k ; n`. The pullback of the monic `n` along `m` is
//!   `m⁻¹(D)`, and `l(K) ⊆ m⁻¹(m(l(K))) ⊆ m⁻¹(D) ⊆ l(K)`, so `m⁻¹(D) =
//!   l(K)` and the square is a pullback (`l` is monic). Finality: given `K'`,
//!   `D'`, `n'`, `l'`, `f` as above, the image `n'(D')` is a sub-`C`-set,
//!   and it meets `m(L ∖ l(K))` nowhere: if `n'(d') = m(x)`, then `(d', x)`
//!   is in the pullback, `x = l'(κ') = l(f(κ'))` for some `κ' ∈ K'`, so `x`
//!   is kept. Hence `n'(D') ⊆ D`, and `n'` factors uniquely as `u ; n` (`n`
//!   is monic). Then `k' ; u ; n = k' ; n' = l' ; m = f ; l ; m = f ; k ;
//!   n`, so `k' ; u = f ; k` (`n` is monic), and `u` is the only map with `u
//!   ; n = n'`.
//! - *A conflict: there is no pullback complement at all*, final or not.
//!   Let `x` be deleted and `x' = l(κ)` kept with `m x = m x' = g` in `G(c)`.
//!   In a pullback of `n: D → G` and `m`, the elements over `x` and over
//!   `x'` are `{(d, x) : n(d) = g}` and `{(d, x') : n(d) = g}`, in bijection
//!   by `(d, x) ↦ (d, x')`. But the pullback is `K` with the projection `l`,
//!   which reaches `x'` (at `κ`) and not `x`. So
//!   [`final_pullback_complement`] returns [`Error::NotWellDefined`].
//!
//! So SqPO applies to the matches without a conflict; it deletes the
//! dangling elements (those reaching a deleted image) instead of refusing
//! the match. With the gluing conditions, `D` is the pushout complement
//! (nothing dangles, so `D = G ∖ m(L ∖ l(K))`), and SqPO and DPO agree.
//!
//! **Single-pushout rewriting** (SPO, Löwe 1993, from my knowledge of it).
//! The rule is the partial map `p: L ⇀ R` with domain `l(K)` (as `r` on
//! it), the match `m: L → G` is total, and the result is their pushout in
//! the category of partial maps of `C`-sets (a partial map: a natural map
//! from a sub-`C`-set of its source). It always exists, and is computed so:
//!
//! - A pair `(D, R₀)` of sub-`C`-sets of `G` and `R` is *valid* if `D`
//!   meets `m(L ∖ l(K))` nowhere and, for every `κ ∈ K`, `m(l κ) ∈ D` if
//!   and only if `r κ ∈ R₀`. The union of two valid pairs is valid, so there
//!   is a largest one. `single_pushout` computes it from `(G ∖ m(L ∖
//!   l(K)), R)` by repeating: shrink each to the largest sub-`C`-set inside
//!   it; remove `m(l κ)` and `r κ` when only one of them is left (a few
//!   rounds, then a worklist that processes each removed element once;
//!   `single_pushout` has the details). Every valid pair stays inside (a
//!   removed element is outside every valid pair, by induction), and at the
//!   end the pair is valid; so it is the largest.
//! - With `K₀ = {κ : m(l κ) ∈ D}` (a sub-`C`-set: the preimage of one under
//!   the natural map `l ; m`), the result `H` is the pushout of `D ← K₀ →
//!   R₀` (the restrictions of `l ; m` and `r`, which land in `D` and `R₀` by
//!   validity), the partial map `G ⇀ H` is `D → H` on `D`, and the comatch
//!   `R ⇀ H` is `R₀ → H` on `R₀`.
//! - *The square commutes.* `m ; (G ⇀ H)` is defined at `x ∈ L` iff `m x ∈
//!   D`, so never at a deleted `x`, and at `x = l κ` iff `κ ∈ K₀`; `p ; (R ⇀
//!   H)` is defined at `x` iff `x = l κ` (unique, `l` is monic) with `r κ ∈
//!   R₀`, that is (validity) `κ ∈ K₀`. There both give the class of `m(l κ)
//!   ~ r κ`.
//! - *Universality.* Let `q: G ⇀ Q` and `n: R ⇀ Q` with `m ; q = p ; n`
//!   as partial maps. Their domains form a valid pair: for `x` deleted,
//!   `p ; n` is undefined at `x`, so `q` is undefined at `m x`; for `κ ∈
//!   K`, `q` is defined at `m(l κ)` if and only if `n` is at `r κ`, with
//!   equal values. So `dom q ⊆ D` and `dom n ⊆ R₀`. The classes of `H` are
//!   generated by `m(l κ) ~ r κ` (`κ ∈ K₀`), and each step stays inside or
//!   outside `dom q ∪ dom n`, with `q` and `n` agreeing along it; so `q`
//!   and `n` induce a partial map `u: H ⇀ Q` on the classes inside (a
//!   sub-`C`-set, as the domains are), with `u` after `D → H` equal to `q`
//!   and after `R₀ → H` equal to `n`. It is the only one: every element of
//!   `H` comes from `D` or `R₀`, which fixes `u` there.
//!
//! So SPO deletes the dangling elements, and resolves a conflict (a kept
//! and a deleted element with one image) by deleting, which may delete
//! parts of `R` attached to the element lost. Without a conflict, the
//! largest pair is `(∀_m(K), R)` and `K₀ = K` (each `m(l κ)` is in `D`, as
//! above), so SPO and SqPO agree; with the gluing conditions, all three do.
//! [`Rewrite::kept_interface`] and [`Rewrite::kept_replacement`] record
//! `K₀ ↪ K` and `R₀ ↪ R` (identities in DPO and SqPO).
use crate::category::Category;
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::homsearch::{self, Hooks, PreimageCounts, SearchOptions, Separation, Sharing};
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
    /// `k: K₀ → D`, the factorization of `K₀ ↪ K –l→ L –m→ G` through `D`
    /// (`K₀ = K` but in SPO, see [`Rewrite::kept_interface`]).
    pub interface_into_context: NaturalMap,
    /// `d: D ↪ G`.
    pub context_into_target: NaturalMap,
    /// `H`, the result.
    pub result: CSet,
    /// `D → H`, the leg of the pushout of `D ← K₀ → R₀`.
    pub context_into_result: NaturalMap,
    /// The comatch `R₀ → H` (`R₀ = R` but in SPO, where the comatch is a
    /// partial map `R ⇀ H` with domain `R₀`).
    pub comatch: NaturalMap,
    /// `K₀ ↪ K`, the part of the interface that survives: all of `K`
    /// (the identity) but in SPO.
    pub kept_interface: NaturalMap,
    /// `R₀ ↪ R`, the part of the replacement that survives: all of `R`
    /// (the identity) but in SPO.
    pub kept_replacement: NaturalMap,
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

/// `removed[c][g]`: `g = m(x)` for some `x ∈ L(c)` that the rule deletes
/// (`gone`, from [`deleted`]).
fn removed(gone: &[Vec<bool>], m: &NaturalMap) -> Vec<Vec<bool>> {
    let target = m.range();
    m.components()
        .iter()
        .zip(gone)
        .enumerate()
        .map(|(a, (images, gone))| {
            let mut out = vec![false; target.size(a as u32)];
            for (&g, &gone) in images.iter().zip(gone) {
                out[g as usize] |= gone;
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
        }
    }
    let removed = removed(&gone, m);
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
    let keep: Vec<Vec<bool>> = removed(&deleted(l), m)
        .into_iter()
        .map(|removed| removed.into_iter().map(|r| !r).collect())
        .collect();
    complement_square(c, l, m, &keep)
}

/// The sub-`C`-set of `x` on the elements marked in `keep` (closed under
/// the action), with its inclusion and the position of each kept element
/// in it (`u32::MAX` for the others). [`Error::NotWellDefined`] (from the
/// constructor) if `keep` is not closed.
fn subobject(c: &Copresheaves, x: &CSet, keep: &[Vec<bool>]) -> Result<Subobject> {
    let category = c.category();
    let mut kept: Vec<Vec<u32>> = Vec::with_capacity(keep.len());
    let mut position: Vec<Vec<u32>> = Vec::with_capacity(keep.len());
    for here in keep {
        let elements: Vec<u32> = (0..here.len() as u32)
            .filter(|&g| here[g as usize])
            .collect();
        let mut pos = vec![u32::MAX; here.len()];
        for (i, &g) in elements.iter().enumerate() {
            pos[g as usize] = i as u32;
        }
        kept.push(elements);
        position.push(pos);
    }
    let sizes: Vec<usize> = kept.iter().map(Vec::len).collect();
    let maps = (0..category.morphism_count() as u32)
        .map(|f| {
            let (a, b) = (category.dom(f) as usize, category.cod(f) as usize);
            kept[a]
                .iter()
                .map(|&g| position[b][x.map(f)[g as usize] as usize])
                .collect()
        })
        .collect();
    let part: CSet = Arc::new(Copresheaf::new(Arc::clone(category), sizes, maps)?);
    // Natural by construction (release builds skip the check; see
    // optimization-2026-11-27.md §2.2): `part(f)` sends the position of `g`
    // to that of `x(f)(g)`, so the inclusion `i ↦ kept[i]` commutes with
    // `f`. `Copresheaf::new` has checked that the marks are closed (an
    // element outside would be `u32::MAX`, out of range).
    let inclusion = NaturalMap::proven(Arc::clone(&part), Arc::clone(x), kept);
    Ok(Subobject {
        inclusion,
        position,
    })
}

/// A sub-`C`-set: its inclusion, and the position in it of each element of
/// the ambient `C`-set (`u32::MAX` outside).
struct Subobject {
    inclusion: NaturalMap,
    position: Vec<Vec<u32>>,
}

impl Subobject {
    fn part(&self) -> &CSet {
        self.inclusion.source()
    }
    /// The factorization `k` through the subobject `d` of a map `f` whose
    /// images it contains; [`Error::NotWellDefined`] if one is outside.
    /// Natural (release builds skip the check; see optimization-2026-11-27.md
    /// §2.2): `d(k(K(f) κ)) = f(K(f) κ) = Z(f)(f κ) = Z(f)(d(k κ)) = d(D(f)(k
    /// κ))` by the naturality of `f` and `d`, and `d` is injective.
    fn corestrict(&self, f: &NaturalMap) -> Result<NaturalMap> {
        let components: Vec<Vec<u32>> = f
            .components()
            .iter()
            .enumerate()
            .map(|(a, images)| {
                images
                    .iter()
                    .map(|&g| self.position[a][g as usize])
                    .collect()
            })
            .collect();
        if components.iter().flatten().any(|&k| k == u32::MAX) {
            return Err(Error::NotWellDefined(
                "a map does not factor through a sub-C-set",
            ));
        }
        Ok(NaturalMap::proven(
            Arc::clone(f.source()),
            Arc::clone(self.part()),
            components,
        ))
    }
}

/// The square `K –k→ D –d→ G` of the sub-`C`-set `D` of `G` on `keep`,
/// with `k` the factorization of `l ; m` through it.
fn complement_square(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
    keep: &[Vec<bool>],
) -> Result<(NaturalMap, NaturalMap)> {
    let context = subobject(c, m.range(), keep)?;
    let k = context.corestrict(&c.pre_compose(l, m)?)?;
    Ok((k, context.inclusion))
}

/// Rewrites `G` along the match `m: L → G` (see the module documentation).
pub fn rewrite_match(c: &Copresheaves, rule: &Rule, m: &NaturalMap) -> Result<Rewrite> {
    let (k, d) = pushout_complement(c, &rule.left, m)?;
    glue(c, rule, k, d)
}

/// The pushout of `D ←k– K –r→ R` along a complement `K –k→ D –d→ G`, as
/// the rewrite of the whole interface and replacement.
fn glue(c: &Copresheaves, rule: &Rule, k: NaturalMap, d: NaturalMap) -> Result<Rewrite> {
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
        kept_interface: c.identity_morphism(rule.interface()),
        kept_replacement: c.identity_morphism(rule.replacement()),
    })
}

/// The condition of the module documentation on matches (monic or not,
/// with identification): a deleted `y ∈ L(d)` may go to `g ∈ G(d)` only if
/// `|G(f)⁻¹(g)| = |L(f)⁻¹(y)|` for every generator `f` into `d`.
struct Dangling {
    deleted: Vec<Vec<bool>>,
    pattern: PreimageCounts,
    target: PreimageCounts,
}

impl Dangling {
    fn new(c: &Copresheaves, l: &NaturalMap, target: &CSet) -> Self {
        let category = c.category();
        Self {
            deleted: deleted(l),
            pattern: PreimageCounts::new(category, l.range()),
            target: PreimageCounts::new(category, target),
        }
    }
    fn allows(&self, d: u32, y: u32, g: u32) -> bool {
        let (d, y, g) = (d as usize, y as usize, g as usize);
        !self.deleted[d][y] || self.pattern.of(d, y) == self.target.of(d, g)
    }
}

/// The dangling condition on matches for the rule and the target, after
/// checking that both belong to `c`.
fn dangling(c: &Copresheaves, rule: &Rule, target: &CSet) -> Result<Dangling> {
    c.check(rule.pattern())?;
    c.check(target)?;
    Ok(Dangling::new(c, &rule.left, target))
}

/// Debug builds: each match is applicable under the semantics.
fn debug_check(c: &Copresheaves, rule: &Rule, semantics: Semantics, found: &[NaturalMap]) {
    for m in found {
        debug_assert_eq!(
            applicability(c, rule, m, semantics),
            Ok(None),
            "a match found by the search is not applicable"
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
    matches_with(c, rule, target, &MatchOptions::default(), limit)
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
    rewrite_with(c, rule, target, &MatchOptions::default())
}

/// The semantics of a rewriting step (Catlab's rule types `:DPO`, `:SqPO`
/// and `:SPO`, from my knowledge of them); see the module documentation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Semantics {
    /// Double pushout: the match must satisfy the gluing conditions.
    #[default]
    Dpo,
    /// Sesqui-pushout: a final pullback complement, then a pushout; the
    /// match must not identify an element the rule keeps with one it
    /// deletes. Dangling elements are deleted.
    Sqpo,
    /// Single pushout, in the category of partial maps: every match
    /// applies; dangling elements are deleted, and so are the elements a
    /// conflict touches (deletion wins).
    Spo,
}

/// Which matches [`matches_with`] looks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MatchOptions {
    /// The semantics whose applicable matches are wanted.
    pub semantics: Semantics,
    /// Monic matches only.
    pub monic: bool,
}

impl Default for MatchOptions {
    /// The matches of [`matches()`]: monic, for double-pushout rewriting.
    fn default() -> Self {
        Self {
            semantics: Semantics::Dpo,
            monic: true,
        }
    }
}

impl MatchOptions {
    pub fn new(semantics: Semantics, monic: bool) -> Self {
        Self { semantics, monic }
    }
}

/// Whether the match identifies an element the rule keeps with one it
/// deletes (in some object, one value is the image of both).
fn has_conflict(gone: &[Vec<bool>], m: &NaturalMap) -> bool {
    let target = m.range();
    m.components()
        .iter()
        .zip(gone)
        .enumerate()
        .any(|(a, (images, gone))| {
            let mut owner = vec![(false, false); target.size(a as u32)];
            for (&g, &gone) in images.iter().zip(gone) {
                let o = &mut owner[g as usize];
                if gone {
                    o.0 = true;
                } else {
                    o.1 = true;
                }
            }
            owner.iter().any(|&(deleted, kept)| deleted && kept)
        })
}

/// The checks shared by the constructions on `l: K ↪ L` and `m: L → G`.
fn check_span(c: &Copresheaves, l: &NaturalMap, m: &NaturalMap) -> Result<()> {
    c.check(l.source())?;
    if m.source() != l.range() {
        return Err(Error::NotComposable);
    }
    if !c.is_monomorphism(l)? {
        return Err(Error::NotMonomorphism);
    }
    Ok(())
}

/// Why the match does not apply under `semantics`, or `None` if it does:
/// for DPO the gluing conditions ([`gluing_conditions`]), for SqPO the
/// absence of a conflict, for SPO nothing. The errors of
/// [`gluing_conditions`].
pub fn applicability(
    c: &Copresheaves,
    rule: &Rule,
    m: &NaturalMap,
    semantics: Semantics,
) -> Result<Option<&'static str>> {
    match semantics {
        Semantics::Dpo => gluing_conditions(c, &rule.left, m),
        Semantics::Sqpo => {
            check_span(c, &rule.left, m)?;
            Ok(has_conflict(&deleted(&rule.left), m).then_some(
                "conflict: the match identifies an element the rule keeps with one it deletes",
            ))
        }
        Semantics::Spo => {
            check_span(c, &rule.left, m)?;
            Ok(None)
        }
    }
}

/// Lists of `(object, element)` pairs indexed by the elements of a `C`-set,
/// numbered object by object (`items[start[i]..start[i + 1]]` for the
/// element `i`).
struct Lists {
    offsets: Vec<usize>,
    start: Vec<usize>,
    items: Vec<(u32, u32)>,
}

impl Lists {
    /// The lists of the elements of `x`, filled from `(object, element,
    /// item)` triples (each list in the order given).
    fn new(x: &CSet, pairs: impl Iterator<Item = (usize, u32, (u32, u32))> + Clone) -> Self {
        let mut offsets = Vec::with_capacity(x.sizes().len() + 1);
        let mut total = 0;
        for &n in x.sizes() {
            offsets.push(total);
            total += n;
        }
        offsets.push(total);
        let mut start = vec![0usize; total + 1];
        for (b, t, _) in pairs.clone() {
            start[offsets[b] + t as usize + 1] += 1;
        }
        for i in 0..total {
            start[i + 1] += start[i];
        }
        let mut fill = start.clone();
        let mut items = vec![(0, 0); start[total]];
        for (b, t, item) in pairs {
            let at = &mut fill[offsets[b] + t as usize];
            items[*at] = item;
            *at += 1;
        }
        Self {
            offsets,
            start,
            items,
        }
    }
    /// The elements `e` with `s(e) = t` for a generator `s`, for each `t ∈
    /// X(b)` (with repeats).
    fn preimages(c: &Copresheaves, x: &CSet) -> Self {
        let category = c.category();
        let arcs = category.generating_set().iter().flat_map(|&s| {
            let (a, b) = (category.dom(s), category.cod(s) as usize);
            x.map(s)
                .iter()
                .enumerate()
                .map(move |(e, &t)| (b, t, (a, e as u32)))
        });
        Self::new(x, arcs)
    }
    /// The elements `κ ∈ K(b)` with `f(κ) = t`, for each `t ∈ Z(b)` (`f: K →
    /// Z`).
    fn fibers(f: &NaturalMap) -> Self {
        let pairs = f.components().iter().enumerate().flat_map(|(b, images)| {
            images
                .iter()
                .enumerate()
                .map(move |(kappa, &t)| (b, t, (b as u32, kappa as u32)))
        });
        Self::new(f.range(), pairs)
    }
    #[inline]
    fn of(&self, b: u32, t: u32) -> &[(u32, u32)] {
        let i = self.offsets[b as usize] + t as usize;
        &self.items[self.start[i]..self.start[i + 1]]
    }
}

/// The unmarked elements, as `(object, element)`.
fn unmarked(keep: &[Vec<bool>]) -> Vec<(u32, u32)> {
    keep.iter()
        .enumerate()
        .flat_map(|(b, marks)| {
            marks
                .iter()
                .enumerate()
                .filter(|&(_, &kept)| !kept)
                .map(move |(t, _)| (b as u32, t as u32))
        })
        .collect()
}

/// One round of the shrinking of [`largest_closed`]: removes every marked
/// element that some generator maps to an unmarked one (as the round goes);
/// whether it removed any.
fn removal_round(c: &Copresheaves, x: &CSet, keep: &mut [Vec<bool>]) -> bool {
    let category = c.category();
    let mut changed = false;
    for &s in category.generating_set() {
        let (a, b) = (category.dom(s) as usize, category.cod(s) as usize);
        for (e, &t) in x.map(s).iter().enumerate() {
            if keep[a][e] && !keep[b][t as usize] {
                keep[a][e] = false;
                changed = true;
            }
        }
    }
    changed
}

/// Shrinks the marked elements of `x` to the largest sub-`C`-set inside
/// them: the marked elements from which no path of generators reaches an
/// unmarked one. Rounds over all the generators remove the elements that
/// map to an unmarked one until a round removes nothing; after two rounds
/// that removed something (the paths are longer than the schema's
/// generators make them in graphs), a worklist removes the rest, each
/// element once: those reached backwards from the unmarked elements along
/// the generators.
///
/// **Proof.** Every removed element has a path of generators to an
/// unmarked element, so no sub-`C`-set inside the marks contains it (the
/// path stays in it); a round or the worklist only removes such elements.
/// When a round removes nothing, or when the worklist is empty (every
/// unmarked element, at its start or removed, has been processed), no
/// marked element maps to an unmarked one by a generator: the marks are
/// closed under the generators, hence under every morphism (each is an
/// identity or a composite of generators). So the result is the largest
/// sub-`C`-set inside the marks whichever way it ends. The rounds cost
/// `Σ |X(f)|` each and can take as many rounds as the longest path (a
/// successor map numbered upward removes one element per round); the
/// worklist costs `O(Σ |X(f)|)` once, but more than a round to set up.
fn largest_closed(c: &Copresheaves, x: &CSet, keep: &mut [Vec<bool>]) {
    for _ in 0..2 {
        if !removal_round(c, x, keep) {
            return;
        }
    }
    let preimages = Lists::preimages(c, x);
    let mut stack = unmarked(keep);
    while let Some((b, t)) = stack.pop() {
        for &(a, e) in preimages.of(b, t) {
            if std::mem::replace(&mut keep[a as usize][e as usize], false) {
                stack.push((a, e));
            }
        }
    }
}

/// The marks of the elements of `G` outside `m(L ∖ l(K))`.
fn outside_deleted(l: &NaturalMap, m: &NaturalMap) -> Vec<Vec<bool>> {
    removed(&deleted(l), m)
        .into_iter()
        .map(|removed| removed.into_iter().map(|r| !r).collect())
        .collect()
}

/// The final pullback complement `K –k→ D –d→ G` of `l: K ↪ L` and `m: L →
/// G` (sesqui-pushout rewriting; see the module documentation): `D =
/// ∀_m(K)`, the largest sub-`C`-set of `G` that meets `m(L ∖ l(K))`
/// nowhere. [`Error::NotWellDefined`] if the match has a conflict (then no
/// final pullback complement exists); the errors of [`gluing_conditions`]
/// on the shapes.
pub fn final_pullback_complement(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
) -> Result<(NaturalMap, NaturalMap)> {
    check_span(c, l, m)?;
    if has_conflict(&deleted(l), m) {
        return Err(Error::NotWellDefined(
            "conflict: the match identifies an element the rule keeps with one it deletes",
        ));
    }
    let mut keep = outside_deleted(l, m);
    largest_closed(c, m.range(), &mut keep);
    complement_square(c, l, m, &keep)
}

/// Rewrites `G` along the match `m: L → G` under `semantics` (see the
/// module documentation); [`Error::NotWellDefined`] if the match does not
/// apply ([`applicability`]).
pub fn rewrite_match_with(
    c: &Copresheaves,
    rule: &Rule,
    m: &NaturalMap,
    semantics: Semantics,
) -> Result<Rewrite> {
    match semantics {
        Semantics::Dpo => rewrite_match(c, rule, m),
        Semantics::Sqpo => {
            let (k, d) = final_pullback_complement(c, &rule.left, m)?;
            glue(c, rule, k, d)
        }
        Semantics::Spo => single_pushout(c, rule, m),
    }
}

/// The end of the shrinking of [`single_pushout`] when two rounds did not
/// settle it: one worklist over both sides, from every element removed so
/// far (see there). `kk = l ; m` and `r` give the images of `K`.
fn finish_valid_pair(
    c: &Copresheaves,
    kk: &NaturalMap,
    r: &NaturalMap,
    in_d: &mut [Vec<bool>],
    in_r: &mut [Vec<bool>],
) {
    let (target, replacement) = (kk.range(), r.range());
    let (preimages_g, preimages_r) = (
        Lists::preimages(c, target),
        Lists::preimages(c, replacement),
    );
    let (at_g, at_r) = (Lists::fibers(kk), Lists::fibers(r));
    let (into_g, into_r) = (kk.components(), r.components());
    let (mut removed_g, mut removed_r) = (unmarked(in_d), unmarked(in_r));
    loop {
        if let Some((b, t)) = removed_g.pop() {
            for &(a, e) in preimages_g.of(b, t) {
                if std::mem::replace(&mut in_d[a as usize][e as usize], false) {
                    removed_g.push((a, e));
                }
            }
            for &(a, kappa) in at_g.of(b, t) {
                let y = into_r[a as usize][kappa as usize];
                if std::mem::replace(&mut in_r[a as usize][y as usize], false) {
                    removed_r.push((a, y));
                }
            }
        } else if let Some((b, t)) = removed_r.pop() {
            for &(a, e) in preimages_r.of(b, t) {
                if std::mem::replace(&mut in_r[a as usize][e as usize], false) {
                    removed_r.push((a, e));
                }
            }
            for &(a, kappa) in at_r.of(b, t) {
                let g = into_g[a as usize][kappa as usize];
                if std::mem::replace(&mut in_d[a as usize][g as usize], false) {
                    removed_g.push((a, g));
                }
            }
        } else {
            return;
        }
    }
}

/// The single-pushout rewrite (see the module documentation): the largest
/// pair of domains `(D, R₀)`, by shrinking from `(G ∖ m(L ∖ l(K)), R)`,
/// then the pushout of `D ← K₀ → R₀`.
///
/// The shrinking alternates the closures ([`largest_closed`]) and the
/// agreement at `K` (an element of `K` whose image survives on one side
/// only is removed on both) until nothing changes, at most twice; then one
/// worklist over both sides finishes: an element removed from `D` removes
/// its preimages under the generators in `G` and, for each `κ` with `m(l
/// κ)` at it, `r κ` from `R₀`; an element removed from `R₀` does the same
/// on the other side. **Proof** (the steps of the module documentation):
/// every removal is forced (by induction, a removed element is outside
/// every valid pair: a sub-`C`-set containing a preimage would contain the
/// removed image, and validity ties `m(l κ)` to `r κ`). The alternation
/// ends with a valid pair when a round changes nothing; the worklist starts
/// from every element removed so far, and when it is empty every removed
/// element has been processed, so the pair meets `m(L ∖ l(K))` nowhere, is
/// closed under the generators on both sides, and agrees at every `κ`. Both
/// ways end at a valid pair containing every valid pair: the largest.
fn single_pushout(c: &Copresheaves, rule: &Rule, m: &NaturalMap) -> Result<Rewrite> {
    let (l, r) = (&rule.left, &rule.right);
    check_span(c, l, m)?;
    let target = m.range();
    let replacement = r.range();
    let kept_into_target = c.pre_compose(l, m)?;
    let mut in_d = outside_deleted(l, m);
    let mut in_r: Vec<Vec<bool>> = (0..replacement.sizes().len())
        .map(|a| vec![true; replacement.size(a as u32)])
        .collect();
    let (into_g, into_r) = (kept_into_target.components(), r.components());
    let mut settled = false;
    for _ in 0..2 {
        largest_closed(c, target, &mut in_d);
        largest_closed(c, replacement, &mut in_r);
        // An element of `K` whose image survives on one side only: remove
        // it on both (no valid pair keeps the other).
        let mut changed = false;
        for (a, (into_g, into_r)) in into_g.iter().zip(into_r).enumerate() {
            for (&g, &y) in into_g.iter().zip(into_r) {
                let (g, y) = (g as usize, y as usize);
                if in_d[a][g] != in_r[a][y] {
                    in_d[a][g] = false;
                    in_r[a][y] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            settled = true;
            break;
        }
    }
    if !settled {
        finish_valid_pair(c, &kept_into_target, r, &mut in_d, &mut in_r);
    }
    let in_k: Vec<Vec<bool>> = kept_into_target
        .components()
        .iter()
        .enumerate()
        .map(|(a, images)| images.iter().map(|&g| in_d[a][g as usize]).collect())
        .collect();
    let context = subobject(c, target, &in_d)?;
    let kept_replacement = subobject(c, replacement, &in_r)?;
    let kept_interface = subobject(c, rule.interface(), &in_k)?;
    let k0 = &kept_interface.inclusion;
    let into_context = context.corestrict(&c.pre_compose(k0, &kept_into_target)?)?;
    let into_replacement = kept_replacement.corestrict(&c.pre_compose(k0, r)?)?;
    let Cone { vertex, legs } = c.pushout(&[into_context.clone(), into_replacement])?;
    let [into_result, comatch] =
        <[NaturalMap; 2]>::try_from(legs).map_err(|legs| Error::WrongLength {
            what: "legs of a pushout of a span",
            expected: 2,
            actual: legs.len(),
        })?;
    Ok(Rewrite {
        context: Arc::clone(context.part()),
        interface_into_context: into_context,
        context_into_target: context.inclusion,
        result: vertex,
        context_into_result: into_result,
        comatch,
        kept_interface: kept_interface.inclusion,
        kept_replacement: kept_replacement.inclusion,
    })
}

/// The matches `L → G` of the rule's pattern that apply under
/// `options.semantics` (monic ones only if `options.monic`), in the order of
/// [`homsearch::homomorphisms`] ([`Error::LimitExceeded`] if there are more
/// than `limit` of them). They are searched for directly, the conditions
/// pruning the search (see the module documentation), not filtered from all
/// the matches.
pub fn matches_with(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
    options: &MatchOptions,
    limit: usize,
) -> Result<Vec<NaturalMap>> {
    let search = if options.monic {
        SearchOptions::monic()
    } else {
        SearchOptions::default()
    };
    let dangling = dangling(c, rule, target)?;
    let allowed = |d: u32, y: u32, g: u32| dangling.allows(d, y, g);
    let found = homsearch::collect(
        c,
        rule.pattern(),
        target,
        &search,
        hooks(rule, options.semantics, &allowed),
        limit,
    )?;
    debug_check(c, rule, options.semantics, &found);
    Ok(found)
}

/// The search hooks of the matches applicable under `semantics`.
fn hooks<'a>(
    rule: &Rule,
    semantics: Semantics,
    allowed: &'a dyn Fn(u32, u32, u32) -> bool,
) -> Hooks<'a> {
    let marked = deleted(&rule.left);
    match semantics {
        Semantics::Dpo => Hooks {
            allowed: Some(allowed),
            separation: Some(Separation {
                marked,
                sharing: Sharing::Alone,
            }),
            ..Hooks::default()
        },
        Semantics::Sqpo => Hooks {
            separation: Some(Separation {
                marked,
                sharing: Sharing::Apart,
            }),
            ..Hooks::default()
        },
        Semantics::Spo => Hooks::default(),
    }
}

/// Rewrites `G` along its first match that applies under
/// `options.semantics` (the first of [`matches_with`]), or `None` if there
/// is none; the match is returned with the rewrite. The search stops at the
/// first match.
pub fn rewrite_with(
    c: &Copresheaves,
    rule: &Rule,
    target: &CSet,
    options: &MatchOptions,
) -> Result<Option<(NaturalMap, Rewrite)>> {
    let search = if options.monic {
        SearchOptions::monic()
    } else {
        SearchOptions::default()
    };
    let dangling = dangling(c, rule, target)?;
    let allowed = |d: u32, y: u32, g: u32| dangling.allows(d, y, g);
    let first = homsearch::first(
        c,
        rule.pattern(),
        target,
        &search,
        hooks(rule, options.semantics, &allowed),
    )?;
    debug_check(c, rule, options.semantics, first.as_slice());
    match first {
        None => Ok(None),
        Some(m) => {
            let rewritten = rewrite_match_with(c, rule, &m, options.semantics)?;
            Ok(Some((m, rewritten)))
        }
    }
}
