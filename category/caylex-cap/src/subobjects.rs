//! Subobjects: the Heyting algebra of the subobjects of an object (CAP's
//! `IntersectionSubobject`, `UnionSubobject`, `ImplicationSubobject`,
//! `PseudoComplementSubobject`; Catlab's `meet`, `join`, `implies`,
//! `negate`, `top`, `bottom` on `SubCSet`), for finite sets and `C`-sets,
//! and the subobject classifier of the `C`-sets (CAP's `Toposes`).
//!
//! A subobject of `A` is given by a monomorphism `m: S → A`; the results
//! are the canonical representatives, the inclusions of the subsets (of
//! each `A(c)`, for `C`-sets) with their elements in increasing order.
//! Every operation refuses an input that is not a monomorphism
//! ([`Error::NotMonomorphism`]) and two subobjects of different objects
//! ([`Error::NotADiagram`]); for `C`-sets, also a `C`-set or a natural map
//! over another category ([`Error::CategoryMismatch`]).
//!
//! **`C`-sets.** The subobjects of `X` are the families of subsets `S(c) ⊆
//! X(c)` closed under the action. Meets and joins are pointwise
//! intersections and unions (closed when both are). The implication is
//! `(A ⇒ B)(c) = {x ∈ X(c) : X(f)(x) ∈ A(d) implies X(f)(x) ∈ B(d) for
//! every f: c → d}`: it is closed (for `g: c → c'` and `f': c' → d`, `X(f')(X(g)
//! x) = X(g ; f')(x)`), it contains `K` iff `K ∧ A ≤ B` (if `K ≤ A ⇒ B`, an
//! `x ∈ K ∧ A` gives `f = id`; conversely `X(f)(x) ∈ K` for `x ∈ K`), and so
//! it is the Heyting implication. The pseudo-complement is `A ⇒ ∅`.
//!
//! **Subobject classifier of `C`-sets.** `Ω(c)` is the set of cosieves on
//! `c`: sets of morphisms out of `c` closed under composition after (`f ∈
//! S` implies `f ; g ∈ S`), and `Ω(f: c → d)(S) = {g : f ; g ∈ S}`. `true` is
//! the maximal cosieve, and a subobject `S ⊆ X` is classified by `χ(x) = {f:
//! c → d : X(f)(x) ∈ S(d)}`, so that `x ∈ S(c)` iff `id_c ∈ χ(x)` iff
//! `χ(x)` is maximal. [`HasSubobjectClassifier::subobject`] refuses a `χ`
//! into anything but this `Ω` ([`Error::NotADiagram`]).
//!
//! **Listing the cosieves.** The cosieves on `c` are the up-sets of the
//! preorder `f ≤ f ; g` on the morphisms out of `c`, in the order of
//! `leaving(c)`. A depth-first search decides the first undecided morphism,
//! first out, with every morphism below it, then in, with every morphism
//! above it; by transitivity, neither contradicts an earlier decision.
//! Two cosieves found are told apart first at the morphism where their
//! branches split, out in the earlier one, and they agree on every
//! morphism before it (all decided there). So the search finds the
//! cosieves in increasing lexicographic order of their indicators over
//! `leaving(c)` (`false < true`), and that order numbers `Ω(c)`: the empty
//! cosieve is `0` and the maximal one, `true`, is the last. A cosieve is
//! stored as a string of bits, the `i`-th morphism at bit `63 − i mod 64`
//! of word `⌊i / 64⌋`, so that the order of the strings as sequences of
//! words is that lexicographic order, and the number of a cosieve is found
//! by binary search. The search undoes its decisions along a trail instead
//! of copying its state, and finds at most [`COSIEVE_LIMIT`] cosieves on
//! an object ([`Error::LimitExceeded`] beyond).
use crate::category::Category;
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::HasTerminalObject;
use crate::structure::HasSubobjectClassifier;
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::cmp::Ordering;
use std::sync::Arc;

/// The Heyting algebra of the subobjects of each object (see the module
/// documentation, also for the errors).
pub trait HasSubobjectLattice: Category {
    /// `id_A`, the largest subobject.
    fn top_subobject(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// The least subobject (the empty one).
    fn bottom_subobject(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `m ∧ n`, the greatest subobject below both.
    fn intersection_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// `m ∨ n`, the least subobject above both.
    fn union_subobject(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<Self::Morphism>;
    /// `m ⇒ n`, the greatest `k` with `k ∧ m ≤ n`.
    fn implication_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// `¬m = m ⇒ ⊥`, the greatest subobject disjoint from `m`.
    fn pseudo_complement_subobject(&self, m: &Self::Morphism) -> Result<Self::Morphism> {
        let bottom = self.bottom_subobject(&self.range(m))?;
        self.implication_subobject(m, &bottom)
    }
    /// Whether `m ≤ n`: `m` factors through `n`.
    fn is_subobject_contained(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<bool>;
}

/// The indicator of the image of `images`, a map into `0..range`
/// ([`Error::NotMonomorphism`] unless it is injective).
fn image_indicator(images: &[u32], range: usize) -> Result<Vec<bool>> {
    let mut flags = vec![false; range];
    for &y in images {
        if std::mem::replace(&mut flags[y as usize], true) {
            return Err(Error::NotMonomorphism);
        }
    }
    Ok(flags)
}

/// The indicator of the image of a monomorphism of finite sets.
fn indicator(m: &FinMap) -> Result<Vec<bool>> {
    image_indicator(m.images(), m.range())
}

/// The inclusion of the flagged elements, in increasing order.
fn inclusion(flags: &[bool]) -> FinMap {
    let images: Vec<u32> = (0..flags.len() as u32)
        .filter(|&x| flags[x as usize])
        .collect();
    FinMap::raw(images.len(), flags.len(), images)
}

/// The indicators of two subobjects of one set.
fn indicators(m: &FinMap, n: &FinMap) -> Result<(Vec<bool>, Vec<bool>)> {
    if m.range() != n.range() {
        return Err(Error::NotADiagram);
    }
    Ok((indicator(m)?, indicator(n)?))
}

impl HasSubobjectLattice for FinSets {
    fn top_subobject(&self, &a: &usize) -> Result<FinMap> {
        Ok(self.identity_morphism(&a))
    }
    fn bottom_subobject(&self, &a: &usize) -> Result<FinMap> {
        Ok(FinMap::raw(0, a, Vec::new()))
    }
    fn intersection_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| x && y).collect::<Vec<_>>(),
        ))
    }
    fn union_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| x || y).collect::<Vec<_>>(),
        ))
    }
    /// `(A \ M) ∪ N`.
    fn implication_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| !x || y).collect::<Vec<_>>(),
        ))
    }
    fn is_subobject_contained(&self, m: &FinMap, n: &FinMap) -> Result<bool> {
        let (a, b) = indicators(m, n)?;
        Ok(a.iter().zip(&b).all(|(&x, &y)| !x || y))
    }
}

/// At most this many cosieves on an object are listed (more is
/// [`Error::LimitExceeded`]).
pub const COSIEVE_LIMIT: usize = 1 << 20;

/// The flags of a sub-`C`-set: `flags[c][x]` for `x ∈ X(c)`.
type Flags = Vec<Vec<bool>>;

/// The indicator of the image of a monomorphism of `C`-sets, read from its
/// components in place.
fn cset_indicator(csets: &Copresheaves, m: &NaturalMap) -> Result<Flags> {
    let range = csets.range(m);
    csets.check(&range)?;
    (0..range.category().object_count() as u32)
        .map(|c| image_indicator(&m.components()[c as usize], range.size(c)))
        .collect()
}

/// The flags of two subobjects of one `C`-set.
fn cset_indicators(
    csets: &Copresheaves,
    m: &NaturalMap,
    n: &NaturalMap,
) -> Result<(CSet, Flags, Flags)> {
    let x = csets.range(m);
    if csets.range(n) != x {
        return Err(Error::NotADiagram);
    }
    Ok((x, cset_indicator(csets, m)?, cset_indicator(csets, n)?))
}

/// The sub-`C`-set of `x` with the flagged elements (closed under the
/// action, which every caller ensures), in increasing order at each
/// object, and its inclusion.
fn sub_cset(x: &CSet, flags: &Flags) -> Result<NaturalMap> {
    let category = Arc::clone(x.category());
    let elements: Vec<Vec<u32>> = flags
        .iter()
        .map(|f| (0..f.len() as u32).filter(|&y| f[y as usize]).collect())
        .collect();
    let rank: Vec<Vec<u32>> = flags
        .iter()
        .map(|f| {
            let mut next = 0;
            f.iter()
                .map(|&flag| {
                    let r = next;
                    next += u32::from(flag);
                    r
                })
                .collect()
        })
        .collect();
    let maps = (0..category.morphism_count() as u32)
        .map(|f| {
            let (c, d) = (category.dom(f) as usize, category.cod(f) as usize);
            elements[c]
                .iter()
                .map(|&y| {
                    let image = x.map(f)[y as usize] as usize;
                    if !flags[d][image] {
                        return Err(Error::NotWellDefined(
                            "subobject (not closed under the action)",
                        ));
                    }
                    Ok(rank[d][image])
                })
                .collect::<Result<Vec<u32>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    let sizes = elements.iter().map(Vec::len).collect();
    let sub = Arc::new(Copresheaf::new(category, sizes, maps)?);
    // The inclusion commutes with the action by the construction of `maps`.
    Ok(NaturalMap::proven(sub, Arc::clone(x), elements))
}

/// The pointwise combination of two subobjects, or of one, by `op`.
fn combine(
    csets: &Copresheaves,
    m: &NaturalMap,
    n: &NaturalMap,
    op: impl Fn(bool, bool) -> bool,
) -> Result<NaturalMap> {
    let (x, a, b) = cset_indicators(csets, m, n)?;
    let flags: Flags = a
        .iter()
        .zip(&b)
        .map(|(a, b)| a.iter().zip(b).map(|(&p, &q)| op(p, q)).collect())
        .collect();
    sub_cset(&x, &flags)
}

impl HasSubobjectLattice for Copresheaves {
    fn top_subobject(&self, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        Ok(self.identity_morphism(a))
    }
    fn bottom_subobject(&self, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        let flags = a.sizes().iter().map(|&n| vec![false; n]).collect();
        sub_cset(a, &flags)
    }
    fn intersection_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        combine(self, m, n, |p, q| p && q)
    }
    fn union_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        combine(self, m, n, |p, q| p || q)
    }
    /// `x ∈ (A ⇒ B)(c)` iff `X(f)(x) ∈ A(d)` implies `X(f)(x) ∈ B(d)` for
    /// every `f: c → d` (see the module documentation).
    fn implication_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        let (x, a, b) = cset_indicators(self, m, n)?;
        let category = x.category();
        let flags: Flags = (0..category.object_count() as u32)
            .map(|c| {
                (0..x.size(c))
                    .map(|y| {
                        category.leaving(c).iter().all(|&f| {
                            let d = category.cod(f) as usize;
                            let image = x.map(f)[y] as usize;
                            !a[d][image] || b[d][image]
                        })
                    })
                    .collect()
            })
            .collect();
        sub_cset(&x, &flags)
    }
    fn is_subobject_contained(&self, m: &NaturalMap, n: &NaturalMap) -> Result<bool> {
        let (_, a, b) = cset_indicators(self, m, n)?;
        Ok(a.iter()
            .zip(&b)
            .all(|(a, b)| a.iter().zip(b).all(|(&p, &q)| !p || q)))
    }
}

/// The word and the mask of the bit of position `i` in a string of bits
/// (see the module documentation, "Listing the cosieves").
#[inline]
fn bit(i: usize) -> (usize, u64) {
    (i / 64, 1 << (63 - i % 64))
}

/// The cosieves on one object, numbered as in `Ω`: strings of `words`
/// words each, one after another, in increasing order (see the module
/// documentation, "Listing the cosieves").
struct Sieves {
    words: usize,
    bits: Vec<u64>,
}

impl Sieves {
    fn count(&self) -> usize {
        self.bits.len() / self.words
    }
    fn get(&self, k: usize) -> &[u64] {
        &self.bits[k * self.words..(k + 1) * self.words]
    }
    /// The number of `key`, which is one of the cosieves (every caller
    /// builds a cosieve), by binary search.
    fn number(&self, key: &[u64]) -> u32 {
        if let [word] = key {
            // One word a string (at most 64 morphisms out of the object).
            return self
                .bits
                .binary_search(word)
                .expect("a cosieve that is listed") as u32;
        }
        let (mut low, mut high) = (0, self.count());
        while low < high {
            let middle = low + (high - low) / 2;
            match self.get(middle).cmp(key) {
                Ordering::Less => low = middle + 1,
                Ordering::Greater => high = middle,
                Ordering::Equal => return middle as u32,
            }
        }
        panic!("a cosieve that is not listed");
    }
}

/// A preorder on `0..n`: `above(i)` lists the elements at or above `i`,
/// `below(i)` those at or below it (both with `i`, possibly repeated), as
/// slices of one buffer each.
struct Preorder {
    above: Vec<u32>,
    above_starts: Vec<usize>,
    below: Vec<u32>,
    below_starts: Vec<usize>,
}

impl Preorder {
    /// `f_i ≤ f_i ; g` on `leaving` (the morphisms out of one object), with
    /// `position` the position of each morphism in its `leaving`: `above(i)`
    /// is the row of composites of `f_i`, `below` its transpose.
    fn of_cosieves(category: &ValidatedFinCat, leaving: &[u32], position: &[u32]) -> Self {
        let n = leaving.len();
        let mut above = Vec::new();
        let mut above_starts = Vec::with_capacity(n + 1);
        above_starts.push(0);
        for &f in leaving {
            above.extend(category.row_of(f).iter().map(|&h| position[h as usize]));
            above_starts.push(above.len());
        }
        let mut below_starts = vec![0; n + 1];
        for &j in &above {
            below_starts[j as usize + 1] += 1;
        }
        for j in 0..n {
            below_starts[j + 1] += below_starts[j];
        }
        let mut fill = below_starts.clone();
        let mut below = vec![0; above.len()];
        for i in 0..n {
            for &j in &above[above_starts[i]..above_starts[i + 1]] {
                below[fill[j as usize]] = i as u32;
                fill[j as usize] += 1;
            }
        }
        Self {
            above,
            above_starts,
            below,
            below_starts,
        }
    }
    fn len(&self) -> usize {
        self.above_starts.len() - 1
    }
    fn above(&self, i: usize) -> &[u32] {
        &self.above[self.above_starts[i]..self.above_starts[i + 1]]
    }
    fn below(&self, i: usize) -> &[u32] {
        &self.below[self.below_starts[i]..self.below_starts[i + 1]]
    }

    /// The up-sets, in increasing order of their strings of bits (see the
    /// module documentation, "Listing the cosieves"): depth-first, the
    /// first undecided element out (with every element below it) before
    /// in (with every element above it), each decision undone along the
    /// trail. Every element before the one decided is decided already, so
    /// the next undecided one is looked for after it.
    fn up_sets(&self) -> Result<Sieves> {
        let n = self.len();
        let words = n.div_ceil(64).max(1);
        let mut decided = vec![false; n];
        // The bits of the elements decided in.
        let mut inside = vec![0u64; words];
        // The elements decided, in order.
        let mut trail: Vec<u32> = Vec::with_capacity(n);
        // For each decision: the element, the length of the trail before
        // it, and whether its branch "in" is taken.
        let mut frames: Vec<(usize, usize, bool)> = Vec::new();
        let mut bits = Vec::new();
        let mut count = 0;
        let mut next = 0;
        loop {
            while let Some(i) = (next..n).find(|&i| !decided[i]) {
                frames.push((i, trail.len(), false));
                for &j in self.below(i) {
                    let j = j as usize;
                    if !decided[j] {
                        decided[j] = true;
                        trail.push(j as u32);
                    }
                }
                next = i + 1;
            }
            if count == COSIEVE_LIMIT {
                return Err(Error::LimitExceeded {
                    limit: COSIEVE_LIMIT,
                });
            }
            bits.extend_from_slice(&inside);
            count += 1;
            // Back to the last decision with its branch "in" not taken.
            loop {
                let Some(&(i, mark, taken)) = frames.last() else {
                    debug_assert!(
                        (1..count)
                            .all(|k| bits[(k - 1) * words..k * words]
                                < bits[k * words..(k + 1) * words]),
                        "the cosieves are found in increasing order"
                    );
                    return Ok(Sieves { words, bits });
                };
                for j in trail.drain(mark..) {
                    let j = j as usize;
                    decided[j] = false;
                    let (w, mask) = bit(j);
                    inside[w] &= !mask;
                }
                if taken {
                    frames.pop();
                    continue;
                }
                frames.last_mut().expect("a decision").2 = true;
                for &j in self.above(i) {
                    let j = j as usize;
                    if !decided[j] {
                        decided[j] = true;
                        let (w, mask) = bit(j);
                        inside[w] |= mask;
                        trail.push(j as u32);
                    }
                }
                next = i + 1;
                break;
            }
        }
    }
}

/// The cosieves on every object of a finite category, numbered as in `Ω`,
/// with the position of each morphism among those leaving its domain.
struct Cosieves {
    on: Vec<Sieves>,
    position: Vec<u32>,
}

impl Cosieves {
    fn new(category: &ValidatedFinCat) -> Result<Self> {
        let objects = category.object_count() as u32;
        let mut position = vec![0; category.morphism_count()];
        for c in 0..objects {
            for (i, &f) in category.leaving(c).iter().enumerate() {
                position[f as usize] = i as u32;
            }
        }
        let on = (0..objects)
            .map(|c| Preorder::of_cosieves(category, category.leaving(c), &position).up_sets())
            .collect::<Result<_>>()?;
        Ok(Self { on, position })
    }

    /// The number of the maximal cosieve on `c`, the last one.
    fn maximal(&self, c: u32) -> u32 {
        self.on[c as usize].count() as u32 - 1
    }

    /// `Ω(f)` for `f: c → d`: each cosieve `S` on `c` to the number of `{g
    /// : f ; g ∈ S}`, whose `g`-th bit is the bit of `f ; g` in `S`.
    fn action(&self, category: &ValidatedFinCat, f: u32) -> Vec<u32> {
        let (from, to) = (
            &self.on[category.dom(f) as usize],
            &self.on[category.cod(f) as usize],
        );
        // For each `g`, the word of `f ; g` and the shift that brings its bit
        // down to bit 0 (copied without a branch).
        let shift: Vec<(usize, u32)> = category
            .row_of(f)
            .iter()
            .map(|&h| {
                let i = self.position[h as usize] as usize;
                (i / 64, 63 - (i % 64) as u32)
            })
            .collect();
        if from.words == 1 && to.words == 1 {
            return from
                .bits
                .iter()
                .map(|&s| {
                    let key = shift
                        .iter()
                        .enumerate()
                        .fold(0, |key, (g, &(_, at))| key | ((s >> at) & 1) << (63 - g));
                    to.number(&[key])
                })
                .collect();
        }
        let mut key = vec![0u64; to.words];
        (0..from.count())
            .map(|k| {
                let s = from.get(k);
                key.fill(0);
                for (g, &(w, at)) in shift.iter().enumerate() {
                    key[g / 64] |= ((s[w] >> at) & 1) << (63 - g % 64);
                }
                to.number(&key)
            })
            .collect()
    }

    /// Whether `y`, a `C`-set over `category`, is `Ω`: whether it has the
    /// sizes of `Ω` and the action of `Ω` on each member of the generating
    /// set. That is equality of `C`-sets, since every other morphism acts
    /// by the composite of the actions of the generators, in `y` as in `Ω`
    /// (both are functors); and it skips building `Ω`.
    fn is_omega(&self, category: &ValidatedFinCat, y: &Copresheaf) -> bool {
        y.sizes().len() == self.on.len()
            && y.sizes().iter().zip(&self.on).all(|(&n, s)| n == s.count())
            && category
                .generating_set()
                .iter()
                .all(|&s| y.map(s) == self.action(category, s))
    }

    /// `Ω`: the action of each member of the generating set, extended to
    /// every morphism by composition (`Copresheaf::extend`, which checks
    /// the copresheaf). It is the same action, element for element, as
    /// `Ω(f)` computed for each `f`: `Ω` is a functor, so `Ω(s_1 ; … ;
    /// s_k)` is `Ω(s_1) ; … ; Ω(s_k)`.
    fn omega(&self, category: &Arc<ValidatedFinCat>) -> Result<CSet> {
        let sizes = self.on.iter().map(Sieves::count).collect();
        let generators = category.generating_set();
        let maps = generators
            .iter()
            .map(|&s| self.action(category, s))
            .collect();
        Ok(Arc::new(Copresheaf::extend(
            Arc::clone(category),
            sizes,
            generators,
            maps,
        )?))
    }
}

impl HasSubobjectClassifier for Copresheaves {
    /// The cosieves (see the module documentation).
    fn subobject_classifier(&self) -> Result<CSet> {
        Cosieves::new(self.category())?.omega(self.category())
    }
    /// The maximal cosieve at each object.
    fn truth_morphism(&self) -> Result<NaturalMap> {
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        let omega = cosieves.omega(category)?;
        let components = (0..category.object_count() as u32)
            .map(|c| vec![cosieves.maximal(c)])
            .collect();
        // Natural: `Ω(f)` of the maximal cosieve on `c` is maximal on `d`.
        Ok(NaturalMap::proven(
            self.terminal_object()?,
            omega,
            components,
        ))
    }
    /// `χ(x) = {f: c → d : X(f)(x) ∈ S(d)}`.
    fn classifying_morphism(&self, m: &NaturalMap) -> Result<NaturalMap> {
        let flags = cset_indicator(self, m)?;
        let x = self.range(m);
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        let omega = cosieves.omega(category)?;
        let components = (0..category.object_count() as u32)
            .map(|c| {
                let sieves = &cosieves.on[c as usize];
                let mut key = vec![0u64; sieves.words];
                (0..x.size(c))
                    .map(|y| {
                        key.fill(0);
                        for (i, &f) in category.leaving(c).iter().enumerate() {
                            let inside = flags[category.cod(f) as usize][x.map(f)[y] as usize];
                            key[i / 64] |= u64::from(inside) << (63 - i % 64);
                        }
                        sieves.number(&key)
                    })
                    .collect()
            })
            .collect();
        // Natural: for `g: c → c'`, `χ(X(g) x) = {f' : X(g ; f')(x) ∈ S} = Ω(g)(χ(x))`.
        Ok(NaturalMap::proven(x, omega, components))
    }
    /// The elements whose cosieve is maximal, the last in `Ω(c)`. The
    /// range of `chi` is compared with `Ω` without building `Ω` (see
    /// `Cosieves::is_omega`).
    fn subobject(&self, chi: &NaturalMap) -> Result<NaturalMap> {
        let range = self.range(chi);
        self.check(&range)?;
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        if !cosieves.is_omega(category, &range) {
            return Err(Error::NotADiagram);
        }
        let x = self.source(chi);
        let flags: Flags = chi
            .components()
            .iter()
            .enumerate()
            .map(|(c, images)| {
                let top = cosieves.maximal(c as u32);
                images.iter().map(|&k| k == top).collect()
            })
            .collect();
        // Closed: `Ω(f)` takes the maximal cosieve to the maximal one.
        sub_cset(&x, &flags)
    }
}
