//! The category of finite sets, skeletal: the object `n` is the set
//! `0..n`, a morphism `n → m` is a map given by its images. It has every
//! finite limit and colimit, images, lifts and colifts, exponentials and a
//! subobject classifier (it is a topos).
//!
//! **Numbering.** Constructions number their elements canonically, so the
//! results are equal (not just isomorphic) whichever way they are derived:
//! a product numbers tuples lexicographically (the first factor most
//! significant), so `(x_1, …, x_k) ↦ Σ x_i · Π_{j>i} n_j`; an equalizer, a
//! fiber product and a subobject keep their elements in increasing order of
//! the ambient code; a coequalizer and a pushout number classes by their
//! least element; a coproduct places its summands one after another.
//! In particular the fiber product computed directly equals the equalizer
//! of `π_i ; f_i` in the product, and the pushout equals the coequalizer of
//! `f_i ; ι_i` in the coproduct (the tests check both).
//!
//! **Costs.** Constructions take time linear in their input and output,
//! with these exceptions. A fiber product also fills arrays over `B`,
//! unless `B` is much larger than the maps (`dense`): then it, an image
//! factorization and a lift sort the values instead, which costs a
//! logarithmic factor but no memory proportional to `B`. Coequalizers and
//! pushouts use union–find (`Partition`). The universal morphisms into an
//! equalizer and a fiber product use binary search in the cone for a few
//! test elements, and otherwise a table built in one pass over the
//! diagram.
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::structure::{
    CartesianClosed, HasImages, HasLifts, HasSubobjectClassifier, ImageFactorization,
};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::iter::repeat_n;

/// Sets have at most this many elements, so that elements and the
/// end of a range of elements fit in `u32`.
const MAX_SIZE: usize = u32::MAX as usize;

/// A marker that is never an element: elements are below `MAX_SIZE`.
const NONE: u32 = u32::MAX;

/// The category of finite sets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FinSets;

/// A map `0..source → 0..range`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FinMap {
    source: usize,
    range: usize,
    images: Vec<u32>,
}

impl FinMap {
    /// Checks that there are `source` images, each below `range`.
    pub fn new(source: usize, range: usize, images: Vec<u32>) -> Result<Self> {
        size(source)?;
        size(range)?;
        if images.len() != source {
            return Err(Error::WrongLength {
                what: "images",
                expected: source,
                actual: images.len(),
            });
        }
        // One pass that vectorizes; the position is looked for only on failure.
        if images.iter().max().is_some_and(|&y| y as usize >= range) {
            let index = images
                .iter()
                .position(|&y| y as usize >= range)
                .expect("an image out of range");
            return Err(Error::OutOfRange {
                what: "image",
                index,
            });
        }
        Ok(Self {
            source,
            range,
            images,
        })
    }
    pub fn source(&self) -> usize {
        self.source
    }
    pub fn range(&self) -> usize {
        self.range
    }
    pub fn images(&self) -> &[u32] {
        &self.images
    }
    /// The image of `x` (`x < source`).
    pub fn apply(&self, x: u32) -> u32 {
        self.images[x as usize]
    }
    /// The images, by value.
    pub(crate) fn into_images(self) -> Vec<u32> {
        self.images
    }
    /// A map known to be well defined.
    pub(crate) fn raw(source: usize, range: usize, images: Vec<u32>) -> Self {
        debug_assert!(images.len() == source && images.iter().all(|&y| (y as usize) < range));
        Self {
            source,
            range,
            images,
        }
    }
}

// Sizes and their overflow checks.

fn size(n: usize) -> Result<usize> {
    if n > MAX_SIZE {
        Err(Error::TooLarge)
    } else {
        Ok(n)
    }
}
/// `Σ sizes`, or [`Error::TooLarge`].
fn sum_size(sizes: impl IntoIterator<Item = usize>) -> Result<usize> {
    sizes
        .into_iter()
        .try_fold(0usize, |acc, n| acc.checked_add(n))
        .filter(|&n| n <= MAX_SIZE)
        .ok_or(Error::TooLarge)
}
/// `Π sizes`, or [`Error::TooLarge`] if a factor or the product is too
/// large. An empty factor makes the product empty, however large the
/// others are (so the product is not refused for an overflow of the other
/// factors' product).
fn product_size(sizes: &[usize]) -> Result<usize> {
    for &n in sizes {
        size(n)?;
    }
    if sizes.contains(&0) {
        return Ok(0);
    }
    sizes
        .iter()
        .try_fold(1usize, |acc, &n| acc.checked_mul(n))
        .filter(|&n| n <= MAX_SIZE)
        .ok_or(Error::TooLarge)
}
/// `base^exponent`, or `None` if it overflows `usize`; in `O(log
/// exponent)`, without listing the factors (`0^0 = 1`).
fn checked_power(base: usize, exponent: usize) -> Option<usize> {
    match base {
        0 => Some(usize::from(exponent == 0)),
        1 => Some(1),
        _ => u32::try_from(exponent)
            .ok()
            .and_then(|e| base.checked_pow(e)),
    }
}
fn check_len(what: &'static str, expected: usize, actual: usize) -> Result<()> {
    if expected == actual {
        Ok(())
    } else {
        Err(Error::WrongLength {
            what,
            expected,
            actual,
        })
    }
}

/// The value of `end` shared by a non-empty family of maps
/// ([`Error::WrongLength`] for an empty family, `mismatch` if they differ).
fn shared<T: PartialEq>(
    maps: &[FinMap],
    what: &'static str,
    end: impl Fn(&FinMap) -> T,
    mismatch: Error,
) -> Result<T> {
    let first = maps.first().ok_or(Error::WrongLength {
        what,
        expected: 1,
        actual: 0,
    })?;
    let x = end(first);
    if maps.iter().any(|f| end(f) != x) {
        return Err(mismatch);
    }
    Ok(x)
}
/// The common source and range of a non-empty parallel family.
fn parallel(morphisms: &[FinMap]) -> Result<(usize, usize)> {
    shared(
        morphisms,
        "morphisms",
        |f| (f.source, f.range),
        Error::NotParallel,
    )
}
/// The common range of a non-empty cospan.
fn common_range(diagram: &[FinMap]) -> Result<usize> {
    shared(diagram, "diagram", |f| f.range, Error::NotADiagram)
}
/// The common source of a non-empty span.
fn common_source(diagram: &[FinMap]) -> Result<usize> {
    shared(diagram, "diagram", |f| f.source, Error::NotADiagram)
}

// Algorithmic helpers.

/// Whether arrays indexed by the elements of a set of `universe` elements
/// are cheap next to an input of `inputs` elements: then their time and
/// memory are `O(inputs)`. Otherwise (a few maps into a huge set) the
/// constructions sort the values instead, in `O(inputs · log inputs)`
/// and no memory proportional to the set.
fn dense(universe: usize, inputs: usize) -> bool {
    universe <= inputs.saturating_mul(8).saturating_add(1024)
}

/// Whether `lookups` binary searches, each in a sorted list of `len`
/// entries, cost more than building an index over `universe` elements and
/// then `lookups` direct lookups (a search takes `⌈log₂(len + 1)⌉` steps).
fn index_is_cheaper(lookups: usize, len: usize, universe: usize) -> bool {
    let steps = (usize::BITS - len.leading_zeros()) as usize;
    lookups.saturating_mul(steps) > universe.saturating_add(lookups)
}

/// The block length of the equalizer's filter: a block of flags and of
/// each map's images stays in the L1 cache.
const BLOCK: usize = 4096;

/// Collects, in increasing order, the elements of `0..n` that are kept,
/// without a branch per element (filtering random data is otherwise
/// branch-bound): each candidate is written after the kept ones, and the
/// length grows only if it is kept. The buffer is a zeroed allocation, so
/// its pages are touched only as far as it is written.
struct Kept {
    out: Vec<u32>,
    len: usize,
}
impl Kept {
    fn new(n: usize) -> Self {
        Self {
            out: vec![0; n],
            len: 0,
        }
    }
    /// Offers `x`, larger than the elements offered before (so `len ≤ x`).
    fn offer(&mut self, x: u32, keep: bool) {
        self.out[self.len] = x;
        self.len += usize::from(keep);
    }
    fn finish(mut self) -> Vec<u32> {
        self.out.truncate(self.len);
        self.out.shrink_to_fit();
        self.out
    }
}

/// Appends `outer` copies of the sequence in which each entry of `values`
/// is repeated `inner` times. The first copy is written out and then
/// doubled with `extend_from_within` (each doubling copies a whole number
/// of copies, so the result stays periodic).
fn push_pattern(out: &mut Vec<u32>, values: &[u32], inner: usize, outer: usize) {
    if outer == 0 {
        return;
    }
    let start = out.len();
    if inner == 1 {
        out.extend_from_slice(values);
    } else {
        for &v in values {
            out.extend(repeat_n(v, inner));
        }
    }
    let total = (out.len() - start) * outer;
    while out.len() - start < total {
        let have = out.len() - start;
        out.extend_from_within(start..start + have.min(total - have));
    }
}

/// The next tuple of `0..base` in lexicographic order (the last entry
/// fastest), or `false` after the last one (`base^len` tuples in all).
fn next_tuple(digits: &mut [u32], base: usize) -> bool {
    for d in digits.iter_mut().rev() {
        *d += 1;
        if (*d as usize) < base {
            return true;
        }
        *d = 0;
    }
    false
}

/// A set of elements of `0..n`, one bit each.
struct BitSet(Vec<u64>);
impl BitSet {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    /// Adds `x`; whether it was absent.
    fn insert(&mut self, x: u32) -> bool {
        let (word, bit) = (&mut self.0[x as usize / 64], 1u64 << (x % 64));
        let absent = *word & bit == 0;
        *word |= bit;
        absent
    }
    fn contains(&self, x: u32) -> bool {
        self.0[x as usize / 64] & (1u64 << (x % 64)) != 0
    }
    /// The number of elements in the words before each word.
    fn word_ranks(&self) -> Vec<u32> {
        let mut total = 0u32;
        self.0
            .iter()
            .map(|word| {
                let before = total;
                total += word.count_ones();
                before
            })
            .collect()
    }
    /// The number of elements below `x`, given [`BitSet::word_ranks`].
    fn rank(&self, word_ranks: &[u32], x: u32) -> u32 {
        let (word, bit) = (x as usize / 64, x % 64);
        word_ranks[word] + (self.0[word] & ((1u64 << bit) - 1)).count_ones()
    }
    /// The elements in increasing order.
    fn elements(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.0.iter().map(|w| w.count_ones() as usize).sum());
        for (w, &word) in self.0.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                out.push(w as u32 * 64 + bits.trailing_zeros());
                bits &= bits - 1;
            }
        }
        out
    }
}

/// Union–find on `0..n` that links the larger root under the smaller, with
/// path halving. So `parent[x] ≤ x` always (a link points to a smaller
/// root, and halving replaces a parent by an ancestor, smaller still),
/// and the root of a class is its least element.
///
/// Linking by index rather than by size costs a worse worst-case bound
/// (`O(m log_{1+m/n} n)` for `m` operations instead of `O(m α(n))`;
/// Tarjan and van Leeuwen), but numbering the classes by least element is
/// then a single increasing pass with no further array (see
/// [`Partition::classes`]), and the whole measured 1.6 to 3.5 times as
/// fast on random, path-shaped and binomial-tree-shaped inputs of 10^6
/// and 10^7 elements.
struct Partition {
    parent: Vec<u32>,
}
impl Partition {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n as u32).collect(),
        }
    }
    fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let up = self.parent[self.parent[x as usize] as usize];
            self.parent[x as usize] = up;
            x = up;
        }
        x
    }
    fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        match a.cmp(&b) {
            Ordering::Less => self.parent[b as usize] = a,
            Ordering::Greater => self.parent[a as usize] = b,
            Ordering::Equal => {}
        }
    }
    /// The class of each element, the classes numbered by their least
    /// element, and the number of classes. In increasing order, `x` is the
    /// least element of its class iff it is a root, and otherwise its class
    /// is that of `parent[x] < x`, already numbered; so the classes
    /// overwrite the parents in place.
    fn classes(self) -> (Vec<u32>, usize) {
        let mut class = self.parent;
        let mut count = 0u32;
        for x in 0..class.len() {
            let p = class[x] as usize;
            class[x] = if p == x {
                count += 1;
                count - 1
            } else {
                class[p]
            };
        }
        (class, count as usize)
    }
}

/// The map `u: Q → T` out of a quotient `Q` with `q_i ; u = tau_i` for
/// each pair `(q_i, tau_i)` of a projection onto `Q` and a test map:
/// [`Error::NotACone`] unless every `tau_i` is constant on the classes, and
/// `NotWellDefined(what)` if the projections miss a class. Shared by
/// coequalizers and pushouts.
fn factor_through_quotient(
    q: usize,
    pairs: &[(&FinMap, &FinMap)],
    what: &'static str,
) -> Result<Vec<u32>> {
    let mut images = vec![NONE; q];
    for (projection, tau) in pairs {
        for (&class, &t) in projection.images.iter().zip(&tau.images) {
            let slot = &mut images[class as usize];
            if *slot == NONE {
                *slot = t;
            } else if *slot != t {
                return Err(Error::NotACone);
            }
        }
    }
    if images.contains(&NONE) {
        return Err(Error::NotWellDefined(what));
    }
    Ok(images)
}

/// The values over which a fiber product `f_1, …, f_k: A_i → B` has
/// tuples, each given a slot `0..len()`: every value of `B` when `B` is
/// not much larger than the maps, and otherwise only the values of `f_1`
/// (any tuple lies over one), found by binary search.
enum Slots {
    Dense(usize),
    /// The distinct values of `f_1`, increasing.
    Sparse(Vec<u32>),
}
impl Slots {
    fn new(b: usize, diagram: &[FinMap]) -> Self {
        let inputs = diagram
            .iter()
            .fold(0usize, |acc, f| acc.saturating_add(f.source));
        if dense(b, inputs) {
            return Self::Dense(b);
        }
        let mut values = diagram[0].images.clone();
        values.sort_unstable();
        values.dedup();
        Self::Sparse(values)
    }
    fn len(&self) -> usize {
        match self {
            Self::Dense(b) => *b,
            Self::Sparse(values) => values.len(),
        }
    }
    /// The slot of the value of each element of `f` ([`NONE`] for a value
    /// without one).
    fn of<'a>(&self, f: &'a FinMap) -> Cow<'a, [u32]> {
        match self {
            Self::Dense(_) => Cow::Borrowed(&f.images),
            Self::Sparse(values) => Cow::Owned(
                f.images
                    .iter()
                    .map(|y| values.binary_search(y).map_or(NONE, |s| s as u32))
                    .collect(),
            ),
        }
    }
}

/// The elements of `0..slots.len()` grouped by slot (a stable counting
/// sort): those with slot `s` are `items[start[s]..start[s + 1]]`, in
/// increasing order. Elements without a slot are left out.
fn group_by_slot(slots: &[u32], m: usize) -> (Vec<u32>, Vec<u32>) {
    let mut start = vec![0u32; m + 1];
    for &s in slots.iter().filter(|&&s| s != NONE) {
        start[s as usize + 1] += 1;
    }
    for s in 0..m {
        start[s + 1] += start[s];
    }
    let mut next = start.clone();
    let mut items = vec![0u32; start[m] as usize];
    for (x, &s) in slots.iter().enumerate() {
        if s != NONE {
            items[next[s as usize] as usize] = x as u32;
            next[s as usize] += 1;
        }
    }
    (start, items)
}

/// For each element, its position among the elements with the same slot
/// (in increasing order); and the number of elements in each slot.
fn rank_by_slot(slots: &[u32], m: usize) -> (Vec<u32>, Vec<u32>) {
    let mut count = vec![0u32; m];
    let rank = slots
        .iter()
        .map(|&s| {
            if s == NONE {
                return NONE;
            }
            let c = &mut count[s as usize];
            *c += 1;
            *c - 1
        })
        .collect();
    (rank, count)
}

/// For each slot `s`, the number `Π_i len(i, s)` of tuples over an element
/// of `A_1` in that slot, where `len(i, s)` is the number of elements of
/// `A_{i+2}` in slot `s`. It saturates at `u64::MAX`, which keeps every
/// comparison with [`MAX_SIZE`] right: a saturated value is above it, and
/// an empty fiber still gives 0.
fn tuples_per_slot(m: usize, maps: usize, len: impl Fn(usize, usize) -> u32) -> Vec<u64> {
    (0..m)
        .map(|s| (0..maps).fold(1u64, |acc, i| acc.saturating_mul(u64::from(len(i, s)))))
        .collect()
}

impl Category for FinSets {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range
    }
    fn identity_morphism(&self, &a: &usize) -> FinMap {
        FinMap::raw(a, a, (0..a as u32).collect())
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        Ok(FinMap::raw(
            f.source,
            g.range,
            f.images.iter().map(|&x| g.images[x as usize]).collect(),
        ))
    }
    fn is_equal_for_morphisms(&self, f: &FinMap, g: &FinMap) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, &a: &usize) -> bool {
        a <= MAX_SIZE
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        f.source <= MAX_SIZE
            && f.range <= MAX_SIZE
            && f.images.len() == f.source
            && f.images
                .iter()
                .max()
                .is_none_or(|&y| (y as usize) < f.range)
    }
}

impl FiniteHomSets for FinSets {
    /// The `b^a` maps `a → b`, in lexicographic order of their images. The
    /// count is `b^a` by fast exponentiation (`O(log a)` even when `b ≤ 1`).
    fn morphisms(&self, &a: &usize, &b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        size(a)?;
        size(b)?;
        let count = match checked_power(b, a) {
            Some(0) => return Ok(Vec::new()),
            Some(count) if count <= limit => count,
            _ => return Err(Error::LimitExceeded { limit }),
        };
        // `count ≥ 1` tuples: each is copied but the last, which is moved.
        let mut out = Vec::with_capacity(count);
        let mut images = vec![0u32; a];
        for _ in 1..count {
            out.push(FinMap::raw(a, b, images.clone()));
            let advanced = next_tuple(&mut images, b);
            debug_assert!(advanced);
        }
        out.push(FinMap::raw(a, b, images));
        Ok(out)
    }
}

impl HasTerminalObject for FinSets {
    fn terminal_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn universal_morphism_into_terminal_object(
        &self,
        &terminal: &usize,
        &a: &usize,
    ) -> Result<FinMap> {
        if terminal != 1 {
            return Err(Error::NotWellDefined("terminal object"));
        }
        Ok(FinMap::raw(size(a)?, 1, vec![0; a]))
    }
}
impl HasInitialObject for FinSets {
    fn initial_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_from_initial_object(
        &self,
        &initial: &usize,
        &a: &usize,
    ) -> Result<FinMap> {
        if initial != 0 {
            return Err(Error::NotWellDefined("initial object"));
        }
        Ok(FinMap::raw(0, size(a)?, Vec::new()))
    }
}

impl HasDirectProducts for FinSets {
    /// The projection `π_i` takes the tuple numbered `x` to `(x / s_i) mod
    /// n_i` with `s_i = Π_{j>i} n_j`: each value of `0..n_i` repeated `s_i`
    /// times, that period repeated `Π_{j<i} n_j` times. It is written so,
    /// without a division per element.
    fn direct_product(&self, factors: &[usize]) -> Result<ConeOf<Self>> {
        let n = product_size(factors)?;
        let legs = if n == 0 {
            factors
                .iter()
                .map(|&m| FinMap::raw(0, m, Vec::new()))
                .collect()
        } else {
            // `n > 0`, so no factor is empty and the divisions are exact.
            let (mut inner, mut outer) = (n, 1);
            factors
                .iter()
                .map(|&m| {
                    inner /= m;
                    let values: Vec<u32> = (0..m as u32).collect();
                    let mut images = Vec::with_capacity(n);
                    push_pattern(&mut images, &values, inner, outer);
                    outer *= m;
                    FinMap::raw(n, m, images)
                })
                .collect()
        };
        Ok(Cone { vertex: n, legs })
    }
    /// `u(x) = Σ_i tau_i(x) · Π_{j>i} n_j`, by Horner's rule one factor at a
    /// time (`u ← u · n_i + tau_i`). Every partial value is the number of a
    /// tuple of the first factors, below `Π_{j≤i} n_j ≤ |Π| ≤ u32::MAX`, so
    /// the arithmetic fits in `u32`.
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        &test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", product.legs.len(), tau.len())?;
        let factors: Vec<usize> = product.legs.iter().map(|p| p.range).collect();
        if product_size(&factors)? != product.vertex {
            return Err(Error::NotWellDefined("product cone"));
        }
        if tau
            .iter()
            .zip(&factors)
            .any(|(t, &m)| t.source != test || t.range != m)
        {
            return Err(Error::NotACone);
        }
        let mut images = vec![0u32; size(test)?];
        for (t, &m) in tau.iter().zip(&factors) {
            for (u, &x) in images.iter_mut().zip(&t.images) {
                *u = *u * m as u32 + x;
            }
        }
        Ok(FinMap::raw(test, product.vertex, images))
    }
}

impl HasCoproducts for FinSets {
    fn coproduct(&self, cofactors: &[usize]) -> Result<ConeOf<Self>> {
        let n = sum_size(cofactors.iter().copied())?;
        let mut offset = 0u32;
        let legs = cofactors
            .iter()
            .map(|&m| {
                let leg = FinMap::raw(m, n, (offset..offset + m as u32).collect());
                offset += m as u32;
                leg
            })
            .collect();
        Ok(Cone { vertex: n, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        &test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        check_len("test morphisms", coproduct.legs.len(), tau.len())?;
        if tau
            .iter()
            .zip(&coproduct.legs)
            .any(|(t, i)| t.source != i.source || t.range != test)
        {
            return Err(Error::NotACone);
        }
        let total = sum_size(tau.iter().map(|t| t.source))?;
        check_len("coproduct", coproduct.vertex, total)?;
        let mut images = Vec::with_capacity(total);
        for t in tau {
            images.extend_from_slice(&t.images);
        }
        Ok(FinMap::raw(coproduct.vertex, test, images))
    }
}

impl HasEqualizers for FinSets {
    /// The elements where every map agrees with the first, in increasing
    /// order. `A` is taken in blocks; in each, a flag per element is and-ed
    /// with `f(x) = f_1(x)` for each map `f` in turn (a pass that
    /// vectorizes), until no flag is left; then the flagged elements are
    /// kept.
    fn equalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        let (a, _) = parallel(morphisms)?;
        let (first, rest) = morphisms.split_first().expect("non-empty");
        let mut embedding = Kept::new(a);
        let mut keep = [false; BLOCK];
        for (block, base) in first.images.chunks(BLOCK).enumerate() {
            let start = block * BLOCK;
            let keep = &mut keep[..base.len()];
            keep.fill(true);
            for f in rest {
                let mut any = false;
                for ((k, &y), &z) in keep.iter_mut().zip(&f.images[start..]).zip(base) {
                    *k &= y == z;
                    any |= *k;
                }
                if !any {
                    break;
                }
            }
            for (i, &k) in keep.iter().enumerate() {
                embedding.offer((start + i) as u32, k);
            }
        }
        let embedding = embedding.finish();
        let e = embedding.len();
        Ok(Cone {
            vertex: e,
            legs: vec![FinMap::raw(e, a, embedding)],
        })
    }
    /// The preimage of each `tau(x)` under the embedding, which is
    /// increasing (as `equalizer` lists it): by binary search for a few test
    /// elements, and otherwise as the number of elements of the equalizer
    /// below `tau(x)`, a rank in a bit set over `A` (built in `O(|E| +
    /// |A| / 64)`, and small enough to stay in cache). An element outside
    /// the equalizer means that `tau` does not equalize.
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[FinMap],
        equalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (a, _) = parallel(morphisms)?;
        let embedding = equalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("equalizer cone"))?;
        if tau.range != a || embedding.range != a {
            return Err(Error::NotACone);
        }
        if embedding.source != equalizer.vertex {
            return Err(Error::NotWellDefined("equalizer cone"));
        }
        let e = &embedding.images;
        // The lookups below need the embedding of the computed equalizer:
        // its elements in increasing order.
        if !e.windows(2).all(|w| w[0] < w[1]) {
            return Err(Error::NotWellDefined(
                "equalizer cone (not the increasing embedding)",
            ));
        }
        let images = if index_is_cheaper(tau.source, e.len(), e.len() + a / 64) {
            let mut members = BitSet::new(a);
            for &x in e {
                members.insert(x);
            }
            let below = members.word_ranks();
            tau.images
                .iter()
                .map(|&x| {
                    if members.contains(x) {
                        Ok(members.rank(&below, x))
                    } else {
                        Err(Error::NotACone)
                    }
                })
                .collect::<Result<Vec<_>>>()?
        } else {
            tau.images
                .iter()
                .map(|x| {
                    e.binary_search(x)
                        .map(|j| j as u32)
                        .map_err(|_| Error::NotACone)
                })
                .collect::<Result<Vec<_>>>()?
        };
        Ok(FinMap::raw(tau.source, equalizer.vertex, images))
    }
}

impl HasCoequalizers for FinSets {
    /// The classes of `B` under `f_1(x) ~ f_i(x)`, by union–find, numbered
    /// by least element.
    fn coequalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        let (_, b) = parallel(morphisms)?;
        let (first, rest) = morphisms.split_first().expect("non-empty");
        let mut partition = Partition::new(b);
        for f in rest {
            for (&y, &z) in first.images.iter().zip(&f.images) {
                partition.union(y, z);
            }
        }
        let (class, q) = partition.classes();
        Ok(Cone {
            vertex: q,
            legs: vec![FinMap::raw(b, q, class)],
        })
    }
    /// `tau` must be constant on each class; its value there is the
    /// universal morphism.
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[FinMap],
        coequalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let (_, b) = parallel(morphisms)?;
        let projection = coequalizer
            .legs
            .first()
            .ok_or(Error::NotWellDefined("coequalizer cone"))?;
        if tau.source != b || projection.source != b {
            return Err(Error::NotACone);
        }
        if projection.range != coequalizer.vertex {
            return Err(Error::NotWellDefined("coequalizer cone"));
        }
        let images =
            factor_through_quotient(coequalizer.vertex, &[(projection, tau)], "coequalizer cone")?;
        Ok(FinMap::raw(coequalizer.vertex, tau.range, images))
    }
}

impl HasFiberProducts for FinSets {
    /// The tuples `(x_1, …, x_k)` with `f_1(x_1) = … = f_k(x_k)`, in
    /// lexicographic order. The preimages of each value under `f_2, …, f_k`
    /// are grouped (increasing) by a counting sort, and the size of the
    /// result is computed before anything is listed, so a result that is
    /// too large is refused in linear time. Then, for each `x_1` in turn,
    /// the tuples over it are the product `L_2 × … × L_k` of the preimages
    /// of `f_1(x_1)`, in lexicographic order: leg `i` repeats each entry of
    /// `L_i` `Π_{j>i} |L_j|` times and that period `Π_{j<i} |L_j|` times.
    /// Cost `O(Σ |A_i| + k |B| + k |P|)`, or with `|B|` replaced by `|A_1|
    /// log |A_1|` when `B` is much larger than the maps.
    fn fiber_product(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        let b = common_range(diagram)?;
        let (first, rest) = diagram.split_first().expect("non-empty");
        let slots = Slots::new(b, diagram);
        let m = slots.len();
        let first_slots = slots.of(first);
        let groups: Vec<(Vec<u32>, Vec<u32>)> = rest
            .iter()
            .map(|f| group_by_slot(&slots.of(f), m))
            .collect();
        let per_slot = tuples_per_slot(m, groups.len(), |i, s| groups[i].0[s + 1] - groups[i].0[s]);
        let p = first_slots
            .iter()
            .try_fold(0u64, |acc, &s| {
                Some(acc.saturating_add(per_slot[s as usize])).filter(|&p| p <= MAX_SIZE as u64)
            })
            .ok_or(Error::TooLarge)? as usize;
        let mut legs: Vec<Vec<u32>> = (0..diagram.len()).map(|_| Vec::with_capacity(p)).collect();
        let (first_leg, other_legs) = legs.split_first_mut().expect("non-empty");
        for (x, &s) in first_slots.iter().enumerate() {
            let s = s as usize;
            // At most `p`, so it fits.
            let block = per_slot[s] as usize;
            if block == 0 {
                continue;
            }
            first_leg.extend(repeat_n(x as u32, block));
            let (mut inner, mut outer) = (block, 1);
            for ((start, items), leg) in groups.iter().zip(other_legs.iter_mut()) {
                let fiber = &items[start[s] as usize..start[s + 1] as usize];
                inner /= fiber.len();
                push_pattern(leg, fiber, inner, outer);
                outer *= fiber.len();
            }
        }
        let legs = legs
            .into_iter()
            .zip(diagram)
            .map(|(images, f)| FinMap::raw(p, f.source, images))
            .collect();
        Ok(Cone { vertex: p, legs })
    }
    /// The position of each tuple `(tau_1(x), …, tau_k(x))` in the
    /// lexicographic order. For a few test elements, a binary search in the
    /// cone. Otherwise from the diagram: the tuples over `x_1` start at
    /// `offset(x_1) = Σ_{x' < x_1} |L_2(x')| ⋯ |L_k(x')|`, and among them
    /// the tuple has the mixed-radix number of the ranks of `x_2, …, x_k`
    /// in `L_2, …, L_k` (the order in which `fiber_product` lists them).
    /// Either way a tuple that is not over one value of `B` means that the
    /// test morphisms do not commute.
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[FinMap],
        fiber_product: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        let b = common_range(diagram)?;
        let k = diagram.len();
        check_len("test morphisms", k, tau.len())?;
        check_len("fiber product legs", k, fiber_product.legs.len())?;
        let test = tau[0].source;
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.source != test || t.range != f.source)
        {
            return Err(Error::NotACone);
        }
        let p = fiber_product.vertex;
        let legs = &fiber_product.legs;
        if legs
            .iter()
            .zip(diagram)
            .any(|(l, f)| l.source != p || l.range != f.source)
        {
            return Err(Error::NotWellDefined("fiber product cone"));
        }
        // The table reads the diagram and fills arrays over the slots
        // (`Slots`): about `k` steps per value of `B` when it is dense, and
        // a sort, about `log₂` of the input per element, otherwise.
        let inputs = diagram
            .iter()
            .fold(0usize, |acc, f| acc.saturating_add(f.source));
        let index_cost = if dense(b, inputs) {
            inputs.saturating_add(k.saturating_mul(b))
        } else {
            inputs.saturating_mul((usize::BITS - inputs.leading_zeros()) as usize)
        };
        let images = if index_is_cheaper(test.saturating_mul(k), p, index_cost) {
            let images = fiber_product_positions(diagram, p, tau, b)?;
            debug_assert!(images.iter().enumerate().all(|(x, &u)| {
                legs.iter()
                    .zip(tau)
                    .all(|(l, t)| l.images[u as usize] == t.images[x])
            }));
            images
        } else {
            (0..test)
                .map(|x| {
                    let compare = |mid: usize| {
                        legs.iter()
                            .zip(tau)
                            .map(|(l, t)| l.images[mid].cmp(&t.images[x]))
                            .find(|o| o.is_ne())
                            .unwrap_or(Ordering::Equal)
                    };
                    let (mut lo, mut hi) = (0usize, p);
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        match compare(mid) {
                            Ordering::Less => lo = mid + 1,
                            Ordering::Greater => hi = mid,
                            Ordering::Equal => return Ok(mid as u32),
                        }
                    }
                    Err(Error::NotACone)
                })
                .collect::<Result<Vec<_>>>()?
        };
        Ok(FinMap::raw(test, p, images))
    }
}

/// The positions of the tuples `(tau_1(x), …, tau_k(x))` in the fiber
/// product of `diagram` (of `p` elements), computed from the diagram (see
/// `universal_morphism_into_fiber_product`); [`Error::NotACone`] for a
/// tuple that is not over one value, and `NotWellDefined` if the diagram
/// does not have `p` tuples.
fn fiber_product_positions(
    diagram: &[FinMap],
    p: usize,
    tau: &[FinMap],
    b: usize,
) -> Result<Vec<u32>> {
    let (first, rest) = diagram.split_first().expect("non-empty");
    let slots = Slots::new(b, diagram);
    let m = slots.len();
    let first_slots = slots.of(first);
    let ranks: Vec<(Vec<u32>, Vec<u32>)> =
        rest.iter().map(|f| rank_by_slot(&slots.of(f), m)).collect();
    let per_slot = tuples_per_slot(m, ranks.len(), |i, s| ranks[i].1[s]);
    // offset[x] = the number of tuples whose first entry is below x.
    let mut offset = Vec::with_capacity(first.source + 1);
    let mut total = 0u64;
    for &s in first_slots.iter() {
        offset.push(total);
        total = total.saturating_add(per_slot[s as usize]);
    }
    if total != p as u64 {
        return Err(Error::NotWellDefined("fiber product cone"));
    }
    let (tau_first, tau_rest) = tau.split_first().expect("non-empty");
    (0..tau_first.source)
        .map(|x| {
            let x1 = tau_first.images[x] as usize;
            let (y, s) = (first.images[x1], first_slots[x1] as usize);
            let mut within = 0u64;
            for ((t, f), (rank, count)) in tau_rest.iter().zip(rest).zip(&ranks) {
                let xi = t.images[x] as usize;
                if f.images[xi] != y {
                    return Err(Error::NotACone);
                }
                within = within * u64::from(count[s]) + u64::from(rank[xi]);
            }
            // Below `offset[x1] + per_slot[s] ≤ p ≤ u32::MAX`.
            Ok((offset[x1] + within) as u32)
        })
        .collect()
}

impl HasPushouts for FinSets {
    /// The disjoint union of the `B_i` modulo `f_1(a) ~ f_i(a)`, by
    /// union–find, classes numbered by their least element in the union.
    fn pushout(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        common_source(diagram)?;
        let total = sum_size(diagram.iter().map(|f| f.range))?;
        let offsets: Vec<u32> = diagram
            .iter()
            .scan(0u32, |offset, f| {
                let o = *offset;
                *offset += f.range as u32;
                Some(o)
            })
            .collect();
        let (first, rest) = diagram.split_first().expect("non-empty");
        let mut partition = Partition::new(total);
        for (f, &o) in rest.iter().zip(&offsets[1..]) {
            for (&y, &z) in first.images.iter().zip(&f.images) {
                partition.union(y, o + z);
            }
        }
        let (class, q) = partition.classes();
        let legs = diagram
            .iter()
            .zip(&offsets)
            .map(|(f, &o)| {
                let o = o as usize;
                FinMap::raw(f.range, q, class[o..o + f.range].to_vec())
            })
            .collect();
        Ok(Cone { vertex: q, legs })
    }
    /// Each `tau_i` must be constant on the classes; that value is the
    /// universal morphism.
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[FinMap],
        pushout: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        common_source(diagram)?;
        check_len("test morphisms", diagram.len(), tau.len())?;
        check_len("pushout legs", diagram.len(), pushout.legs.len())?;
        let test = tau[0].range;
        if tau
            .iter()
            .zip(diagram)
            .any(|(t, f)| t.range != test || t.source != f.range)
        {
            return Err(Error::NotACone);
        }
        if pushout
            .legs
            .iter()
            .zip(diagram)
            .any(|(l, f)| l.source != f.range || l.range != pushout.vertex)
        {
            return Err(Error::NotWellDefined("pushout cone"));
        }
        let pairs: Vec<(&FinMap, &FinMap)> = pushout.legs.iter().zip(tau).collect();
        let images = factor_through_quotient(pushout.vertex, &pairs, "pushout cone")?;
        Ok(FinMap::raw(pushout.vertex, test, images))
    }
}

impl IsomorphismTests for FinSets {
    /// No two elements share an image: false at once if `|A| > |B|`
    /// (pigeonhole), else one bit per element of `B`, or a sorted copy of
    /// the images when `B` is much larger.
    fn is_monomorphism(&self, f: &FinMap) -> Result<bool> {
        if f.source > f.range {
            return Ok(false);
        }
        if dense(f.range, f.source) {
            let mut hit = BitSet::new(f.range);
            return Ok(f.images.iter().all(|&y| hit.insert(y)));
        }
        let mut sorted = f.images.clone();
        sorted.sort_unstable();
        Ok(sorted.windows(2).all(|w| w[0] != w[1]))
    }
    /// Every element of `B` is hit: false at once if `|A| < |B|`
    /// (pigeonhole), else the distinct images are counted, stopping when
    /// all of `B` is hit.
    fn is_epimorphism(&self, f: &FinMap) -> Result<bool> {
        if f.source < f.range {
            return Ok(false);
        }
        let mut hit = BitSet::new(f.range);
        let mut missing = f.range;
        for &y in &f.images {
            if missing == 0 {
                break;
            }
            missing -= usize::from(hit.insert(y));
        }
        Ok(missing == 0)
    }
    fn is_isomorphism(&self, f: &FinMap) -> Result<bool> {
        Ok(f.source == f.range && self.is_monomorphism(f)?)
    }
    /// In one pass: an endomap of a finite set is invertible iff no two
    /// elements share an image.
    fn inverse(&self, f: &FinMap) -> Result<FinMap> {
        if f.source != f.range {
            return Err(Error::NotInvertible);
        }
        let mut images = vec![NONE; f.source];
        for (x, &y) in f.images.iter().enumerate() {
            let slot = &mut images[y as usize];
            if *slot != NONE {
                return Err(Error::NotInvertible);
            }
            *slot = x as u32;
        }
        Ok(FinMap::raw(f.range, f.source, images))
    }
}

impl HasImages for FinSets {
    /// The image as the set of values in increasing order, and each value
    /// sent to its position there, which is the number of values below it.
    /// The values are marked in a bit set over `B` (1 bit per element, so
    /// it stays in cache where an array of positions would not), and a
    /// position is a popcount after a count per 64-bit word; or, when `B` is
    /// much larger than `A`, the values are sorted.
    fn image_factorization(&self, f: &FinMap) -> Result<ImageFactorization<usize, FinMap>> {
        let (embedding, coastriction) = if dense(f.range, f.source) {
            let mut values = BitSet::new(f.range);
            for &y in &f.images {
                values.insert(y);
            }
            let below = values.word_ranks();
            let coastriction = f.images.iter().map(|&y| values.rank(&below, y)).collect();
            (values.elements(), coastriction)
        } else {
            let mut embedding = f.images.clone();
            embedding.sort_unstable();
            embedding.dedup();
            let coastriction = f
                .images
                .iter()
                .map(|y| embedding.binary_search(y).expect("a value") as u32)
                .collect();
            (embedding, coastriction)
        };
        let image = embedding.len();
        Ok(ImageFactorization {
            image,
            coastriction: FinMap::raw(f.source, image, coastriction),
            embedding: FinMap::raw(image, f.range, embedding),
        })
    }
}

impl HasLifts for FinSets {
    /// Exists iff the image of `alpha` lies in that of `beta`; each `x` goes
    /// to the least preimage of `alpha(x)`, tabulated on `C`, or found in
    /// the pairs `(beta(x'), x')` sorted when `C` is much larger.
    fn lift(&self, alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.range != beta.range {
            return Err(Error::NotADiagram);
        }
        let images: Option<Vec<u32>> =
            if dense(beta.range, alpha.source.saturating_add(beta.source)) {
                let mut least = vec![NONE; beta.range];
                for (x, &y) in beta.images.iter().enumerate().rev() {
                    least[y as usize] = x as u32;
                }
                alpha
                    .images
                    .iter()
                    .map(|&y| Some(least[y as usize]).filter(|&x| x != NONE))
                    .collect()
            } else {
                let mut pairs: Vec<u64> = beta
                    .images
                    .iter()
                    .enumerate()
                    .map(|(x, &y)| (u64::from(y) << 32) | x as u64)
                    .collect();
                pairs.sort_unstable();
                alpha
                    .images
                    .iter()
                    .map(|&y| {
                        let i = pairs.partition_point(|&pair| pair >> 32 < u64::from(y));
                        pairs
                            .get(i)
                            .filter(|&&pair| pair >> 32 == u64::from(y))
                            .map(|&pair| pair as u32)
                    })
                    .collect()
            };
        Ok(images.map(|images| FinMap::raw(alpha.source, beta.source, images)))
    }
    /// Exists iff `beta(x) = beta(x')` implies `alpha(x) = alpha(x')`, and
    /// `C` is non-empty when `beta` misses an element; elements outside the
    /// image of `beta` go to `0`.
    fn colift(&self, alpha: &FinMap, beta: &FinMap) -> Result<Option<FinMap>> {
        if alpha.source != beta.source {
            return Err(Error::NotADiagram);
        }
        let mut images = vec![NONE; beta.range];
        for (&y, &z) in beta.images.iter().zip(&alpha.images) {
            let slot = &mut images[y as usize];
            if *slot == NONE {
                *slot = z;
            } else if *slot != z {
                return Ok(None);
            }
        }
        if images.contains(&NONE) {
            if alpha.range == 0 {
                return Ok(None);
            }
            for slot in &mut images {
                if *slot == NONE {
                    *slot = 0;
                }
            }
        }
        Ok(Some(FinMap::raw(beta.range, alpha.range, images)))
    }
}

impl CartesianClosed for FinSets {
    /// `B^A`, the maps `A → B` numbered as `A`-tuples of `B` (the product
    /// of `A` copies of `B`): `φ ↦ Σ_i φ(i) · |B|^{|A|-1-i}`.
    fn exponential(&self, &a: &usize, &b: &usize) -> Result<usize> {
        size(a)?;
        size(b)?;
        checked_power(b, a)
            .filter(|&n| n <= MAX_SIZE)
            .ok_or(Error::TooLarge)
    }
    /// `ev(φ, i) = φ(i)`, where `(φ, i)` is element `φ · |A| + i` of the
    /// product `B^A × A`: so the images are the `A`-tuples of `B` in
    /// lexicographic order, one after another, listed without a division.
    fn evaluation(&self, &a: &usize, &b: &usize) -> Result<FinMap> {
        let e = self.exponential(&a, &b)?;
        let n = product_size(&[e, a])?;
        let mut images = Vec::with_capacity(n);
        if n > 0 {
            let mut phi = vec![0u32; a];
            loop {
                images.extend_from_slice(&phi);
                if !next_tuple(&mut phi, b) {
                    break;
                }
            }
        }
        Ok(FinMap::raw(n, b, images))
    }
    /// `λf(ξ) = Σ_i f(ξ, i) · |B|^{|A|-1-i}`, by Horner's rule on the
    /// images `f(ξ, 0), …, f(ξ, |A| - 1)`, which are consecutive.
    ///
    /// `product` may be any product cone of `[X, A]`, not only the computed
    /// one: the element over `(ξ, i)` is the one its legs send to `ξ` and
    /// `i`. When the legs are the computed projections (`v ↦ (v / |A|, v mod
    /// |A|)`), that element is `ξ · |A| + i` and `f` is read as it stands;
    /// otherwise `f` is first renumbered along the legs. A cone whose legs
    /// do not pair its vertex bijectively with `X × A` is not a product, and
    /// gives [`Error::NotWellDefined`] (the transpose along it is not
    /// defined: `(λf × id_A) ; ev` is computed on the product).
    fn cartesian_lambda(&self, product: &ConeOf<Self>, &b: &usize, f: &FinMap) -> Result<FinMap> {
        check_len("factors", 2, product.legs.len())?;
        let (p, q) = (&product.legs[0], &product.legs[1]);
        let (x, a) = (p.range, q.range);
        let xa = product_size(&[x, a])?;
        if product.vertex != xa || p.source != xa || q.source != xa {
            return Err(Error::NotWellDefined("product cone"));
        }
        if f.source != xa || f.range != b {
            return Err(Error::NotADiagram);
        }
        let e = self.exponential(&a, &b)?;
        if a == 0 {
            // `B^0 = 1`.
            return Ok(FinMap::raw(x, e, vec![0; x]));
        }
        let horner = |phi: &[u32]| phi.iter().fold(0usize, |acc, &d| acc * b + d as usize) as u32;
        // The legs are the computed ones iff `p(v) · |A| + q(v) = v` for
        // every `v`: as `q(v) < |A|`, that says `(p(v), q(v)) = (v / |A|, v
        // mod |A|)`. Every term is below `|X × A| ≤ u32::MAX`. (A fold, not
        // a search that stops early, so that it vectorizes.)
        let width = a as u32;
        let computed = p
            .images
            .iter()
            .zip(&q.images)
            .zip(0u32..)
            .fold(true, |ok, ((&i, &j), v)| ok & (i * width + j == v));
        let images = if computed {
            f.images.chunks_exact(a).map(horner).collect()
        } else {
            // Another product cone: `values[ξ · |A| + i] = f(v)` for the `v`
            // over `(ξ, i)`. The legs are injective into `X × A`, which has
            // `|vertex|` elements, so they are bijective.
            let mut seen = vec![false; xa];
            let mut values = vec![0u32; xa];
            for (v, (&i, &j)) in p.images.iter().zip(&q.images).enumerate() {
                let t = i as usize * a + j as usize;
                if std::mem::replace(&mut seen[t], true) {
                    return Err(Error::NotWellDefined("product cone"));
                }
                values[t] = f.images[v];
            }
            values.chunks_exact(a).map(horner).collect()
        };
        Ok(FinMap::raw(x, e, images))
    }
    /// `g ↦ (ξ, i) ↦ digit i of g(ξ)` in base `|B|` (most significant
    /// first), the inverse of [`CartesianClosed::cartesian_lambda`], in
    /// `O(|X| · |A|)` instead of the size of `B^A × A`.
    fn cartesian_lambda_elimination(&self, &a: &usize, &b: &usize, g: &FinMap) -> Result<FinMap> {
        let e = self.exponential(&a, &b)?;
        if g.range != e {
            return Err(Error::NotADiagram);
        }
        let n = product_size(&[g.source, a])?;
        let mut images = vec![0u32; n];
        if a > 0 {
            for (phi, &code) in images.chunks_exact_mut(a).zip(&g.images) {
                let mut code = code as usize;
                for d in phi.iter_mut().rev() {
                    *d = (code % b) as u32;
                    code /= b;
                }
            }
        }
        Ok(FinMap::raw(n, b, images))
    }
    /// `φ ↦ alpha ; φ ; beta` on the codes directly. The image of `φ` is
    /// the `|A'|`-tuple `(beta(φ(alpha(i))))_i` of `B'`, whose code is
    /// `Σ_i beta(φ(alpha(i))) · |B'|^{|A'|-1-i} = Σ_j beta(φ(j)) · w_j` with
    /// `w_j = Σ_{i : alpha(i) = j} |B'|^{|A'|-1-i}`: a sum of one term per
    /// digit `φ(j)`. So the codes of all `φ`, in the order of their codes
    /// (`φ(0)` most significant), are built digit by digit: after the
    /// digits `0..j`, the list holds the partial sums of the tuples of
    /// those digits in order, and each entry `x` becomes the `|B|` entries
    /// `x + beta(v) · w_j` for `v = 0, 1, …` (in place, from the back).
    /// That is `O(|B^A|)` additions, against `O(|B^A| · |A'|)` for Horner's
    /// rule on each image tuple; every partial sum is at most a code, below
    /// `|B'^{A'}| ≤ u32::MAX`. This needs only `B^A` and `B'^{A'}` to fit,
    /// not `B^A × A'`.
    fn exponential_on_morphisms(&self, alpha: &FinMap, beta: &FinMap) -> Result<FinMap> {
        let (a, b, b_prime) = (alpha.range, beta.source, beta.range);
        let from = self.exponential(&a, &b)?;
        let to = self.exponential(&alpha.source, &b_prime)?;
        let mut images = Vec::with_capacity(from);
        if from > 0 {
            // `from > 0`, so `a = 0` or `b > 0`; and `b' = 0` only if `b = 0`,
            // so `a = 0` and `A' = 0`. So `power` ends at `|B'|^{|A'|} = to`.
            let mut weight = vec![0usize; a];
            let mut power = 1usize;
            for &j in alpha.images.iter().rev() {
                weight[j as usize] += power;
                power *= b_prime;
            }
            images.push(0u32);
            for &w in &weight {
                let terms: Vec<u32> = beta
                    .images
                    .iter()
                    .map(|&y| (y as usize * w) as u32)
                    .collect();
                let len = images.len();
                images.resize(len * b, 0);
                for x in (0..len).rev() {
                    let base = images[x];
                    for (slot, &term) in images[x * b..(x + 1) * b].iter_mut().zip(&terms) {
                        *slot = base + term;
                    }
                }
            }
        }
        Ok(FinMap::raw(from, to, images))
    }
}

impl HasSubobjectClassifier for FinSets {
    /// `Ω = 2 = {false, true}`.
    fn subobject_classifier(&self) -> Result<usize> {
        Ok(2)
    }
    fn truth_morphism(&self) -> Result<FinMap> {
        Ok(FinMap::raw(1, 2, vec![1]))
    }
    /// The indicator of the image, after checking that `m` is a
    /// monomorphism (the indicator is only written, never read, so its
    /// zeroed pages are touched once).
    fn classifying_morphism(&self, m: &FinMap) -> Result<FinMap> {
        if !self.is_monomorphism(m)? {
            return Err(Error::NotMonomorphism);
        }
        let mut chi = vec![0u32; m.range];
        for &y in &m.images {
            chi[y as usize] = 1;
        }
        Ok(FinMap::raw(m.range, 2, chi))
    }
    /// The elements where `chi` is true, in increasing order (the pullback
    /// of `true` along `chi`).
    fn subobject(&self, chi: &FinMap) -> Result<FinMap> {
        if chi.range != 2 {
            return Err(Error::NotWellDefined("classifying morphism"));
        }
        let mut embedding = Kept::new(chi.source);
        for (x, &v) in chi.images.iter().enumerate() {
            embedding.offer(x as u32, v == 1);
        }
        let embedding = embedding.finish();
        Ok(FinMap::raw(embedding.len(), chi.source, embedding))
    }
}

/// Limits of finite diagrams, computed directly (see the impl of
/// [`HasFiniteLimits`] below for the derivation they replace).
mod diagram_limits {
    use super::*;
    use crate::diagrams::{DiagramOf, HasFiniteLimits};

    /// An edge `(s, D_e, t)` of a diagram.
    type Edge<'a> = (usize, &'a FinMap, usize);

    /// The tuples `x ∈ Π_v D_v` (with `D_v = 0..objects[v]`) such that
    /// `D_e(x_s) = x_t` for every edge `(s, D_e, t)`, in lexicographic order
    /// (the first vertex most significant), one column per vertex.
    ///
    /// The vertices are taken in order, and the prefixes `(x_0, …, x_v)`
    /// that satisfy the edges among the vertices `0..=v` are kept in
    /// lexicographic order: each prefix kept at `v − 1` is extended by the
    /// values of `x_v` in increasing order, which keeps the order. The
    /// values tried are `D_e(x_s)` alone for an edge `e: s → v` from an
    /// earlier vertex (that edge then holds by construction); otherwise the
    /// preimage of `x_t` under `D_e` for an edge `e: v → t` into an earlier
    /// vertex (listed by a counting sort of `D_e`, increasing); otherwise
    /// all of `D_v`. The other edges among `0..=v` that end at `v` are
    /// checked. A prefix kept is a distinct tuple of `Π_{u≤v} D_u`, so
    /// there are at most `|Π_v D_v|` of them, which the caller bounds by
    /// `u32::MAX`.
    pub(super) fn compatible_tuples(objects: &[usize], edges: &[Edge<'_>]) -> Vec<Vec<u32>> {
        let mut columns: Vec<Vec<u32>> = Vec::with_capacity(objects.len());
        let mut rows = 1usize;
        for (v, &size) in objects.iter().enumerate() {
            let at_v: Vec<Edge<'_>> = edges
                .iter()
                .copied()
                .filter(|&(s, _, t)| s.max(t) == v)
                .collect();
            let forcing = at_v.iter().position(|&(s, _, t)| t == v && s < v);
            let preimage = match forcing {
                Some(_) => None,
                None => at_v.iter().position(|&(s, _, t)| s == v && t < v),
            };
            let chosen = forcing.or(preimage);
            let checks: Vec<Edge<'_>> = at_v
                .iter()
                .enumerate()
                .filter(|&(i, _)| Some(i) != chosen)
                .map(|(_, &e)| e)
                .collect();
            if rows == 0 {
                columns.push(Vec::new());
                continue;
            }
            let holds = |columns: &[Vec<u32>], r: usize, x: u32| {
                checks.iter().all(|&(s, f, t)| {
                    let at = |u: usize| if u == v { x } else { columns[u][r] };
                    f.images[at(s) as usize] == at(t)
                })
            };
            // The rows kept: the row of `v − 1` each extends, and its value
            // at `v`.
            let (mut parent, mut value) = (Vec::new(), Vec::new());
            if let Some(i) = forcing {
                let (s, f, _) = at_v[i];
                let column: Vec<u32> = columns[s].iter().map(|&x| f.images[x as usize]).collect();
                if checks.is_empty() {
                    columns.push(column);
                    continue;
                }
                for (r, &x) in column.iter().enumerate() {
                    if holds(&columns, r, x) {
                        parent.push(r as u32);
                        value.push(x);
                    }
                }
            } else if let Some(i) = preimage {
                let (_, f, t) = at_v[i];
                let (start, items) = group_by_slot(&f.images, objects[t]);
                for r in 0..rows {
                    let y = columns[t][r] as usize;
                    for &x in &items[start[y] as usize..start[y + 1] as usize] {
                        if holds(&columns, r, x) {
                            parent.push(r as u32);
                            value.push(x);
                        }
                    }
                }
            } else if checks.is_empty() {
                // Every row followed by every value: nothing is dropped.
                let all: Vec<u32> = (0..size as u32).collect();
                for column in &mut columns {
                    let mut longer = Vec::with_capacity(rows * size);
                    push_pattern(&mut longer, column, size, 1);
                    *column = longer;
                }
                let mut column = Vec::with_capacity(rows * size);
                push_pattern(&mut column, &all, 1, rows);
                columns.push(column);
                rows *= size;
                continue;
            } else {
                for r in 0..rows {
                    for x in 0..size as u32 {
                        if holds(&columns, r, x) {
                            parent.push(r as u32);
                            value.push(x);
                        }
                    }
                }
            }
            // Unless every row was kept once, in order (`parent` the
            // identity), the earlier columns follow the kept rows.
            if parent.len() != rows || parent.iter().enumerate().any(|(i, &r)| r as usize != i) {
                for column in &mut columns {
                    *column = parent.iter().map(|&r| column[r as usize]).collect();
                }
            }
            rows = parent.len();
            columns.push(value);
        }
        columns
    }

    /// The edges of a diagram, by reference.
    fn edges(diagram: &DiagramOf<FinSets>) -> Vec<Edge<'_>> {
        diagram
            .morphisms()
            .iter()
            .map(|(s, f, t)| (*s, f, *t))
            .collect()
    }

    /// `|P| = |Π_v D_v|`, with the errors of the derivation:
    /// [`Error::TooLarge`] if `P` or `Q = Π_e D_{t(e)}` would not fit. The
    /// direct computation needs only `P`, but `Q` is checked too (its size
    /// only, in `O(|E|)`), so that the errors are those of the derivation.
    fn product_sizes(diagram: &DiagramOf<FinSets>) -> Result<usize> {
        let objects = diagram.objects();
        let product = product_size(objects)?;
        let targets: Vec<usize> = diagram
            .morphisms()
            .iter()
            .map(|(_, _, t)| objects[*t])
            .collect();
        product_size(&targets)?;
        Ok(product)
    }

    /// The code `Σ_v x_v · Π_{u>v} |D_u|` in `Π_v D_v` of each of `rows`
    /// rows given by columns (Horner's rule, a column at a time; every
    /// partial value is the code of a tuple of the first objects, so it
    /// fits in `u32` when the product does).
    fn codes(objects: &[usize], columns: &[&[u32]], rows: usize) -> Vec<u32> {
        let mut out = vec![0u32; rows];
        for (column, &size) in columns.iter().zip(objects) {
            for (code, &x) in out.iter_mut().zip(*column) {
                *code = *code * size as u32 + x;
            }
        }
        out
    }

    /// Computed directly: the tuples of the product `P = Π_v D_v` that
    /// satisfy the equations, in lexicographic order, coordinate `v` the
    /// leg to `D_v`. The derivation from products and equalizers (the
    /// default, see [`crate::diagrams`]) gives the same cone, element for
    /// element. It is the equalizer of `s, d: P → Q`, whose elements are
    /// the codes `x` in `P` with `s(x) = d(x)`, in increasing order. Now
    /// `s(x)` and `d(x)` are the codes in `Q` of the tuples `(x_{t(e)})_e`
    /// and `(D_e(x_{s(e)}))_e`, equal iff the tuples are (the numbering of
    /// `Q` is a bijection), that is iff `x` satisfies every edge;
    /// increasing codes in `P` are the lexicographic order of the tuples;
    /// and the leg `ι ; π_v` takes each element to its coordinate `v`.
    ///
    /// The tuples are found vertex by vertex: the prefixes `(x_0, …, x_v)`
    /// that satisfy the edges among the first vertices, each extended by
    /// the values of `x_v` in increasing order (which keeps the
    /// lexicographic order): the image of an earlier coordinate under an
    /// edge into `v`, else the preimage of an earlier coordinate under an
    /// edge out of `v`, else all of `D_v`, and the other edges checked.
    impl HasFiniteLimits for FinSets {
        /// The limit, directly (see the impl). [`Error::TooLarge`] when the
        /// derivation fails so: if the product `Π_v D_v` or the product
        /// `Π_e D_{t(e)}` of the targets of the edges would not fit. The
        /// time is that of the prefixes kept (at most the product, and
        /// usually far fewer), instead of `|Π_v D_v|` times the number of
        /// vertices and edges.
        fn limit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
            let objects = diagram.objects();
            if diagram.morphisms().is_empty() {
                return self.direct_product(objects);
            }
            product_sizes(diagram)?;
            let columns = compatible_tuples(objects, &edges(diagram));
            let vertex = columns.first().map_or(1, Vec::len);
            let legs = columns
                .into_iter()
                .zip(objects)
                .map(|(images, &size)| FinMap::raw(vertex, size, images))
                .collect();
            Ok(Cone { vertex, legs })
        }
        /// The element of the limit with the tuple `(tau_v(x))_v`, for
        /// each `x`: its code in `Π_v D_v`, found among the codes of the
        /// limit's tuples (increasing, as [`HasFiniteLimits::limit`] lists
        /// them) by binary search, or by rank in a bit set over the product
        /// when that is cheaper. That is the derived universal morphism (the
        /// preimage of `⟨tau_v⟩` under the embedding `⟨λ_v⟩` into the
        /// product), without the products.
        ///
        /// [`Error::NotACone`] unless `tau` is a cone from `test`, then
        /// [`Error::TooLarge`] as for [`HasFiniteLimits::limit`]. Of
        /// `limit`, [`Error::WrongLength`] unless it has one leg per object,
        /// and [`Error::NotWellDefined`] unless its legs go from its vertex
        /// to the objects, its tuples are increasing, and the tuple of every
        /// element of `test` is among them (all hold for the limit computed
        /// here; the derivation instead panicked in debug builds on tuples
        /// out of order, and answered wrongly in release builds). Without
        /// edges, the universal morphism into the product.
        fn universal_morphism_into_limit(
            &self,
            diagram: &DiagramOf<Self>,
            limit: &ConeOf<Self>,
            &test: &usize,
            tau: &[FinMap],
        ) -> Result<FinMap> {
            if !diagram.is_cone(self, tau) || tau.first().is_some_and(|t| t.source != test) {
                return Err(Error::NotACone);
            }
            let objects = diagram.objects();
            if diagram.morphisms().is_empty() {
                return self.universal_morphism_into_direct_product(limit, &test, tau);
            }
            let product = product_sizes(diagram)?;
            check_len("legs of the limit cone", objects.len(), limit.legs.len())?;
            let vertex = limit.vertex;
            let not_a_limit = Error::NotWellDefined("limit cone");
            if limit
                .legs
                .iter()
                .zip(objects)
                .any(|(l, &size)| l.source != vertex || l.range != size)
            {
                return Err(not_a_limit);
            }
            let legs: Vec<&[u32]> = limit.legs.iter().map(|l| &l.images[..]).collect();
            let embedding = codes(objects, &legs, vertex);
            if embedding.windows(2).any(|w| w[0] >= w[1]) {
                return Err(not_a_limit);
            }
            let tau: Vec<&[u32]> = tau.iter().map(|t| &t.images[..]).collect();
            let wanted = codes(objects, &tau, test);
            let images = if index_is_cheaper(test, vertex, vertex + product / 64) {
                let mut members = BitSet::new(product);
                for &x in &embedding {
                    members.insert(x);
                }
                let below = members.word_ranks();
                wanted
                    .iter()
                    .map(|&x| {
                        if members.contains(x) {
                            Ok(members.rank(&below, x))
                        } else {
                            Err(not_a_limit.clone())
                        }
                    })
                    .collect::<Result<Vec<_>>>()?
            } else {
                wanted
                    .iter()
                    .map(|x| {
                        embedding
                            .binary_search(x)
                            .map(|j| j as u32)
                            .map_err(|_| not_a_limit.clone())
                    })
                    .collect::<Result<Vec<_>>>()?
            };
            Ok(FinMap::raw(test, vertex, images))
        }
    }
}
