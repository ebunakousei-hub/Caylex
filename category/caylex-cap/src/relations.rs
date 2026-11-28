//! The category of finite sets and relations, [`FinRel`] (its documentation
//! describes the structure and the storage).
use crate::category::{Category, FiniteHomSets};
use crate::duality::{
    DaggerCategory, DaggerMonoidalCategory, DaggerSymmetricMonoidalCategory, PivotalCategory,
    RigidMonoidalCategory, SphericalCategory,
};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoproducts, HasDirectProducts, HasInitialObject, HasTerminalObject,
};
use crate::monoidal::{BraidedMonoidalCategory, MonoidalCategory, SymmetricMonoidalCategory};

/// The category of finite sets and relations, `FinRel` (Catlab's and the
/// categorical-quantum-mechanics `Rel`, restricted to finite sets): the
/// object `n` is the set `0..n`, a morphism `n → m` is a relation `R ⊆ n ×
/// m`, and `R ; S = {(x, z) : ∃ y, x R y and y S z}`. It is the basic
/// example of a dagger compact category that is not a category of vector
/// spaces.
///
/// - **Dagger.** The converse `R† = {(y, x) : x R y}`: `(R ; S)† = S† ;
///   R†`, `R†† = R`, `id† = id`.
/// - **Monoidal.** `n ⊗ m = n × m`, the pairs `(x, y)` numbered `x m + y`
///   as the products of [`crate::FinSets`], with `(R ⊗ S)` relating `(x,
///   y)` to `(x', y')` iff `x R x'` and `y S y'`. Both bracketings number
///   `((x, y), z)` and `(x, (y, z))` alike, and `(0, x)`, `(x, 0)` are `x`,
///   so the associators and unitors are identities (strict). The symmetry
///   is the graph of `(x, y) ↦ (y, x)`. It is not the categorical product:
///   that is the disjoint union, which is also the coproduct (below).
/// - **Compact.** `n* = n`, `ev_n = {((x, x), 0)}`, `coev_n = {(0, (x,
///   x))}`; the snakes `x ↦ {(y, y, x)} ↦ {y : y = x}` are identities. The
///   right duality data are the same relations (fixed by the symmetry), so
///   this is the pivotal structure of the symmetry, and it is dagger
///   compact: `coev = ev† ; σ`. The trace of `R: n → n` is the relation `1 →
///   1` that holds iff some `x R x`, and the dimension of `n` is `[n > 0]`:
///   `End(1) = {∅, id}` is the Boolean semiring.
/// - **Biproducts.** The disjoint union `n_1 + … + n_k` (summands in
///   order, as the coproducts of finite sets) with the injections and their
///   converses is both a product and a coproduct: `Hom(T, Σ n_i) = P(T ×
///   Σ n_i) = Π P(T × n_i)`. The empty set is a zero object.
///
/// **Storage.** A relation is stored row by row as bit sets of `⌈m / 64⌉`
/// words (bits past `m` are zero), so composition is an OR of rows of `S`
/// for each `x R y`, in `O(n · |R row| · m / 64)` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct FinRel;

/// A relation `R ⊆ source × range`, bit-packed by rows.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Relation {
    source: usize,
    range: usize,
    /// Words per row, `⌈range / 64⌉`.
    words: usize,
    bits: Vec<u64>,
}

fn words_for(range: usize) -> usize {
    range.div_ceil(64)
}

impl Relation {
    /// The empty relation `source → range`.
    fn empty(source: usize, range: usize) -> Result<Self> {
        let words = words_for(range);
        let len = source.checked_mul(words).ok_or(Error::TooLarge)?;
        Ok(Self {
            source,
            range,
            words,
            bits: vec![0; len],
        })
    }
    pub fn source(&self) -> usize {
        self.source
    }
    pub fn range(&self) -> usize {
        self.range
    }
    /// Whether `x R y` (false out of range).
    pub fn contains(&self, x: usize, y: usize) -> bool {
        x < self.source && y < self.range && self.bits[x * self.words + y / 64] >> (y % 64) & 1 == 1
    }
    fn insert(&mut self, x: usize, y: usize) {
        self.bits[x * self.words + y / 64] |= 1 << (y % 64);
    }
    fn row(&self, x: usize) -> &[u64] {
        &self.bits[x * self.words..(x + 1) * self.words]
    }
    /// The elements `y` with `x R y`, increasing.
    pub fn image_of(&self, x: usize) -> impl Iterator<Item = usize> + '_ {
        self.row(x).iter().enumerate().flat_map(|(w, &word)| {
            let mut word = word;
            std::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let b = word.trailing_zeros() as usize;
                word &= word - 1;
                Some(w * 64 + b)
            })
        })
    }
    /// The pairs `(x, y)` with `x R y`, in lexicographic order.
    pub fn pairs(&self) -> Vec<(usize, usize)> {
        (0..self.source)
            .flat_map(|x| self.image_of(x).map(move |y| (x, y)))
            .collect()
    }
    /// `OR` the row `bits` (of a relation into `width` elements) into row
    /// `x` of `self`, shifted by `offset` elements.
    fn or_shifted(&mut self, x: usize, bits: &[u64], width: usize, offset: usize) {
        let base = x * self.words;
        let (word, shift) = (offset / 64, offset % 64);
        for (i, &b) in bits.iter().enumerate() {
            if b == 0 {
                continue;
            }
            self.bits[base + word + i] |= b << shift;
            if shift != 0 && word + i + 1 < self.words {
                self.bits[base + word + i + 1] |= b >> (64 - shift);
            }
        }
        debug_assert!(offset + width <= self.range);
    }
}

/// Transposes a 64 × 64 bit matrix in place, bit `j` of `a[i]` being the
/// entry `(i, j)`: the two off-diagonal `32 × 32` blocks are swapped, then
/// the four `16 × 16` blocks of each quadrant, and so on (each step swaps
/// `(i, j + h)` with `(i + h, j)` for the `i, j` whose bit `h` is clear).
fn transpose64(a: &mut [u64; 64]) {
    let mut h = 32;
    let mut mask: u64 = 0x0000_0000_FFFF_FFFF;
    while h != 0 {
        let mut k = 0;
        while k < 64 {
            for i in k..k + h {
                let t = ((a[i] >> h) ^ a[i + h]) & mask;
                a[i] ^= t << h;
                a[i + h] ^= t;
            }
            k += 2 * h;
        }
        h >>= 1;
        mask ^= mask << h;
    }
}

impl FinRel {
    /// The relation `source → range` of these pairs ([`Error::OutOfRange`]
    /// for a pair out of range).
    pub fn relation(
        &self,
        source: usize,
        range: usize,
        pairs: &[(usize, usize)],
    ) -> Result<Relation> {
        let mut r = Relation::empty(source, range)?;
        for (index, &(x, y)) in pairs.iter().enumerate() {
            if x >= source || y >= range {
                return Err(Error::OutOfRange {
                    what: "pair of a relation",
                    index,
                });
            }
            r.insert(x, y);
        }
        Ok(r)
    }
    /// The relation `{(x, y) : holds(x, y)}`.
    pub fn relation_from_fn(
        &self,
        source: usize,
        range: usize,
        holds: impl Fn(usize, usize) -> bool,
    ) -> Result<Relation> {
        let mut r = Relation::empty(source, range)?;
        for x in 0..source {
            for y in 0..range {
                if holds(x, y) {
                    r.insert(x, y);
                }
            }
        }
        Ok(r)
    }
    /// The graph `{(x, f(x))}` of a map given by its images.
    pub fn graph(&self, range: usize, images: &[usize]) -> Result<Relation> {
        let pairs: Vec<_> = images.iter().copied().enumerate().collect();
        self.relation(images.len(), range, &pairs)
    }
    fn product_size(a: usize, b: usize) -> Result<usize> {
        a.checked_mul(b).ok_or(Error::TooLarge)
    }
    /// The size `Σ objects` of the disjoint union, and the offset of each
    /// summand in it.
    fn offsets(objects: &[usize]) -> Result<(usize, Vec<usize>)> {
        let mut offsets = Vec::with_capacity(objects.len());
        let mut total = 0usize;
        for &n in objects {
            offsets.push(total);
            total = total.checked_add(n).ok_or(Error::TooLarge)?;
        }
        Ok((total, offsets))
    }
    /// The graph `n → total` of the injection `x ↦ offset + x`.
    fn injection(&self, n: usize, total: usize, offset: usize) -> Result<Relation> {
        let pairs: Vec<_> = (0..n).map(|x| (x, offset + x)).collect();
        self.relation(n, total, &pairs)
    }
    /// The biproduct cone of `objects` with legs the injections (for the
    /// coproduct) or the projections, their converses (for the product).
    fn biproduct(&self, objects: &[usize], projections: bool) -> Result<ConeOf<Self>> {
        let (total, offsets) = Self::offsets(objects)?;
        let legs = objects
            .iter()
            .zip(&offsets)
            .map(|(&n, &o)| {
                let i = self.injection(n, total, o)?;
                Ok(if projections { self.dagger(&i)? } else { i })
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: total,
            legs,
        })
    }
}

impl Category for FinRel {
    type Object = usize;
    type Morphism = Relation;
    fn source(&self, f: &Relation) -> usize {
        f.source
    }
    fn range(&self, f: &Relation) -> usize {
        f.range
    }
    fn identity_morphism(&self, &a: &usize) -> Relation {
        let words = words_for(a);
        // As for the identity matrices, a relation that cannot be indexed
        // cannot be allocated either.
        let len = a
            .checked_mul(words)
            .expect("the identity relation is too large to allocate");
        let mut r = Relation {
            source: a,
            range: a,
            words,
            bits: vec![0; len],
        };
        for x in 0..a {
            r.insert(x, x);
        }
        r
    }
    /// Row `x` of `R ; S` is the OR of the rows `y` of `S` with `x R y`.
    fn pre_compose(&self, f: &Relation, g: &Relation) -> Result<Relation> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        let mut out = Relation::empty(f.source, g.range)?;
        let w = out.words;
        if w == 0 {
            return Ok(out);
        }
        for (x, row) in out.bits.chunks_exact_mut(w).enumerate() {
            for y in f.image_of(x) {
                for (o, &b) in row.iter_mut().zip(g.row(y)) {
                    *o |= b;
                }
            }
        }
        Ok(out)
    }
    fn is_equal_for_morphisms(&self, f: &Relation, g: &Relation) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, _: &usize) -> bool {
        true
    }
    fn is_well_defined_morphism(&self, f: &Relation) -> bool {
        let tail = f.range % 64;
        f.words == words_for(f.range)
            && f.source.checked_mul(f.words) == Some(f.bits.len())
            && (tail == 0 || (0..f.source).all(|x| f.bits[x * f.words + f.words - 1] >> tail == 0))
    }
}

impl FiniteHomSets for FinRel {
    /// The `2^{nm}` relations `n → m`, as the binary numbers whose bit
    /// `nm − 1 − (x m + y)` is `x R y`: the pair `(n − 1, m − 1)` fastest,
    /// as for the matrices over `F_2`.
    ///
    /// Row `x` of the relation of `code` is the `b`-bit chunk of `code`
    /// that ends at bit `nm − 1 − x m`, read from its high end: with `b ≤
    /// 64` (always, once `a > 0`, as `nm < 64`), it is that chunk with its
    /// bits reversed.
    fn morphisms(&self, &a: &usize, &b: &usize, limit: usize) -> Result<Vec<Relation>> {
        let len = a.checked_mul(b).ok_or(Error::LimitExceeded { limit })?;
        let count = u32::try_from(len)
            .ok()
            .and_then(|e| 1usize.checked_shl(e).filter(|_| e < usize::BITS))
            .filter(|&n| n <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        let mask = if b >= 64 { u64::MAX } else { (1u64 << b) - 1 };
        for code in 0..count {
            let mut r = Relation::empty(a, b)?;
            if (1..=64).contains(&b) {
                for (x, row) in r.bits.iter_mut().enumerate().take(a) {
                    let chunk = (code >> (len - (x + 1) * b)) as u64 & mask;
                    *row = chunk.reverse_bits() >> (64 - b);
                }
            } else {
                for t in 0..len {
                    if code >> (len - 1 - t) & 1 == 1 {
                        r.insert(t / b, t % b);
                    }
                }
            }
            out.push(r);
        }
        Ok(out)
    }
}

impl DaggerCategory for FinRel {
    /// The converse, by blocks of `64 × 64` bits: word `w` of the rows
    /// `64 b, …, 64 b + 63` of `R` is transposed into word `b` of the rows
    /// `64 w, …` of `R†` (`transpose64`), or, for a block with few pairs,
    /// its pairs are inserted one by one. Bits past the source or range are
    /// zero on both sides.
    fn dagger(&self, f: &Relation) -> Result<Relation> {
        let mut out = Relation::empty(f.range, f.source)?;
        let mut block = [0u64; 64];
        for xb in 0..f.source.div_ceil(64) {
            let rows = (f.source - 64 * xb).min(64);
            for w in 0..f.words {
                let mut count = 0;
                for (i, slot) in block.iter_mut().enumerate() {
                    *slot = if i < rows {
                        f.bits[(64 * xb + i) * f.words + w]
                    } else {
                        0
                    };
                    count += slot.count_ones();
                }
                if count == 0 {
                    continue;
                }
                if count <= 32 {
                    for (i, &word) in block[..rows].iter().enumerate() {
                        let mut word = word;
                        while word != 0 {
                            let j = word.trailing_zeros() as usize;
                            word &= word - 1;
                            out.insert(64 * w + j, 64 * xb + i);
                        }
                    }
                    continue;
                }
                transpose64(&mut block);
                let columns = (f.range - 64 * w).min(64);
                for (j, &word) in block[..columns].iter().enumerate() {
                    out.bits[(64 * w + j) * out.words + xb] = word;
                }
            }
        }
        Ok(out)
    }
}
impl DaggerMonoidalCategory for FinRel {}
impl DaggerSymmetricMonoidalCategory for FinRel {}

impl MonoidalCategory for FinRel {
    fn tensor_unit(&self) -> Result<usize> {
        Ok(1)
    }
    fn tensor_product_on_objects(&self, &a: &usize, &b: &usize) -> Result<usize> {
        Self::product_size(a, b)
    }
    /// Row `(x, x')` is, for each `y` with `x R y`, row `x'` of `S` shifted
    /// to the block of `y`.
    fn tensor_product_on_morphisms(&self, f: &Relation, g: &Relation) -> Result<Relation> {
        let source = Self::product_size(f.source, g.source)?;
        let range = Self::product_size(f.range, g.range)?;
        let mut out = Relation::empty(source, range)?;
        let mut ys = Vec::new();
        for x in 0..f.source {
            ys.clear();
            ys.extend(f.image_of(x));
            for x2 in 0..g.source {
                let row = x * g.source + x2;
                for &y in &ys {
                    out.or_shifted(row, g.row(x2), g.range, y * g.range);
                }
            }
        }
        Ok(out)
    }
    fn associator_left_to_right(&self, &a: &usize, &b: &usize, &c: &usize) -> Result<Relation> {
        Ok(self.identity_morphism(&Self::product_size(Self::product_size(a, b)?, c)?))
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<Relation> {
        self.associator_left_to_right(a, b, c)
    }
    fn left_unitor(&self, a: &usize) -> Result<Relation> {
        Ok(self.identity_morphism(a))
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<Relation> {
        Ok(self.identity_morphism(a))
    }
    fn right_unitor(&self, a: &usize) -> Result<Relation> {
        Ok(self.identity_morphism(a))
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<Relation> {
        Ok(self.identity_morphism(a))
    }
}

impl BraidedMonoidalCategory for FinRel {
    /// The graph of `(x, y) ↦ (y, x)`: `x b + y ↦ y a + x`.
    fn braiding(&self, &a: &usize, &b: &usize) -> Result<Relation> {
        let n = Self::product_size(a, b)?;
        let images: Vec<_> = (0..n).map(|r| (r % b) * a + r / b).collect();
        self.graph(n, &images)
    }
    fn braiding_inverse(&self, a: &usize, b: &usize) -> Result<Relation> {
        self.braiding(b, a)
    }
}
impl SymmetricMonoidalCategory for FinRel {}

impl RigidMonoidalCategory for FinRel {
    fn dual_on_objects(&self, &a: &usize) -> Result<usize> {
        Ok(a)
    }
    /// `{((x, x), 0)}`.
    fn evaluation_for_dual(&self, a: &usize) -> Result<Relation> {
        self.dagger(&self.coevaluation_for_dual(a)?)
    }
    /// `{(0, (x, x))}`.
    fn coevaluation_for_dual(&self, &a: &usize) -> Result<Relation> {
        let n = Self::product_size(a, a)?;
        let pairs: Vec<_> = (0..a).map(|x| (0, x * a + x)).collect();
        self.relation(1, n, &pairs)
    }
    /// The converse: `y R* x` iff `x R y` (`R: a → b`, `R*: b → a`).
    fn dual_on_morphisms(&self, f: &Relation) -> Result<Relation> {
        self.dagger(f)
    }
}

/// The right duality data are the left ones (see [`FinRel`]).
impl PivotalCategory for FinRel {
    fn right_evaluation_for_dual(&self, a: &usize) -> Result<Relation> {
        self.evaluation_for_dual(a)
    }
    fn right_coevaluation_for_dual(&self, a: &usize) -> Result<Relation> {
        self.coevaluation_for_dual(a)
    }
}
impl SphericalCategory for FinRel {}

/// The empty set: one relation into it and out of it from every set.
impl HasTerminalObject for FinRel {
    fn terminal_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_into_terminal_object(
        &self,
        &terminal: &usize,
        &a: &usize,
    ) -> Result<Relation> {
        if terminal != 0 {
            return Err(Error::NotWellDefined("terminal object of relations"));
        }
        Relation::empty(a, 0)
    }
}
impl HasInitialObject for FinRel {
    fn initial_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_from_initial_object(
        &self,
        &initial: &usize,
        &a: &usize,
    ) -> Result<Relation> {
        if initial != 0 {
            return Err(Error::NotWellDefined("initial object of relations"));
        }
        Relation::empty(0, a)
    }
}

/// `⟨R_i⟩: T → Σ n_i` relates `t` to `offset_i + y` iff `t R_i y`; the
/// cone must be the computed one ([`Error::NotWellDefined`] otherwise), and
/// the family must go out of `test` into the factors ([`Error::NotACone`]).
impl HasDirectProducts for FinRel {
    fn direct_product(&self, objects: &[usize]) -> Result<ConeOf<Self>> {
        self.biproduct(objects, true)
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        &test: &usize,
        tau: &[Relation],
    ) -> Result<Relation> {
        let objects: Vec<_> = product.legs.iter().map(|l| l.range).collect();
        if *product != self.biproduct(&objects, true)? {
            return Err(Error::NotWellDefined(
                "product cone of relations (not the computed one)",
            ));
        }
        if tau.len() != objects.len() {
            return Err(Error::WrongLength {
                what: "legs of a cone into a product",
                expected: objects.len(),
                actual: tau.len(),
            });
        }
        let (total, offsets) = Self::offsets(&objects)?;
        let mut out = Relation::empty(test, total)?;
        for ((t, &n), &o) in tau.iter().zip(&objects).zip(&offsets) {
            if !self.is_well_defined_morphism(t) || t.source != test || t.range != n {
                return Err(Error::NotACone);
            }
            for (x, y) in t.pairs() {
                out.insert(x, o + y);
            }
        }
        Ok(out)
    }
}
/// The dual of the product: `[R_i]: Σ n_i → T` relates `offset_i + y` to
/// `t` iff `y R_i t`.
impl HasCoproducts for FinRel {
    fn coproduct(&self, objects: &[usize]) -> Result<ConeOf<Self>> {
        self.biproduct(objects, false)
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &usize,
        tau: &[Relation],
    ) -> Result<Relation> {
        let objects: Vec<_> = coproduct.legs.iter().map(|l| l.source).collect();
        if *coproduct != self.biproduct(&objects, false)? {
            return Err(Error::NotWellDefined(
                "coproduct cone of relations (not the computed one)",
            ));
        }
        let converse = tau
            .iter()
            .map(|t| self.dagger(t))
            .collect::<Result<Vec<_>>>()?;
        let product = self.biproduct(&objects, true)?;
        self.dagger(&self.universal_morphism_into_direct_product(&product, test, &converse)?)
    }
}
