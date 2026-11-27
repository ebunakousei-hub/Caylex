//! The category of finite-dimensional vector spaces over a prime field
//! `F_p`, skeletal: the object `n` is `F_p^n`, a morphism `n → m` is an `n
//! × m` matrix (CAP's `MatrixCategory`). It is abelian; kernels and
//! cokernels are computed by Gaussian elimination, and the finite limits
//! and colimits are the kernels and cokernels that
//! [`crate::additive::derived`] derives them as.
//!
//! **Convention.** Vectors are rows and a matrix acts on the right, `x ↦ x
//! · A`, so a morphism `V → W` is a `dim V × dim W` matrix and `f ; g` is
//! the product `A · B` (no transposition anywhere). Then:
//! - the kernel of `A` is `{x : x · A = 0}`, the left null space: its
//!   embedding is the matrix whose rows are a basis of it, that is, a basis
//!   of the right null space of `Aᵀ`;
//! - the cokernel of `A: n → m` is `F_p^m / {x · A}`; its projection `q` is
//!   the `m × c` matrix whose columns are a basis `z_1, …, z_c` of the
//!   right null space `{z : A · z = 0}`. Indeed `y · q = 0` iff `y` is
//!   orthogonal to every `z` with `A z = 0`, iff `y ∈ (ker A)^⊥ = rowspace
//!   A`, so the kernel of `y ↦ y · q` is the image of `A`, and `q` is onto
//!   as its `c` columns are independent;
//! - the lift of `alpha` along `beta` solves `X · beta = alpha`, the
//!   colift solves `beta · Z = alpha`.
//!
//! **Canonical bases.** A null space is given the basis read off the
//! reduced row echelon form (RREF), one vector per free column `j`: `1` at
//! `j`, `−R[i][j]` at the pivot column of row `i`, `0` elsewhere. The RREF
//! of a matrix is unique, so the results are canonical: equal inputs give
//! equal outputs, whichever way they are computed. A solution of a linear
//! system is canonical too: the one whose free variables are `0`; so are
//! the derived limits, built here from the very block matrices the
//! derivation would assemble from direct sums and products.
//!
//! **Costs.** Products take `O(n k m)` field operations, eliminations
//! `O(r · rows · cols)` for rank `r`. Over `F_2` the rows are packed into
//! bits, 64 entries to a word, and both are XORs of words. Otherwise the
//! arithmetic is on `u64` words (`u32` for `p ≤ 16 381`, see `Lane`), and
//! the reduction mod `p` is deferred while no word can overflow: in a
//! product over the terms of a row, in an elimination over the pivots (see
//! `PrimeField::batch`); a reduction is a Barrett reduction, two
//! multiplications instead of a division. A system whose matrix has the
//! identity at some rows or columns, as kernel embeddings and cokernel
//! projections have, is solved by reading the solution off and checking
//! it with a product.
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
};
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::structure::{HasImages, HasLifts, ImageFactorization};
use std::borrow::Cow;
use std::ops::{AddAssign, Mul};

/// The prime field `F_p`, for a prime `p < 2^32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PrimeField {
    p: u32,
}

impl PrimeField {
    /// [`Error::NotWellDefined`] unless `p` is prime (checked by trial
    /// division up to `√p < 2^16`).
    pub fn new(p: u32) -> Result<Self> {
        if !is_prime(p) {
            return Err(Error::NotWellDefined("prime field (p is not prime)"));
        }
        Ok(Self { p })
    }
    pub fn characteristic(self) -> u32 {
        self.p
    }
    /// `x mod p` for any integer `x`.
    pub fn reduce(self, x: i64) -> u32 {
        x.rem_euclid(i64::from(self.p)) as u32
    }
    pub(crate) fn add(self, a: u32, b: u32) -> u32 {
        // `a, b < p < 2^32`, so the sum fits in `u64` and is below `2p`.
        let s = u64::from(a) + u64::from(b);
        let p = u64::from(self.p);
        (if s >= p { s - p } else { s }) as u32
    }
    pub(crate) fn neg(self, a: u32) -> u32 {
        if a == 0 { 0 } else { self.p - a }
    }
    /// The inverse of `a ≠ 0`, by the extended Euclidean algorithm on `(a,
    /// p)`: the invariant `r_i ≡ s_i · a (mod p)` gives `1 ≡ s · a` when the
    /// remainder reaches `gcd(a, p) = 1`.
    pub(crate) fn inv(self, a: u32) -> u32 {
        debug_assert!(a != 0 && a < self.p);
        let (mut r0, mut r1) = (i64::from(self.p), i64::from(a));
        let (mut s0, mut s1) = (0i64, 1i64);
        while r1 != 0 {
            let q = r0 / r1;
            (r0, r1) = (r1, r0 - q * r1);
            (s0, s1) = (s1, s0 - q * s1);
        }
        debug_assert_eq!(r0, 1);
        self.reduce(s0)
    }
    /// How many products of two entries can be added to a value below `p`
    /// in a word of largest value `max` before it must be reduced: the
    /// largest `t` with `(p − 1) + t (p − 1)² ≤ max`, or `0`. In a `u64` it
    /// is at least `1`, as `(p − 1) + (p − 1)² = p (p − 1) < 2^64`, and it is
    /// `1` only for `p > 3.03 · 10^9` (`2 (p − 1)² ≥ 2^64`); for `p < 2^31` it
    /// is at least `4`, for `p = 257` over `2^47`. In a `u32` it is `65 535`
    /// for `p = 257`, `16` for `p = 16 381`, `1` for `65 521` and `0` past
    /// `2^16`.
    fn batch(self, max: u64) -> usize {
        let p = u64::from(self.p);
        // `p ≥ 2`, so the divisor is not zero, and `(p − 1)² < 2^64`.
        max.checked_sub(p - 1)
            .map_or(0, |room| room / ((p - 1) * (p - 1)))
            .try_into()
            .unwrap_or(usize::MAX)
    }
}

fn is_prime(p: u32) -> bool {
    if p < 2 {
        return false;
    }
    let p = u64::from(p);
    (2..).take_while(|d| d * d <= p).all(|d| p % d != 0)
}

/// `x mod p` for any `x: u64`, by Barrett reduction: two multiplications
/// instead of a division by a value known only at run time.
#[derive(Clone, Copy)]
struct Reducer {
    p: u64,
    /// `⌊2^64 / p⌋`, which fits as `p ≥ 2`.
    m: u64,
}

impl Reducer {
    fn new(field: PrimeField) -> Self {
        let p = u64::from(field.p);
        Self {
            p,
            m: ((1u128 << 64) / u128::from(p)) as u64,
        }
    }
    /// With `q = ⌊x m / 2^64⌋`: as `2^64/p − 1 < m ≤ 2^64/p` and `x <
    /// 2^64`, `x/p − 1 < x m / 2^64 ≤ x/p`, so `q` is `⌊x/p⌋` or one less,
    /// `q p ≤ x`, and `0 ≤ x − q p < 2p`; one subtraction finishes.
    #[inline]
    fn reduce(self, x: u64) -> u64 {
        let q = ((u128::from(x) * u128::from(self.m)) >> 64) as u64;
        let r = x - q * self.p;
        if r >= self.p { r - self.p } else { r }
    }
}

/// A word holding entries under elimination, or sums of products, while
/// their reduction mod `p` is deferred (see `PrimeField::batch`): `u64`,
/// with the reduced entries (the pivot row, the multipliers, the factors
/// of a product) in `u32`; or, for small `p` (see `NARROW_BATCH`), `u32`
/// with them in `u16`, twice as many to a vector register and half the
/// memory. The products are of zero-extended narrow values, which the
/// compiler multiplies in the narrow width.
trait Lane:
    Copy + Default + PartialEq + AddAssign + Mul<Output = Self> + From<Self::Narrow> + Into<u64>
{
    /// A reduced entry.
    type Narrow: Copy + Default + PartialEq;
    const MAX: u64;
    /// `x ≤ MAX`.
    fn wrap(x: u64) -> Self;
    /// A reduced entry `x < p`.
    fn narrow(x: u64) -> Self::Narrow;
    /// The entries of a matrix, below `p`, as reduced entries.
    fn narrow_entries(entries: &[u32]) -> Cow<'_, [Self::Narrow]>;
}

impl Lane for u64 {
    type Narrow = u32;
    const MAX: u64 = u64::MAX;
    fn wrap(x: u64) -> Self {
        x
    }
    fn narrow(x: u64) -> u32 {
        // `x < p < 2^32`.
        x as u32
    }
    fn narrow_entries(entries: &[u32]) -> Cow<'_, [u32]> {
        Cow::Borrowed(entries)
    }
}

impl Lane for u32 {
    type Narrow = u16;
    const MAX: u64 = u32::MAX as u64;
    fn wrap(x: u64) -> Self {
        debug_assert!(x <= <Self as Lane>::MAX);
        x as u32
    }
    fn narrow(x: u64) -> u16 {
        // `x < p < 2^16` when the lanes are narrow.
        debug_assert!(x <= u64::from(u16::MAX));
        x as u16
    }
    fn narrow_entries(entries: &[u32]) -> Cow<'_, [u16]> {
        Cow::Owned(entries.iter().map(|&x| Self::narrow(x.into())).collect())
    }
}

/// The least batch (`PrimeField::batch`) for which `u32` lanes are used:
/// reducing the rows then costs at most one reduction per entry every 16
/// updates, little next to the halved width of the updates; it holds up to
/// the prime `p = 16 381`, where `16 (p − 1)² < 2^32`. Measured on `400 ×
/// 400` products, inverses and kernels, `u32` lanes take 0.55 to 0.65 of
/// the time of `u64` ones for `p = 3, 257, 4093`, and 0.8 to 0.85 for `p =
/// 16 381`; with a batch of `1` (`p = 65 521`) a prototype took three to
/// nine times as long.
const NARROW_BATCH: usize = 16;

/// An `rows × cols` matrix over `F_p`, row-major, entries below `p`: a
/// morphism `rows → cols` of a [`MatrixCategory`]. It is built by the
/// category, which checks the entries against its field.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Matrix {
    rows: usize,
    cols: usize,
    entries: Vec<u32>,
}

impl Matrix {
    pub fn rows(&self) -> usize {
        self.rows
    }
    pub fn cols(&self) -> usize {
        self.cols
    }
    /// The entries, row after row.
    pub fn entries(&self) -> &[u32] {
        &self.entries
    }
    pub fn entry(&self, i: usize, j: usize) -> u32 {
        self.entries[i * self.cols + j]
    }
    pub fn row(&self, i: usize) -> &[u32] {
        &self.entries[i * self.cols..(i + 1) * self.cols]
    }
    pub fn transpose(&self) -> Matrix {
        let mut entries = vec![0; self.entries.len()];
        for i in 0..self.rows {
            for (j, &x) in self.row(i).iter().enumerate() {
                entries[j * self.rows + i] = x;
            }
        }
        Matrix {
            rows: self.cols,
            cols: self.rows,
            entries,
        }
    }
    fn zero(rows: usize, cols: usize) -> Matrix {
        Matrix {
            rows,
            cols,
            entries: vec![0; rows * cols],
        }
    }
    fn identity(n: usize) -> Matrix {
        let mut m = Matrix::zero(n, n);
        for i in 0..n {
            m.entries[i * n + i] = 1;
        }
        m
    }
    fn row_mut(&mut self, i: usize) -> &mut [u32] {
        &mut self.entries[i * self.cols..(i + 1) * self.cols]
    }
    /// The columns `from..from + width`.
    fn column_block(&self, from: usize, width: usize) -> Matrix {
        let mut entries = Vec::with_capacity(self.rows * width);
        for i in 0..self.rows {
            entries.extend_from_slice(&self.row(i)[from..from + width]);
        }
        Matrix {
            rows: self.rows,
            cols: width,
            entries,
        }
    }
    /// The rows `from..from + height`.
    fn row_block(&self, from: usize, height: usize) -> Matrix {
        Matrix {
            rows: height,
            cols: self.cols,
            entries: self.entries[from * self.cols..(from + height) * self.cols].to_vec(),
        }
    }
    /// Calls `f(i, j, x)` for every non-zero entry `x` at `(i, j)`, row
    /// after row.
    fn for_each_nonzero(&self, mut f: impl FnMut(usize, usize, u32)) {
        for i in 0..self.rows {
            for (j, &x) in self.row(i).iter().enumerate() {
                if x != 0 {
                    f(i, j, x);
                }
            }
        }
    }
    /// The columns `columns`, in this order.
    fn select_columns(&self, columns: &[usize]) -> Matrix {
        let mut entries = Vec::with_capacity(self.rows * columns.len());
        for i in 0..self.rows {
            let row = self.row(i);
            entries.extend(columns.iter().map(|&j| row[j]));
        }
        Matrix {
            rows: self.rows,
            cols: columns.len(),
            entries,
        }
    }
    /// The rows `rows`, in this order.
    fn select_rows(&self, rows: &[usize]) -> Matrix {
        let mut entries = Vec::with_capacity(rows.len() * self.cols);
        for &i in rows {
            entries.extend_from_slice(self.row(i));
        }
        Matrix {
            rows: rows.len(),
            cols: self.cols,
            entries,
        }
    }
}

/// `0..n` without the members of `set` (all below `n`), increasing.
fn complement(set: &[usize], n: usize) -> Vec<usize> {
    let mut member = vec![false; n];
    for &i in set {
        member[i] = true;
    }
    (0..n).filter(|&i| !member[i]).collect()
}

/// A block of a matrix to reduce; the blocks stand side by side, with the
/// same number of rows.
#[derive(Clone, Copy)]
enum Block<'a> {
    Plain(&'a Matrix),
    Transposed(&'a Matrix),
    /// The `n × n` identity.
    Identity(usize),
}

impl Block<'_> {
    fn rows(self) -> usize {
        match self {
            Block::Plain(m) => m.rows,
            Block::Transposed(m) => m.cols,
            Block::Identity(n) => n,
        }
    }
    fn cols(self) -> usize {
        match self {
            Block::Plain(m) => m.cols,
            Block::Transposed(m) => m.rows,
            Block::Identity(n) => n,
        }
    }
    /// Calls `set(i, j, x)` for every non-zero entry `x` at `(i, j)`.
    fn for_each_nonzero(self, mut set: impl FnMut(usize, usize, u32)) {
        match self {
            Block::Plain(m) => m.for_each_nonzero(set),
            Block::Transposed(m) => m.for_each_nonzero(|i, j, x| set(j, i, x)),
            Block::Identity(n) => (0..n).for_each(|i| set(i, i, 1)),
        }
    }
}

/// The rows of a matrix under elimination: entries in words (see [`Lane`]),
/// or for `p = 2` packed into bits.
enum Rows {
    Wide(Dense<u64>),
    Narrow(Dense<u32>),
    Bits(Bits),
}

/// `rows × cols` entries, row-major.
struct Dense<W> {
    cols: usize,
    entries: Vec<W>,
}

/// Rows of `words` words: entry `j` of a row is bit `j % 64` of its word `j
/// / 64`, the bits past the last column `0`.
struct Bits {
    words: usize,
    bits: Vec<u64>,
}

impl Rows {
    /// The blocks side by side, `rows × cols` in all.
    fn new(c: &MatrixCategory, blocks: &[Block<'_>], rows: usize, cols: usize) -> Rows {
        let mut out = if c.field.p == 2 {
            let words = cols.div_ceil(64);
            Rows::Bits(Bits {
                words,
                bits: vec![0; rows * words],
            })
        } else if c.narrow() {
            Rows::Narrow(Dense::zero(rows, cols))
        } else {
            Rows::Wide(Dense::zero(rows, cols))
        };
        let mut offset = 0;
        for &block in blocks {
            debug_assert_eq!(block.rows(), rows);
            match &mut out {
                Rows::Wide(d) => block.for_each_nonzero(|i, j, x| d.set(i, offset + j, x)),
                Rows::Narrow(d) => block.for_each_nonzero(|i, j, x| d.set(i, offset + j, x)),
                Rows::Bits(b) => block.for_each_nonzero(|i, j, _| b.set(i, offset + j)),
            }
            offset += block.cols();
        }
        out
    }
    /// Entry `(i, j)`, reduced below `p` (after the elimination).
    fn entry(&self, i: usize, j: usize) -> u32 {
        match self {
            Rows::Wide(d) => d.entry(i, j),
            Rows::Narrow(d) => d.entry(i, j),
            Rows::Bits(b) => b.entry(i, j),
        }
    }
    /// Whether row `i` is zero from column `from` on.
    fn is_zero_from(&self, i: usize, from: usize) -> bool {
        match self {
            Rows::Wide(d) => d.is_zero_from(i, from),
            Rows::Narrow(d) => d.is_zero_from(i, from),
            Rows::Bits(b) => b.is_zero_from(i, from),
        }
    }
    /// Gauss–Jordan elimination, the pivots only in the first `pivot_cols`
    /// columns; the pivot columns, increasing. With `full`, every other row
    /// is cleared at a pivot column, which leaves the RREF; without, only
    /// the rows below, which leaves a row echelon form, enough for the rank.
    fn eliminate(&mut self, field: PrimeField, pivot_cols: usize, full: bool) -> Vec<usize> {
        match self {
            Rows::Wide(d) => d.eliminate(field, pivot_cols, full),
            Rows::Narrow(d) => d.eliminate(field, pivot_cols, full),
            Rows::Bits(b) => b.eliminate(pivot_cols, full),
        }
    }
}

/// Swaps the parts from column `from` on of the rows `r < s` of a
/// row-major matrix of the given width.
fn swap_rows<T>(entries: &mut [T], width: usize, r: usize, s: usize, from: usize) {
    debug_assert!(r < s);
    let (top, bottom) = entries.split_at_mut(s * width);
    top[r * width + from..(r + 1) * width].swap_with_slice(&mut bottom[from..width]);
}

impl<W: Lane> Dense<W> {
    fn zero(rows: usize, cols: usize) -> Self {
        Dense {
            cols,
            entries: vec![W::default(); rows * cols],
        }
    }
    fn set(&mut self, i: usize, j: usize, x: u32) {
        self.entries[i * self.cols + j] = W::wrap(x.into());
    }
    fn entry(&self, i: usize, j: usize) -> u32 {
        // Reduced, so below `p < 2^32`.
        Into::<u64>::into(self.entries[i * self.cols + j]) as u32
    }
    fn is_zero_from(&self, i: usize, from: usize) -> bool {
        let row = &self.entries[i * self.cols..(i + 1) * self.cols];
        row[from..].iter().all(|&x| x == W::default())
    }
    /// Gauss–Jordan elimination over `F_p` (see [`Rows::eliminate`]),
    /// starting from entries below `p`; on return with `full`, every entry
    /// is reduced below `p` again.
    ///
    /// For each pivot column `j`: a row `r` with `a[r][j] ≢ 0` is moved up
    /// and scaled to a leading `1`, then `(p − c) ·` it is added to every
    /// other row `i` (`c = a[i][j] mod p`), which clears column `j` there.
    /// Columns left of `j` are final (`0`, or a pivot's `1`), so only those
    /// right of `j` change, and of those only the columns up to the last
    /// non-zero entry of the pivot row (for `[A | I]`, the columns of the
    /// identity reached so far).
    ///
    /// **Deferred reduction.** The pivot row is reduced below `p` before it
    /// is used, so each step adds at most `(p − 1)²` to an entry, and an entry
    /// reduced below `p` and then updated `t` times is at most `(p − 1) + t
    /// (p − 1)²`. So the rows are reduced only every `batch` pivots (the
    /// largest `t` with that bound at most `W::MAX`), just before the update
    /// that could overflow, and `a[i][j]` alone when it is read (to find a
    /// pivot, and as `c`).
    fn eliminate(&mut self, field: PrimeField, pivot_cols: usize, full: bool) -> Vec<usize> {
        let (cols, a) = (self.cols, &mut self.entries);
        let mut pivots = Vec::new();
        if cols == 0 {
            return pivots;
        }
        let rows = a.len() / cols;
        let reducer = Reducer::new(field);
        let reduce = |x: W| W::wrap(reducer.reduce(x.into()));
        let batch = field.batch(W::MAX);
        debug_assert!(batch >= 1);
        // Updates since the rows were last reduced.
        let mut pending = 0;
        let mut pivot_row = vec![W::Narrow::default(); cols];
        for j in 0..pivot_cols {
            let r = pivots.len();
            if r == rows {
                break;
            }
            let Some(found) = (r..rows).find(|&i| {
                let x = &mut a[i * cols + j];
                *x = reduce(*x);
                *x != W::default()
            }) else {
                continue;
            };
            if found != r {
                swap_rows(a, cols, r, found, j);
            }
            let row = &mut a[r * cols..(r + 1) * cols];
            // `a[r][j]` was reduced by the search, and is not zero.
            let inv = u64::from(field.inv(Into::<u64>::into(row[j]) as u32));
            for (x, y) in row[j..].iter_mut().zip(&mut pivot_row[j..]) {
                // Both factors below `p`, so the product is below `2^64`.
                let scaled = reducer.reduce(reducer.reduce((*x).into()) * inv);
                (*x, *y) = (W::wrap(scaled), W::narrow(scaled));
            }
            // Its entry `j` is `1`, so there is a last non-zero.
            let zero = W::Narrow::default();
            let last = j + pivot_row[j..].iter().rposition(|&y| y != zero).unwrap_or(0);
            let pivot = &pivot_row[..=last];
            let reduce_first = pending == batch;
            let first = if full { 0 } else { r + 1 };
            for (i, row) in a.chunks_exact_mut(cols).enumerate().skip(first) {
                if i == r {
                    continue;
                }
                let (head, rest) = row.split_at_mut(j + 1);
                // All of them, as an entry past the pivot row's last non-zero
                // may have been updated before.
                if reduce_first {
                    rest.iter_mut().for_each(|x| *x = reduce(*x));
                }
                let c = reducer.reduce(head[j].into());
                head[j] = W::default();
                if c == 0 {
                    continue;
                }
                // `1 ≤ c < p`, so `p − c < p` is a reduced entry, and each
                // term below is at most `(p − 1)²`.
                let minus_c = W::from(W::narrow(u64::from(field.p) - c));
                for (x, &y) in rest.iter_mut().zip(&pivot[j + 1..]) {
                    *x += minus_c * W::from(y);
                }
            }
            pending = if reduce_first { 1 } else { pending + 1 };
            pivots.push(j);
        }
        if full {
            a.iter_mut().for_each(|x| *x = reduce(*x));
        }
        pivots
    }
}

impl Bits {
    fn set(&mut self, i: usize, j: usize) {
        self.bits[i * self.words + j / 64] |= 1 << (j % 64);
    }
    fn entry(&self, i: usize, j: usize) -> u32 {
        ((self.bits[i * self.words + j / 64] >> (j % 64)) & 1) as u32
    }
    fn is_zero_from(&self, i: usize, from: usize) -> bool {
        let row = &self.bits[i * self.words..(i + 1) * self.words];
        let (w, shift) = (from / 64, from % 64);
        row.get(w).is_none_or(|&x| x >> shift == 0)
            && row
                .get(w + 1..)
                .is_none_or(|rest| rest.iter().all(|&x| x == 0))
    }
    /// Gauss–Jordan elimination over `F_2` (see [`Rows::eliminate`]):
    /// adding the pivot row is an XOR, a word at a time, from the word of the
    /// pivot column to the last non-zero word of the pivot row.
    fn eliminate(&mut self, pivot_cols: usize, full: bool) -> Vec<usize> {
        let (words, a) = (self.words, &mut self.bits);
        let mut pivots = Vec::new();
        if words == 0 {
            return pivots;
        }
        let rows = a.len() / words;
        let mut pivot_row = vec![0u64; words];
        for j in 0..pivot_cols {
            let r = pivots.len();
            if r == rows {
                break;
            }
            let (w, bit) = (j / 64, 1u64 << (j % 64));
            let Some(found) = (r..rows).find(|&i| a[i * words + w] & bit != 0) else {
                continue;
            };
            if found != r {
                swap_rows(a, words, r, found, w);
            }
            pivot_row[w..].copy_from_slice(&a[r * words + w..(r + 1) * words]);
            // Its word `w` holds the pivot bit, so there is a last non-zero.
            let last = w + pivot_row[w..].iter().rposition(|&y| y != 0).unwrap_or(0);
            let pivot = &pivot_row[w..=last];
            let first = if full { 0 } else { r + 1 };
            for (i, row) in a.chunks_exact_mut(words).enumerate().skip(first) {
                if i != r && row[w] & bit != 0 {
                    for (x, &y) in row[w..].iter_mut().zip(pivot) {
                        *x ^= y;
                    }
                }
            }
            pivots.push(j);
        }
        pivots
    }
}

/// The RREF of a matrix: all its rows, reduced, and its pivot columns,
/// increasing, one per non-zero row (the first `rank` rows).
struct Echelon {
    rows: usize,
    reduced: Rows,
    pivots: Vec<usize>,
}

/// For each row `t` of `m`, a column `s_t` where `m` has `1` in row `t` and
/// `0` in every other row, or `None` if some row has none. Then `m` has the
/// identity at the columns `s_t`, so its rows are independent.
fn unit_columns(m: &Matrix) -> Option<Vec<usize>> {
    #[derive(Clone, Copy)]
    enum Column {
        Zero,
        Unit(usize),
        Other,
    }
    let mut columns = vec![Column::Zero; m.cols];
    for t in 0..m.rows {
        for (column, &x) in columns.iter_mut().zip(m.row(t)) {
            if x != 0 {
                *column = match *column {
                    Column::Zero if x == 1 => Column::Unit(t),
                    _ => Column::Other,
                };
            }
        }
    }
    let mut unit = vec![None; m.rows];
    for (j, column) in columns.iter().enumerate() {
        if let &Column::Unit(t) = column {
            unit[t].get_or_insert(j);
        }
    }
    unit.into_iter().collect()
}

/// For each column `t` of `m`, a row `s_t` of `m` that is the unit vector
/// `e_t`, or `None` if some column has none. Then `m` has the identity at
/// the rows `s_t`, so its columns are independent.
fn unit_rows(m: &Matrix) -> Option<Vec<usize>> {
    let mut unit = vec![None; m.cols];
    for i in 0..m.rows {
        let mut nonzero = m.row(i).iter().enumerate().filter(|&(_, &x)| x != 0);
        if let (Some((t, &1)), None) = (nonzero.next(), nonzero.next()) {
            unit[t].get_or_insert(i);
        }
    }
    unit.into_iter().collect()
}

/// The category of matrices over a prime field (see the module
/// documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MatrixCategory {
    field: PrimeField,
}

impl MatrixCategory {
    /// Matrices over `F_p` ([`Error::NotWellDefined`] unless `p` is prime).
    pub fn new(p: u32) -> Result<Self> {
        Ok(Self {
            field: PrimeField::new(p)?,
        })
    }
    pub fn field(&self) -> PrimeField {
        self.field
    }
    /// Whether to compute in `u32` lanes (see `NARROW_BATCH`).
    fn narrow(&self) -> bool {
        self.field.batch(u32::MAX.into()) >= NARROW_BATCH
    }
    /// The `rows × cols` matrix with these entries (row after row), each
    /// below `p`.
    pub fn matrix(&self, rows: usize, cols: usize, entries: Vec<u32>) -> Result<Matrix> {
        let len = rows.checked_mul(cols).ok_or(Error::TooLarge)?;
        if entries.len() != len {
            return Err(Error::WrongLength {
                what: "matrix entries",
                expected: len,
                actual: entries.len(),
            });
        }
        if let Some(index) = entries.iter().position(|&x| x >= self.field.p) {
            return Err(Error::OutOfRange {
                what: "matrix entry (not below p)",
                index,
            });
        }
        Ok(Matrix {
            rows,
            cols,
            entries,
        })
    }
    /// The matrix of integers `entries` reduced mod `p`.
    pub fn reduce(&self, rows: usize, cols: usize, entries: &[i64]) -> Result<Matrix> {
        self.matrix(
            rows,
            cols,
            entries.iter().map(|&x| self.field.reduce(x)).collect(),
        )
    }
    /// The Kronecker product `A ⊗ B`, an `(r r') × (c c')` matrix for `A`
    /// of `r × c` and `B` of `r' × c'`: entry `(i r' + k, j c' + l)` is
    /// `A[i][j] · B[k][l]` (pairs of indices numbered lexicographically).
    /// With rows as vectors, `(x ⊗ y) · (A ⊗ B) = (x · A) ⊗ (y · B)`.
    pub fn kronecker(&self, a: &Matrix, b: &Matrix) -> Result<Matrix> {
        let rows = a.rows.checked_mul(b.rows).ok_or(Error::TooLarge)?;
        let cols = a.cols.checked_mul(b.cols).ok_or(Error::TooLarge)?;
        rows.checked_mul(cols).ok_or(Error::TooLarge)?;
        let reducer = Reducer::new(self.field);
        let mut out = Matrix::zero(rows, cols);
        for i in 0..a.rows {
            for k in 0..b.rows {
                let row = out.row_mut(i * b.rows + k);
                for (j, &x) in a.row(i).iter().enumerate() {
                    if x == 0 {
                        continue;
                    }
                    let block = &mut row[j * b.cols..(j + 1) * b.cols];
                    for (o, &y) in block.iter_mut().zip(b.row(k)) {
                        // Both below `p < 2^32`, so the product fits.
                        *o = reducer.reduce(u64::from(x) * u64::from(y)) as u32;
                    }
                }
            }
        }
        Ok(out)
    }
    /// The rank of a matrix, by elimination below the pivots only.
    pub fn rank(&self, a: &Matrix) -> usize {
        let block = Block::Plain(a);
        let mut rows = Rows::new(self, &[block], a.rows, a.cols);
        rows.eliminate(self.field, a.cols, false).len()
    }

    /// `A · B` (for `A.cols = B.rows`), row by row: row `i` of the product
    /// is `Σ_l A[i][l] · B_l`.
    fn mul(&self, a: &Matrix, b: &Matrix) -> Matrix {
        debug_assert_eq!(a.cols, b.rows);
        if self.field.p == 2 {
            mul_bits(a, b)
        } else if self.narrow() {
            self.mul_dense::<u32>(a, b)
        } else {
            self.mul_dense::<u64>(a, b)
        }
    }
    /// The product accumulated in lanes `W` and reduced every `batch` terms,
    /// where that many products of entries below `p`, added to a reduced
    /// value, cannot overflow (`PrimeField::batch`).
    fn mul_dense<W: Lane>(&self, a: &Matrix, b: &Matrix) -> Matrix {
        let m = b.cols;
        let mut out = Matrix::zero(a.rows, m);
        if m == 0 {
            return out;
        }
        let reducer = Reducer::new(self.field);
        let batch = self.field.batch(W::MAX);
        debug_assert!(batch >= 1);
        let b_entries = W::narrow_entries(&b.entries);
        let mut acc = vec![W::default(); m];
        for (i, out_row) in out.entries.chunks_exact_mut(m).enumerate() {
            acc.fill(W::default());
            let mut pending = 0;
            for (&x, b_row) in a.row(i).iter().zip(b_entries.chunks_exact(m)) {
                if x == 0 {
                    continue;
                }
                if pending == batch {
                    acc.iter_mut()
                        .for_each(|s| *s = W::wrap(reducer.reduce((*s).into())));
                    pending = 0;
                }
                let x = W::from(W::narrow(x.into()));
                for (s, &y) in acc.iter_mut().zip(b_row) {
                    *s += x * W::from(y);
                }
                pending += 1;
            }
            for (o, &s) in out_row.iter_mut().zip(&acc) {
                // Below `p < 2^32`.
                *o = reducer.reduce(s.into()) as u32;
            }
        }
        out
    }

    /// The RREF of the blocks side by side, with pivots taken only in the
    /// first `pivot_cols` columns (all of them for the RREF itself; fewer
    /// to solve a system with the right-hand sides in the last columns).
    fn echelon(&self, blocks: &[Block<'_>], pivot_cols: usize) -> Echelon {
        let rows = blocks.first().map_or(0, |b| b.rows());
        let cols = blocks.iter().map(|b| b.cols()).sum();
        let mut reduced = Rows::new(self, blocks, rows, cols);
        let pivots = reduced.eliminate(self.field, pivot_cols, true);
        Echelon {
            rows,
            reduced,
            pivots,
        }
    }

    /// The canonical basis of `{z : A · z = 0}` for the matrix `A` of
    /// `block` (see the module documentation): the rows of a `(cols −
    /// rank) × cols` matrix, or with `as_columns` the columns of its
    /// transpose.
    fn null_space(&self, block: Block<'_>, as_columns: bool) -> Matrix {
        let cols = block.cols();
        let Echelon {
            reduced, pivots, ..
        } = self.echelon(&[block], cols);
        let free = complement(&pivots, cols);
        let k = free.len();
        // Entry `c` of basis vector `v`.
        let index = |v: usize, c: usize| if as_columns { c * k + v } else { v * cols + c };
        let mut basis = if as_columns {
            Matrix::zero(cols, k)
        } else {
            Matrix::zero(k, cols)
        };
        for (v, &j) in free.iter().enumerate() {
            basis.entries[index(v, j)] = 1;
            for (i, &pc) in pivots.iter().enumerate() {
                basis.entries[index(v, pc)] = self.field.neg(reduced.entry(i, j));
            }
        }
        basis
    }

    /// The solution `Z` of `M · Z = B`, `M` an `n × s` matrix, given the
    /// RREF of `[M | B]` with pivots among the `s` columns of `M`, or
    /// `None` if there is none: it is solvable iff the rows without a pivot
    /// are zero (also in `B`), and then the pivot variable of row `i` is
    /// `R[i][s + t]` in column `t`, the free variables `0`. That solution
    /// is canonical: two of them differ by null vectors of `M`, and a null
    /// vector that is `0` at the free variables is `0` (the canonical basis
    /// is the identity there). `Z` is `s × t`, or its transpose with
    /// `transposed`.
    fn read_solution(
        &self,
        echelon: &Echelon,
        s: usize,
        t: usize,
        transposed: bool,
    ) -> Option<Matrix> {
        let Echelon {
            rows,
            reduced,
            pivots,
        } = echelon;
        if (pivots.len()..*rows).any(|i| !reduced.is_zero_from(i, s)) {
            return None;
        }
        let mut z = if transposed {
            Matrix::zero(t, s)
        } else {
            Matrix::zero(s, t)
        };
        for (i, &pc) in pivots.iter().enumerate() {
            for c in 0..t {
                let x = reduced.entry(i, s + c);
                if transposed {
                    z.entries[c * s + pc] = x;
                } else {
                    z.entries[pc * t + c] = x;
                }
            }
        }
        Some(z)
    }
    /// The solution `Z` of `M · Z = B` with the free variables `0` (see
    /// [`Self::read_solution`]), or `None` if there is none. When `M` has
    /// the identity at some rows `S` (as a cokernel projection has), its
    /// columns are independent, so the solution is unique if it exists, and
    /// it can only be `B` at the rows `S`. As `M · Z` is `Z` at the rows
    /// `S`, a product checks it at the other rows. Otherwise, from the RREF
    /// of `[M | B]`.
    fn solve_right(&self, m: &Matrix, b: &Matrix) -> Option<Matrix> {
        debug_assert_eq!(m.rows, b.rows);
        if let Some(rows) = unit_rows(m) {
            let z = b.select_rows(&rows);
            let others = complement(&rows, m.rows);
            let solves = self.mul(&m.select_rows(&others), &z) == b.select_rows(&others);
            return solves.then_some(z);
        }
        let echelon = self.echelon(&[Block::Plain(m), Block::Plain(b)], m.cols);
        self.read_solution(&echelon, m.cols, b.cols, false)
    }
    /// The solution `X` of `X · M = Y` that `Mᵀ · Xᵀ = Yᵀ` gives, read off
    /// transposed: free variables `0`, that is, column `i` of `X` is zero
    /// when row `i` of `M` is a combination of the rows before it. When `M` has
    /// the identity at some columns `S` (as a kernel embedding has), its
    /// rows are independent, the solution is unique if it exists, and it
    /// can only be `Y` at the columns `S`; a product checks it at the other
    /// columns.
    fn solve_left(&self, m: &Matrix, y: &Matrix) -> Option<Matrix> {
        debug_assert_eq!(m.cols, y.cols);
        if let Some(columns) = unit_columns(m) {
            let x = y.select_columns(&columns);
            let others = complement(&columns, m.cols);
            let solves = self.mul(&x, &m.select_columns(&others)) == y.select_columns(&others);
            return solves.then_some(x);
        }
        let echelon = self.echelon(&[Block::Transposed(m), Block::Transposed(y)], m.rows);
        self.read_solution(&echelon, m.rows, y.rows, true)
    }

    /// `[tau_1 | … | tau_k]: test → Σ widths`, the morphism into a direct
    /// sum, after checking that `tau_i: test → widths[i]`.
    fn columns_side_by_side(
        &self,
        test: usize,
        widths: &[usize],
        tau: &[Matrix],
    ) -> Result<Matrix> {
        check_len("test morphisms", widths.len(), tau.len())?;
        if tau
            .iter()
            .zip(widths)
            .any(|(t, &w)| t.rows != test || t.cols != w)
        {
            return Err(Error::NotACone);
        }
        let total: usize = widths.iter().sum();
        let mut out = Matrix::zero(test, total);
        for i in 0..test {
            let mut offset = 0;
            let row = out.row_mut(i);
            for t in tau {
                row[offset..offset + t.cols].copy_from_slice(t.row(i));
                offset += t.cols;
            }
        }
        Ok(out)
    }
    /// `tau_1` over `…` over `tau_k`: `Σ heights → test`, the morphism out of
    /// a direct sum, after checking that `tau_i: heights[i] → test`.
    fn rows_stacked(&self, test: usize, heights: &[usize], tau: &[Matrix]) -> Result<Matrix> {
        check_len("test morphisms", heights.len(), tau.len())?;
        if tau
            .iter()
            .zip(heights)
            .any(|(t, &h)| t.cols != test || t.rows != h)
        {
            return Err(Error::NotACone);
        }
        let mut entries = Vec::with_capacity(heights.iter().sum::<usize>() * test);
        for t in tau {
            entries.extend_from_slice(&t.entries);
        }
        Ok(Matrix {
            rows: heights.iter().sum(),
            cols: test,
            entries,
        })
    }
    /// The summands of a direct sum, read off its projections (`vertex →
    /// n_i`) or its injections (`n_i → vertex`) and checked against its
    /// vertex.
    fn summands(&self, vertex: usize, legs: &[Matrix], projections: bool) -> Result<Vec<usize>> {
        let ends = |l: &Matrix| {
            if projections {
                (l.rows, l.cols)
            } else {
                (l.cols, l.rows)
            }
        };
        let dims: Vec<usize> = legs.iter().map(|l| ends(l).1).collect();
        if dims.iter().sum::<usize>() != vertex || legs.iter().any(|l| ends(l).0 != vertex) {
            return Err(Error::NotWellDefined("direct sum"));
        }
        Ok(dims)
    }

    // The derived constructions of `additive::derived`, with their block
    // matrices written down directly instead of assembled from direct sums
    // and products: the same matrices, so the same kernels and cokernels,
    // and the same errors, checked in the same order.

    /// `d = ⟨f_1 − f_i⟩_{i≥2}: A → B^{k−1}`, as `derived::differences`:
    /// [`Error::NotParallel`] for an empty or non-parallel family,
    /// [`Error::TooLarge`] if `(k − 1) · dim B` overflows.
    fn differences(&self, morphisms: &[Matrix]) -> Result<Matrix> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !self.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let (b, rest) = (first.cols, &morphisms[1..]);
        let mut d = Matrix::zero(first.rows, checked_sum(rest.iter().map(|f| f.cols))?);
        for (c, f) in rest.iter().enumerate() {
            for i in 0..first.rows {
                let block = &mut d.row_mut(i)[c * b..(c + 1) * b];
                for ((o, &x), &y) in block.iter_mut().zip(first.row(i)).zip(f.row(i)) {
                    *o = self.field.add(x, self.field.neg(y));
                }
            }
        }
        Ok(d)
    }
    /// `[f_1 − f_i]_{i≥2}: A^{k−1} → B`, as `derived::codifferences`: the
    /// differences stacked.
    fn codifferences(&self, morphisms: &[Matrix]) -> Result<Matrix> {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !self.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let height = checked_sum(morphisms[1..].iter().map(|f| f.rows))?;
        let mut entries = Vec::with_capacity(height * first.cols);
        for f in &morphisms[1..] {
            entries.extend(
                first
                    .entries
                    .iter()
                    .zip(&f.entries)
                    .map(|(&x, &y)| self.field.add(x, self.field.neg(y))),
            );
        }
        Ok(Matrix {
            rows: height,
            cols: first.cols,
            entries,
        })
    }
    /// For a cospan `f_i: A_i → B`, the dimensions `n_i` of the `A_i` and
    /// `d = ⟨π_1 ; f_1 − π_i ; f_i⟩_{i≥2}: ⊕ A_i → B^{k−1}`: in block row `1`
    /// it is `f_1` in every block column, in block row `i ≥ 2` it is `−f_i`
    /// in block column `i − 1` and `0` elsewhere (as `π_i ; f_i` is `f_i` in
    /// block row `i` and `0` elsewhere). The errors are those of
    /// `derived::cospan_difference`: [`Error::NotADiagram`] for an empty or
    /// not cospan, [`Error::TooLarge`] if `Σ n_i` or `(k − 1) · dim B`
    /// overflows.
    fn cospan_difference(&self, diagram: &[Matrix]) -> Result<(Vec<usize>, Matrix)> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        let b = first.cols;
        if diagram.iter().any(|f| f.cols != b) {
            return Err(Error::NotADiagram);
        }
        let sources: Vec<usize> = diagram.iter().map(|f| f.rows).collect();
        let height = checked_sum(sources.iter().copied())?;
        let rest = &diagram[1..];
        let mut d = Matrix::zero(height, checked_sum(rest.iter().map(|f| f.cols))?);
        let mut offset = first.rows;
        for (c, f) in rest.iter().enumerate() {
            let columns = c * b..(c + 1) * b;
            for i in 0..first.rows {
                d.row_mut(i)[columns.clone()].copy_from_slice(first.row(i));
            }
            for i in 0..f.rows {
                let block = &mut d.row_mut(offset + i)[columns.clone()];
                for (o, &x) in block.iter_mut().zip(f.row(i)) {
                    *o = self.field.neg(x);
                }
            }
            offset += f.rows;
        }
        Ok((sources, d))
    }
    /// For a span `f_i: A → B_i`, the dimensions `m_i` of the `B_i` and
    /// `d = [f_1 ; ι_1 − f_i ; ι_i]_{i≥2}: A^{k−1} → ⊕ B_i`, the dual of
    /// [`Self::cospan_difference`]: in block row `i − 1`, `f_1` in block
    /// column `1` and `−f_i` in block column `i`.
    fn span_difference(&self, diagram: &[Matrix]) -> Result<(Vec<usize>, Matrix)> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        let a = first.rows;
        if diagram.iter().any(|f| f.rows != a) {
            return Err(Error::NotADiagram);
        }
        let ranges: Vec<usize> = diagram.iter().map(|f| f.cols).collect();
        let width = checked_sum(ranges.iter().copied())?;
        let rest = &diagram[1..];
        let mut d = Matrix::zero(checked_sum(rest.iter().map(|f| f.rows))?, width);
        let mut offset = first.cols;
        for (c, f) in rest.iter().enumerate() {
            for i in 0..a {
                let row = d.row_mut(c * a + i);
                row[..first.cols].copy_from_slice(first.row(i));
                for (o, &x) in row[offset..offset + f.cols].iter_mut().zip(f.row(i)) {
                    *o = self.field.neg(x);
                }
            }
            offset += f.cols;
        }
        Ok((ranges, d))
    }
}

/// `Σ terms`, or [`Error::TooLarge`] if it overflows (as a direct sum of
/// these dimensions would report).
fn checked_sum(terms: impl IntoIterator<Item = usize>) -> Result<usize> {
    terms
        .into_iter()
        .try_fold(0usize, |s, n| s.checked_add(n))
        .ok_or(Error::TooLarge)
}

/// `A · B` over `F_2`: the rows of `B` packed into bits, and row `i` of the
/// product the XOR of the rows `l` with `A[i][l] = 1`.
fn mul_bits(a: &Matrix, b: &Matrix) -> Matrix {
    let m = b.cols;
    let words = m.div_ceil(64);
    let mut out = Matrix::zero(a.rows, m);
    if words == 0 {
        return out;
    }
    let mut packed = vec![0u64; b.rows * words];
    for (row, packed) in b
        .entries
        .chunks_exact(m)
        .zip(packed.chunks_exact_mut(words))
    {
        for (word, chunk) in packed.iter_mut().zip(row.chunks(64)) {
            // Entries of `F_2` are `0` or `1`.
            *word = chunk
                .iter()
                .enumerate()
                .fold(0, |w, (t, &x)| w | (u64::from(x) << t));
        }
    }
    let mut acc = vec![0u64; words];
    for (i, out_row) in out.entries.chunks_exact_mut(m).enumerate() {
        acc.fill(0);
        for (&x, row) in a.row(i).iter().zip(packed.chunks_exact(words)) {
            if x != 0 {
                for (s, &w) in acc.iter_mut().zip(row) {
                    *s ^= w;
                }
            }
        }
        for (chunk, &w) in out_row.chunks_mut(64).zip(&acc) {
            for (t, o) in chunk.iter_mut().enumerate() {
                *o = ((w >> t) & 1) as u32;
            }
        }
    }
    out
}

fn check_len(what: &'static str, expected: usize, actual: usize) -> Result<()> {
    if expected != actual {
        return Err(Error::WrongLength {
            what,
            expected,
            actual,
        });
    }
    Ok(())
}

impl Category for MatrixCategory {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        f.rows
    }
    fn range(&self, f: &Matrix) -> usize {
        f.cols
    }
    fn identity_morphism(&self, &a: &usize) -> Matrix {
        Matrix::identity(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if f.cols != g.rows {
            return Err(Error::NotComposable);
        }
        Ok(self.mul(f, g))
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, _: &usize) -> bool {
        true
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        f.rows.checked_mul(f.cols) == Some(f.entries.len())
            && f.entries.iter().all(|&x| x < self.field.p)
    }
}

impl FiniteHomSets for MatrixCategory {
    /// The `p^{ab}` matrices `a × b`, in lexicographic order of their
    /// entries (row after row, the last entry fastest).
    fn morphisms(&self, &a: &usize, &b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        let len = a.checked_mul(b).ok_or(Error::LimitExceeded { limit })?;
        let count = u32::try_from(len)
            .ok()
            .and_then(|e| (self.field.p as usize).checked_pow(e))
            .filter(|&n| n <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        let mut entries = vec![0u32; len];
        for _ in 0..count {
            out.push(Matrix {
                rows: a,
                cols: b,
                entries: entries.clone(),
            });
            // Advance the odometer, the last entry fastest.
            for x in entries.iter_mut().rev() {
                *x += 1;
                if *x < self.field.p {
                    break;
                }
                *x = 0;
            }
        }
        Ok(out)
    }
}

impl PreAdditive for MatrixCategory {
    fn zero_morphism(&self, &a: &usize, &b: &usize) -> Result<Matrix> {
        a.checked_mul(b).ok_or(Error::TooLarge)?;
        Ok(Matrix::zero(a, b))
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if !self.is_parallel(f, g) {
            return Err(Error::NotParallel);
        }
        Ok(Matrix {
            rows: f.rows,
            cols: f.cols,
            entries: f
                .entries
                .iter()
                .zip(&g.entries)
                .map(|(&x, &y)| self.field.add(x, y))
                .collect(),
        })
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        Ok(Matrix {
            rows: f.rows,
            cols: f.cols,
            entries: f.entries.iter().map(|&x| self.field.neg(x)).collect(),
        })
    }
    fn subtraction_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if !self.is_parallel(f, g) {
            return Err(Error::NotParallel);
        }
        Ok(Matrix {
            rows: f.rows,
            cols: f.cols,
            entries: f
                .entries
                .iter()
                .zip(&g.entries)
                .map(|(&x, &y)| self.field.add(x, self.field.neg(y)))
                .collect(),
        })
    }
    fn is_zero_for_morphisms(&self, f: &Matrix) -> Result<bool> {
        Ok(f.entries.iter().all(|&x| x == 0))
    }
}

impl HasZeroObject for MatrixCategory {
    fn zero_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_into_zero_object(&self, &a: &usize) -> Result<Matrix> {
        Ok(Matrix::zero(a, 0))
    }
    fn universal_morphism_from_zero_object(&self, &a: &usize) -> Result<Matrix> {
        Ok(Matrix::zero(0, a))
    }
}

impl HasDirectSums for MatrixCategory {
    /// `F_p^{n_1} ⊕ … ⊕ F_p^{n_k} = F_p^{Σ n_i}`, the summands one after
    /// another: `π_i` is the identity block at rows `o_i..o_i + n_i` (`o_i =
    /// Σ_{j<i} n_j`), and `ι_i = π_iᵀ`. Then `ι_i · π_j = δ_ij` and `Σ π_i ·
    /// ι_i` is the block-diagonal identity.
    fn direct_sum(&self, summands: &[usize]) -> Result<BiproductOf<Self>> {
        let total = checked_sum(summands.iter().copied())?;
        let mut offset = 0;
        let mut projections = Vec::with_capacity(summands.len());
        let mut injections = Vec::with_capacity(summands.len());
        for &n in summands {
            let mut pi = Matrix::zero(total, n);
            let mut iota = Matrix::zero(n, total);
            for i in 0..n {
                pi.entries[(offset + i) * n + i] = 1;
                iota.entries[i * total + offset + i] = 1;
            }
            projections.push(pi);
            injections.push(iota);
            offset += n;
        }
        Ok(Biproduct {
            vertex: total,
            projections,
            injections,
        })
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        &test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let widths = self.summands(sum.vertex, &sum.projections, true)?;
        self.columns_side_by_side(test, &widths, tau)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        &test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let heights = self.summands(sum.vertex, &sum.injections, false)?;
        self.rows_stacked(test, &heights, tau)
    }
}

impl HasKernels for MatrixCategory {
    /// The embedding has the canonical basis of `{x : x · A = 0}` as rows.
    fn kernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let embedding = self.null_space(Block::Transposed(f), false);
        Ok(Cone {
            vertex: embedding.rows,
            legs: vec![embedding],
        })
    }
    /// `u` with `u · ι = tau`, unique as the rows of `ι` are independent.
    fn kernel_lift(&self, f: &Matrix, kernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        check_len("kernel legs", 1, kernel.legs.len())?;
        let iota = &kernel.legs[0];
        if iota.cols != f.rows || iota.rows != kernel.vertex {
            return Err(Error::NotWellDefined("kernel cone"));
        }
        if tau.cols != f.rows || !self.is_zero_for_morphisms(&self.pre_compose(tau, f)?)? {
            return Err(Error::NotACone);
        }
        self.solve_left(iota, tau)
            .ok_or(Error::NotWellDefined("kernel cone"))
    }
}

impl HasCokernels for MatrixCategory {
    /// The projection has the canonical basis of `{z : A · z = 0}` as
    /// columns.
    fn cokernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let projection = self.null_space(Block::Plain(f), true);
        Ok(Cone {
            vertex: projection.cols,
            legs: vec![projection],
        })
    }
    /// `u` with `q · u = tau`, unique as the columns of `q` are independent.
    fn cokernel_colift(&self, f: &Matrix, cokernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        check_len("cokernel legs", 1, cokernel.legs.len())?;
        let q = &cokernel.legs[0];
        if q.rows != f.cols || q.cols != cokernel.vertex {
            return Err(Error::NotWellDefined("cokernel cocone"));
        }
        if tau.rows != f.cols || !self.is_zero_for_morphisms(&self.pre_compose(f, tau)?)? {
            return Err(Error::NotACone);
        }
        self.solve_right(q, tau)
            .ok_or(Error::NotWellDefined("cokernel cocone"))
    }
}

impl HasTerminalObject for MatrixCategory {
    fn terminal_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_into_terminal_object(&self, &t: &usize, &a: &usize) -> Result<Matrix> {
        if t != 0 {
            return Err(Error::NotWellDefined("terminal object"));
        }
        Ok(Matrix::zero(a, 0))
    }
}

impl HasInitialObject for MatrixCategory {
    fn initial_object(&self) -> Result<usize> {
        Ok(0)
    }
    fn universal_morphism_from_initial_object(&self, &i: &usize, &a: &usize) -> Result<Matrix> {
        if i != 0 {
            return Err(Error::NotWellDefined("initial object"));
        }
        Ok(Matrix::zero(0, a))
    }
}

impl HasDirectProducts for MatrixCategory {
    /// The direct sum with its projections.
    fn direct_product(&self, factors: &[usize]) -> Result<ConeOf<Self>> {
        let sum = self.direct_sum(factors)?;
        Ok(Cone {
            vertex: sum.vertex,
            legs: sum.projections,
        })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        &test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let widths = self.summands(product.vertex, &product.legs, true)?;
        self.columns_side_by_side(test, &widths, tau)
    }
}

impl HasCoproducts for MatrixCategory {
    /// The direct sum with its injections.
    fn coproduct(&self, cofactors: &[usize]) -> Result<ConeOf<Self>> {
        let sum = self.direct_sum(cofactors)?;
        Ok(Cone {
            vertex: sum.vertex,
            legs: sum.injections,
        })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        &test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let heights = self.summands(coproduct.vertex, &coproduct.legs, false)?;
        self.rows_stacked(test, &heights, tau)
    }
}

impl HasEqualizers for MatrixCategory {
    /// The kernel of `⟨f_1 − f_i⟩_{i≥2}` (`derived::equalizer`).
    fn equalizer(&self, morphisms: &[Matrix]) -> Result<ConeOf<Self>> {
        self.kernel(&self.differences(morphisms)?)
    }
    /// Its kernel lift (`derived::universal_morphism_into_equalizer`).
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Matrix],
        equalizer: &ConeOf<Self>,
        tau: &Matrix,
    ) -> Result<Matrix> {
        self.kernel_lift(&self.differences(morphisms)?, equalizer, tau)
    }
}

impl HasCoequalizers for MatrixCategory {
    /// The cokernel of `[f_1 − f_i]_{i≥2}` (`derived::coequalizer`).
    fn coequalizer(&self, morphisms: &[Matrix]) -> Result<ConeOf<Self>> {
        self.cokernel(&self.codifferences(morphisms)?)
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Matrix],
        coequalizer: &ConeOf<Self>,
        tau: &Matrix,
    ) -> Result<Matrix> {
        self.cokernel_colift(&self.codifferences(morphisms)?, coequalizer, tau)
    }
}

impl HasFiberProducts for MatrixCategory {
    /// The kernel of `⟨π_1 ; f_1 − π_i ; f_i⟩_{i≥2}` on `⊕ A_i`, with legs
    /// `ι ; π_i`, the column blocks of `ι` (`derived::fiber_product`).
    fn fiber_product(&self, diagram: &[Matrix]) -> Result<ConeOf<Self>> {
        let (sources, d) = self.cospan_difference(diagram)?;
        let kernel = self.kernel(&d)?;
        let iota = &kernel.legs[0];
        let mut offset = 0;
        let legs = sources
            .iter()
            .map(|&n| {
                offset += n;
                iota.column_block(offset - n, n)
            })
            .collect();
        Ok(Cone {
            vertex: kernel.vertex,
            legs,
        })
    }
    /// The kernel lift of `⟨tau_i⟩` through the embedding `⟨legs⟩`
    /// (`derived::universal_morphism_into_fiber_product`).
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Matrix],
        fiber_product: &ConeOf<Self>,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let (sources, d) = self.cospan_difference(diagram)?;
        let test = tau.first().map(|t| t.rows).ok_or(Error::NotACone)?;
        if tau.len() != diagram.len() || tau.iter().any(|t| t.rows != test) {
            return Err(Error::NotACone);
        }
        let iota =
            self.columns_side_by_side(fiber_product.vertex, &sources, &fiber_product.legs)?;
        let kernel = Cone {
            vertex: fiber_product.vertex,
            legs: vec![iota],
        };
        let into_sum = self.columns_side_by_side(test, &sources, tau)?;
        self.kernel_lift(&d, &kernel, &into_sum)
    }
}

impl HasPushouts for MatrixCategory {
    /// The cokernel of `[f_1 ; ι_1 − f_i ; ι_i]_{i≥2}` into `⊕ B_i`, with
    /// legs `ι_i ; q`, the row blocks of `q` (`derived::pushout`).
    fn pushout(&self, diagram: &[Matrix]) -> Result<ConeOf<Self>> {
        let (ranges, d) = self.span_difference(diagram)?;
        let cokernel = self.cokernel(&d)?;
        let q = &cokernel.legs[0];
        let mut offset = 0;
        let legs = ranges
            .iter()
            .map(|&m| {
                offset += m;
                q.row_block(offset - m, m)
            })
            .collect();
        Ok(Cone {
            vertex: cokernel.vertex,
            legs,
        })
    }
    /// The cokernel colift of `[tau_i]` through the projection `[legs]`
    /// (`derived::universal_morphism_from_pushout`).
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Matrix],
        pushout: &ConeOf<Self>,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let (ranges, d) = self.span_difference(diagram)?;
        let test = tau.first().map(|t| t.cols).ok_or(Error::NotACone)?;
        if tau.len() != diagram.len() || tau.iter().any(|t| t.cols != test) {
            return Err(Error::NotACone);
        }
        let q = self.rows_stacked(pushout.vertex, &ranges, &pushout.legs)?;
        let cokernel = Cone {
            vertex: pushout.vertex,
            legs: vec![q],
        };
        let from_sum = self.rows_stacked(test, &ranges, tau)?;
        self.cokernel_colift(&d, &cokernel, &from_sum)
    }
}

impl IsomorphismTests for MatrixCategory {
    /// `x ↦ x · A` is injective iff the rows of `A` are independent.
    fn is_monomorphism(&self, f: &Matrix) -> Result<bool> {
        Ok(self.rank(f) == f.rows)
    }
    /// Onto iff the rows span `F_p^cols`.
    fn is_epimorphism(&self, f: &Matrix) -> Result<bool> {
        Ok(self.rank(f) == f.cols)
    }
    fn is_isomorphism(&self, f: &Matrix) -> Result<bool> {
        Ok(f.rows == f.cols && self.rank(f) == f.rows)
    }
    /// The solution of `A · Z = I`, from the RREF of `[A | I]`.
    fn inverse(&self, f: &Matrix) -> Result<Matrix> {
        if f.rows != f.cols {
            return Err(Error::NotInvertible);
        }
        let echelon = self.echelon(&[Block::Plain(f), Block::Identity(f.rows)], f.cols);
        self.read_solution(&echelon, f.cols, f.rows, false)
            .ok_or(Error::NotInvertible)
    }
}

impl HasImages for MatrixCategory {
    /// The image of `x ↦ x · A` is the row space of `A`; its embedding is
    /// the `r × m` matrix of the non-zero rows `E_i` of the RREF. They carry
    /// the identity at the pivot columns `p_i`, so a vector `y` of the row
    /// space is `Σ_i y[p_i] E_i`: the coastriction is `A` restricted to the
    /// pivot columns.
    fn image_factorization(&self, f: &Matrix) -> Result<ImageFactorization<usize, Matrix>> {
        let Echelon {
            reduced, pivots, ..
        } = self.echelon(&[Block::Plain(f)], f.cols);
        let r = pivots.len();
        let mut embedding = Matrix::zero(r, f.cols);
        for i in 0..r {
            for (j, x) in embedding.row_mut(i).iter_mut().enumerate() {
                *x = reduced.entry(i, j);
            }
        }
        let mut coastriction = Matrix::zero(f.rows, r);
        for x in 0..f.rows {
            for (o, &pc) in coastriction.row_mut(x).iter_mut().zip(&pivots) {
                *o = f.entry(x, pc);
            }
        }
        Ok(ImageFactorization {
            image: r,
            coastriction,
            embedding,
        })
    }
}

impl HasLifts for MatrixCategory {
    /// `X` with `X · beta = alpha`.
    fn lift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        if alpha.cols != beta.cols {
            return Err(Error::NotADiagram);
        }
        Ok(self.solve_left(beta, alpha))
    }
    /// `Z` with `beta · Z = alpha`.
    fn colift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        if alpha.rows != beta.rows {
            return Err(Error::NotADiagram);
        }
        Ok(self.solve_right(beta, alpha))
    }
}

/// The transpose, an involution: `(A · B)ᵀ = Bᵀ · Aᵀ`, which is `(f ;
/// g)† = g† ; f†`. With it the Kronecker product is dagger symmetric
/// monoidal: `(A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ`, the associators and unitors are
/// identities and the braiding is a permutation matrix, orthogonal.
impl crate::duality::DaggerCategory for MatrixCategory {
    fn dagger(&self, f: &Matrix) -> Result<Matrix> {
        Ok(f.transpose())
    }
}
impl crate::duality::DaggerMonoidalCategory for MatrixCategory {}
impl crate::duality::DaggerSymmetricMonoidalCategory for MatrixCategory {}

/// `n* = n`, `ev: e_i ⊗ e_j ↦ δ_{ij}` (the `n² × 1` column with `1` at
/// rows `i n + i`) and `coev: 1 ↦ Σ_i e_i ⊗ e_i` (its transpose); the
/// snake `e_k ↦ Σ_i e_i ⊗ e_i ⊗ e_k ↦ Σ_i e_i δ_{ik} = e_k` holds, and so
/// does the other. The mate of `A` is `Aᵀ`: `e_j ↦ Σ_i e_j ⊗ e_i ⊗ e_i ↦ Σ_{i,
/// k} A[i][k] e_j ⊗ e_k ⊗ e_i ↦ Σ_i A[i][j] e_i`.
impl crate::duality::RigidMonoidalCategory for MatrixCategory {
    fn dual_on_objects(&self, &a: &usize) -> Result<usize> {
        Ok(a)
    }
    fn evaluation_for_dual(&self, &a: &usize) -> Result<Matrix> {
        Ok(self.coevaluation_for_dual(&a)?.transpose())
    }
    fn coevaluation_for_dual(&self, &a: &usize) -> Result<Matrix> {
        let n = a.checked_mul(a).ok_or(Error::TooLarge)?;
        let mut entries = vec![0u32; n];
        for i in 0..a {
            entries[i * a + i] = 1;
        }
        self.matrix(1, n, entries)
    }
    fn dual_on_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        Ok(f.transpose())
    }
}

/// The right duality data equal the left ones (`Σ_i e_i ⊗ e_i` is fixed by
/// the symmetry): this is the pivotal structure of the symmetry
/// ([`crate::CanonicalPivotal`]), and both traces are the trace of the
/// matrix, the dimension of `F_p^n` being `n mod p`.
impl crate::duality::PivotalCategory for MatrixCategory {
    fn right_evaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        crate::duality::RigidMonoidalCategory::evaluation_for_dual(self, a)
    }
    fn right_coevaluation_for_dual(&self, a: &usize) -> Result<Matrix> {
        crate::duality::RigidMonoidalCategory::coevaluation_for_dual(self, a)
    }
}
impl crate::duality::SphericalCategory for MatrixCategory {}

#[cfg(test)]
mod tests {
    use super::*;

    /// `a · b mod p`, by a division (`(p − 1)² < 2^64`).
    fn mul(f: PrimeField, a: u32, b: u32) -> u32 {
        (u64::from(a) * u64::from(b) % u64::from(f.p)) as u32
    }

    #[test]
    fn field_arithmetic() {
        assert!(PrimeField::new(1).is_err());
        assert!(PrimeField::new(91).is_err());
        let f = PrimeField::new(4_294_967_291).unwrap(); // the largest prime below 2^32
        for a in [1, 2, 3, 1 << 31, f.p - 1] {
            assert_eq!(mul(f, a, f.inv(a)), 1);
            assert_eq!(f.add(a, f.neg(a)), 0);
        }
        let f = PrimeField::new(7).unwrap();
        assert_eq!(f.reduce(-1), 6);
        assert_eq!(
            (1..7).map(|a| mul(f, a, f.inv(a))).collect::<Vec<_>>(),
            [1; 6]
        );
    }

    #[test]
    fn product_with_deferred_reduction() {
        // Over the largest prime below 2^32 a reduction is needed after
        // every term; compare with the product reduced at every step.
        let c = MatrixCategory::new(4_294_967_291).unwrap();
        let p = c.field.p;
        let a = c
            .matrix(2, 3, vec![p - 1, p - 2, 5, 7, p - 1, p - 1])
            .unwrap();
        let b = c
            .matrix(3, 2, vec![p - 1, 3, p - 1, p - 1, 11, p - 3])
            .unwrap();
        let product = c.pre_compose(&a, &b).unwrap();
        for i in 0..2 {
            for j in 0..2 {
                let expected = (0..3).fold(0, |s, l| {
                    c.field.add(s, mul(c.field, a.entry(i, l), b.entry(l, j)))
                });
                assert_eq!(product.entry(i, j), expected);
            }
        }
    }

    /// Barrett reduction agrees with `%` at the ends of the range, and the
    /// batch is the largest that cannot overflow.
    #[test]
    fn barrett_reduction_and_batches() {
        for p in [2, 3, 257, 65_521, 2_147_483_647, 4_294_967_291] {
            let field = PrimeField::new(p).unwrap();
            let reducer = Reducer::new(field);
            let p = u64::from(p);
            for x in [
                0,
                1,
                p - 1,
                p,
                p + 1,
                2 * p - 1,
                p * p - 1,
                u64::MAX - 1,
                u64::MAX,
            ]
            .into_iter()
            .chain((0..1000).map(|k| u64::MAX / 1000 * k + k))
            {
                assert_eq!(reducer.reduce(x), x % p, "{x} mod {p}");
            }
            let (p, square) = (u128::from(p), u128::from((p - 1) * (p - 1)));
            for max in [u64::MAX, u32::MAX.into()] {
                let t = field.batch(max) as u128;
                let max = u128::from(max);
                assert!(t == 0 || p - 1 + t * square <= max);
                assert!(p - 1 + (t + 1) * square > max);
            }
        }
        let batch = |p, max| PrimeField::new(p).unwrap().batch(max);
        assert_eq!(batch(4_294_967_291, u64::MAX), 1);
        assert_eq!(batch(2_147_483_647, u64::MAX), 4);
        assert_eq!(batch(257, u32::MAX.into()), 65_535);
        assert_eq!(batch(65_521, u32::MAX.into()), 1);
        assert_eq!(batch(65_537, u32::MAX.into()), 0);
        // The narrow lanes stop between 16 381 and the next prime.
        assert!(MatrixCategory::new(16_381).unwrap().narrow());
        assert!(!MatrixCategory::new(16_411).unwrap().narrow());
    }
}
