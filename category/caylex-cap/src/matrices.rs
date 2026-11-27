//! The category of finite-dimensional vector spaces over a prime field
//! `F_p`, skeletal: the object `n` is `F_p^n`, a morphism `n → m` is an `n
//! × m` matrix (CAP's `MatrixCategory`). It is abelian; kernels and
//! cokernels are computed by Gaussian elimination, and the finite limits
//! and colimits are derived from them and from direct sums
//! ([`crate::additive::derived`]).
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
//! equal outputs, whichever way they are computed.
//!
//! **Costs.** Products take `O(n k m)` field operations, eliminations
//! `O(r · rows · cols)` for rank `r`; arithmetic is on `u64`, with the
//! reduction of a product deferred while the accumulator cannot overflow.
use crate::additive::{
    Biproduct, BiproductOf, HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive,
    derived,
};
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use crate::structure::{HasImages, HasLifts, ImageFactorization};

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
    pub(crate) fn mul(self, a: u32, b: u32) -> u32 {
        // `(p − 1)² < 2^64`.
        (u64::from(a) * u64::from(b) % u64::from(self.p)) as u32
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
}

fn is_prime(p: u32) -> bool {
    if p < 2 {
        return false;
    }
    let p = u64::from(p);
    (2..).take_while(|d| d * d <= p).all(|d| p % d != 0)
}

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
}

/// The category of matrices over a prime field (see the module
/// documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MatrixCategory {
    field: PrimeField,
}

/// The RREF of a matrix: the reduced matrix and its pivot columns,
/// increasing, one per non-zero row (the first `rank` rows).
struct Echelon {
    reduced: Matrix,
    pivots: Vec<usize>,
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
    /// The rank of a matrix.
    pub fn rank(&self, a: &Matrix) -> usize {
        self.echelon(a.clone(), a.cols).pivots.len()
    }

    /// `A · B` (for `A.cols = B.rows`), row by row: row `i` of the product
    /// is `Σ_l A[i][l] · B_l`, accumulated in `u64` and reduced every
    /// `batch` terms, where `batch` products of entries below `p` added to a
    /// reduced value cannot overflow.
    fn mul(&self, a: &Matrix, b: &Matrix) -> Matrix {
        debug_assert_eq!(a.cols, b.rows);
        let (n, m) = (a.rows, b.cols);
        let p = u64::from(self.field.p);
        let square = (p - 1) * (p - 1);
        // `square = 0` only for `p = 1`, which is not prime.
        let batch = (u64::MAX - (p - 1))
            .checked_div(square)
            .map_or(usize::MAX, |b| usize::try_from(b).unwrap_or(usize::MAX));
        let mut out = Matrix::zero(n, m);
        let mut acc = vec![0u64; m];
        for i in 0..n {
            acc.fill(0);
            let mut pending = 0;
            for (l, &x) in a.row(i).iter().enumerate() {
                if x == 0 {
                    continue;
                }
                if pending == batch {
                    acc.iter_mut().for_each(|s| *s %= p);
                    pending = 0;
                }
                let x = u64::from(x);
                for (s, &y) in acc.iter_mut().zip(&b.entries[l * m..(l + 1) * m]) {
                    *s += x * u64::from(y);
                }
                pending += 1;
            }
            for (o, &s) in out.row_mut(i).iter_mut().zip(&acc) {
                *o = (s % p) as u32;
            }
        }
        out
    }

    /// The RREF of `m`, with pivots taken only in the first `pivot_cols`
    /// columns (all of them for the RREF itself; fewer to solve a system
    /// with the right-hand sides in the last columns). Gauss–Jordan: for
    /// each column, a row with a non-zero entry there is moved up, scaled
    /// to a leading `1`, and subtracted from every other row.
    fn echelon(&self, mut m: Matrix, pivot_cols: usize) -> Echelon {
        let f = self.field;
        let cols = m.cols;
        let mut pivots = Vec::new();
        let mut scratch = vec![0u32; cols];
        for j in 0..pivot_cols {
            let r = pivots.len();
            if r == m.rows {
                break;
            }
            let Some(found) = (r..m.rows).find(|&i| m.entries[i * cols + j] != 0) else {
                continue;
            };
            if found != r {
                for t in j..cols {
                    m.entries.swap(found * cols + t, r * cols + t);
                }
            }
            let inv = f.inv(m.entries[r * cols + j]);
            for x in &mut m.row_mut(r)[j..] {
                *x = f.mul(*x, inv);
            }
            scratch[j..].copy_from_slice(&m.row(r)[j..]);
            for i in 0..m.rows {
                let c = m.entries[i * cols + j];
                if i == r || c == 0 {
                    continue;
                }
                let minus_c = f.neg(c);
                for (x, &y) in m.row_mut(i)[j..].iter_mut().zip(&scratch[j..]) {
                    if y != 0 {
                        *x = f.add(*x, f.mul(minus_c, y));
                    }
                }
            }
            pivots.push(j);
        }
        Echelon { reduced: m, pivots }
    }

    /// The canonical basis of `{z : A · z = 0}` (see the module
    /// documentation), as the rows of a `(cols − rank) × cols` matrix.
    fn null_space_rows(&self, a: &Matrix) -> Matrix {
        let Echelon { reduced, pivots } = self.echelon(a.clone(), a.cols);
        let cols = a.cols;
        let mut is_pivot = vec![false; cols];
        for &j in &pivots {
            is_pivot[j] = true;
        }
        let free: Vec<usize> = (0..cols).filter(|&j| !is_pivot[j]).collect();
        let mut basis = Matrix::zero(free.len(), cols);
        for (v, &j) in free.iter().enumerate() {
            let row = basis.row_mut(v);
            row[j] = 1;
            for (i, &pc) in pivots.iter().enumerate() {
                row[pc] = self.field.neg(reduced.entry(i, j));
            }
        }
        basis
    }

    /// The solution `Z` of `M · Z = B` with the free variables `0`, or
    /// `None` if there is none: the RREF of `[M | B]` with pivots among the
    /// columns of `M`; it is solvable iff the rows without a pivot are zero
    /// (also in `B`), and then the pivot variable of row `i` is `R[i][s +
    /// t]` in column `t`.
    fn solve_right(&self, m: &Matrix, b: &Matrix) -> Option<Matrix> {
        debug_assert_eq!(m.rows, b.rows);
        let (s, t) = (m.cols, b.cols);
        let mut augmented = Matrix::zero(m.rows, s + t);
        for i in 0..m.rows {
            let row = augmented.row_mut(i);
            row[..s].copy_from_slice(m.row(i));
            row[s..].copy_from_slice(b.row(i));
        }
        let Echelon { reduced, pivots } = self.echelon(augmented, s);
        let rank = pivots.len();
        if (rank..reduced.rows).any(|i| reduced.row(i)[s..].iter().any(|&x| x != 0)) {
            return None;
        }
        let mut z = Matrix::zero(s, t);
        for (i, &pc) in pivots.iter().enumerate() {
            z.row_mut(pc).copy_from_slice(&reduced.row(i)[s..]);
        }
        Some(z)
    }
    /// The solution `X` of `X · M = Y`, from `Mᵀ · Xᵀ = Yᵀ`.
    fn solve_left(&self, m: &Matrix, y: &Matrix) -> Option<Matrix> {
        self.solve_right(&m.transpose(), &y.transpose())
            .map(|x| x.transpose())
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
        let total = summands
            .iter()
            .try_fold(0usize, |s, &n| s.checked_add(n))
            .ok_or(Error::TooLarge)?;
        let mut offset = 0;
        let mut projections = Vec::with_capacity(summands.len());
        let mut injections = Vec::with_capacity(summands.len());
        for &n in summands {
            let mut pi = Matrix::zero(total, n);
            for i in 0..n {
                pi.entries[(offset + i) * n + i] = 1;
            }
            injections.push(pi.transpose());
            projections.push(pi);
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
        let embedding = self.null_space_rows(&f.transpose());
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
        let projection = self.null_space_rows(f).transpose();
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
    /// The kernel of `⟨f_1 − f_i⟩_{i≥2}`.
    fn equalizer(&self, morphisms: &[Matrix]) -> Result<ConeOf<Self>> {
        derived::equalizer(self, morphisms)
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[Matrix],
        equalizer: &ConeOf<Self>,
        tau: &Matrix,
    ) -> Result<Matrix> {
        derived::universal_morphism_into_equalizer(self, morphisms, equalizer, tau)
    }
}

impl HasCoequalizers for MatrixCategory {
    /// The cokernel of `[f_1 − f_i]_{i≥2}`.
    fn coequalizer(&self, morphisms: &[Matrix]) -> Result<ConeOf<Self>> {
        derived::coequalizer(self, morphisms)
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[Matrix],
        coequalizer: &ConeOf<Self>,
        tau: &Matrix,
    ) -> Result<Matrix> {
        derived::universal_morphism_from_coequalizer(self, morphisms, coequalizer, tau)
    }
}

impl HasFiberProducts for MatrixCategory {
    /// The kernel of `⟨π_1 ; f_1 − π_i ; f_i⟩_{i≥2}` on `⊕ A_i`.
    fn fiber_product(&self, diagram: &[Matrix]) -> Result<ConeOf<Self>> {
        derived::fiber_product(self, diagram)
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[Matrix],
        fiber_product: &ConeOf<Self>,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        derived::universal_morphism_into_fiber_product(self, diagram, fiber_product, tau)
    }
}

impl HasPushouts for MatrixCategory {
    /// The cokernel of `[f_1 ; ι_1 − f_i ; ι_i]_{i≥2}` into `⊕ B_i`.
    fn pushout(&self, diagram: &[Matrix]) -> Result<ConeOf<Self>> {
        derived::pushout(self, diagram)
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[Matrix],
        pushout: &ConeOf<Self>,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        derived::universal_morphism_from_pushout(self, diagram, pushout, tau)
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
    /// The solution of `A · Z = I`.
    fn inverse(&self, f: &Matrix) -> Result<Matrix> {
        if f.rows != f.cols {
            return Err(Error::NotInvertible);
        }
        self.solve_right(f, &Matrix::identity(f.rows))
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
        let Echelon { reduced, pivots } = self.echelon(f.clone(), f.cols);
        let r = pivots.len();
        let embedding = Matrix {
            rows: r,
            cols: f.cols,
            entries: reduced.entries[..r * f.cols].to_vec(),
        };
        let mut coastriction = Matrix::zero(f.rows, r);
        for x in 0..f.rows {
            for (i, &pc) in pivots.iter().enumerate() {
                coastriction.entries[x * r + i] = f.entry(x, pc);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_arithmetic() {
        assert!(PrimeField::new(1).is_err());
        assert!(PrimeField::new(91).is_err());
        let f = PrimeField::new(4_294_967_291).unwrap(); // the largest prime below 2^32
        for a in [1, 2, 3, 1 << 31, f.p - 1] {
            assert_eq!(f.mul(a, f.inv(a)), 1);
            assert_eq!(f.add(a, f.neg(a)), 0);
        }
        let f = PrimeField::new(7).unwrap();
        assert_eq!(f.reduce(-1), 6);
        assert_eq!(
            (1..7).map(|a| f.mul(a, f.inv(a))).collect::<Vec<_>>(),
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
                    c.field.add(s, c.field.mul(a.entry(i, l), b.entry(l, j)))
                });
                assert_eq!(product.entry(i, j), expected);
            }
        }
    }
}
