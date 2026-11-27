//! Every operation of [`MatrixCategory`] against a reference: a copy of
//! the algorithms of commit e852848 (row-by-row Gauss–Jordan with a
//! reduction mod `p` after every operation, lifts through two transposes,
//! the derived limits through direct sums and products), rebuilt on the
//! public API as the category [`Reference`]. Its products are the textbook
//! triple loop, which gives the same values as e852848's deferred
//! reduction. The derived limits of the reference are those of
//! [`derived`], which e852848 used.
//!
//! The results must be equal, not only isomorphic: the bases are
//! canonical. The inputs are random over `p ∈ {2, 3, 5, 257, 16 381, 2^31
//! − 1, 4 294 967 291}`: bits for `2`; `u32` lanes for `3` to `16 381`, the
//! last with a reduction every 16 updates; `u64` lanes for the last two,
//! with a reduction every four and every update. The shapes go from empty
//! to a few words of bits wide, the matrices are uniform, of low rank,
//! sparse, zero, or with entries next to `p` (the largest products), and
//! the error cases are compared too.
use caylex_cap::additive::derived;
use caylex_cap::{
    Biproduct, BiproductOf, Category, Cone, ConeOf, Error, FiniteHomSets, HasCoequalizers,
    HasCokernels, HasCoproducts, HasDirectProducts, HasDirectSums, HasEqualizers, HasFiberProducts,
    HasImages, HasInitialObject, HasKernels, HasLifts, HasPushouts, HasTerminalObject,
    ImageFactorization, IsomorphismTests, Matrix, MatrixCategory, PreAdditive, Result,
};

const PRIMES: [u32; 7] = [2, 3, 5, 257, 16_381, 2_147_483_647, 4_294_967_291];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
    fn dim(&mut self, max: usize) -> usize {
        self.below(max as u64 + 1) as usize
    }
    /// A random entry of `F_p`.
    fn entry(&mut self, p: u32) -> u32 {
        // Two draws, as one has only 31 bits.
        ((self.next() << 31 | self.next()) % u64::from(p)) as u32
    }
    /// A matrix of one of several kinds: uniform, of low rank, sparse,
    /// zero, or with entries among `0, 1, p − 2, p − 1`.
    fn matrix(&mut self, r: &Reference, rows: usize, cols: usize) -> Matrix {
        let p = r.p;
        match self.below(6) {
            0 | 1 => self.uniform(r, rows, cols),
            2 => {
                let rank = self.dim(rows.min(cols));
                self.low_rank(r, rows, cols, rank)
            }
            3 => {
                let entries = (0..rows * cols)
                    .map(|_| if self.below(5) == 0 { self.entry(p) } else { 0 })
                    .collect();
                r.make(rows, cols, entries)
            }
            4 => r.zero(rows, cols),
            _ => {
                let extreme = [0, 1, p - 1, p.saturating_sub(2)];
                let entries = (0..rows * cols)
                    .map(|_| extreme[self.below(4) as usize])
                    .collect();
                r.make(rows, cols, entries)
            }
        }
    }
    fn uniform(&mut self, r: &Reference, rows: usize, cols: usize) -> Matrix {
        let entries = (0..rows * cols).map(|_| self.entry(r.p)).collect();
        r.make(rows, cols, entries)
    }
    /// A matrix of rank at most `rank`, a product through `F_p^rank`.
    fn low_rank(&mut self, r: &Reference, rows: usize, cols: usize, rank: usize) -> Matrix {
        let a = self.uniform(r, rows, rank);
        let b = self.uniform(r, rank, cols);
        r.product(&a, &b)
    }
}

/// The matrices of e852848 (see the crate documentation of this test).
#[derive(Clone, Copy, Debug)]
struct Reference {
    c: MatrixCategory,
    p: u32,
}

impl Reference {
    fn new(p: u32) -> Self {
        Self {
            c: MatrixCategory::new(p).unwrap(),
            p,
        }
    }
    fn make(&self, rows: usize, cols: usize, entries: Vec<u32>) -> Matrix {
        self.c.matrix(rows, cols, entries).unwrap()
    }
    fn zero(&self, rows: usize, cols: usize) -> Matrix {
        self.make(rows, cols, vec![0; rows * cols])
    }
    fn identity(&self, n: usize) -> Matrix {
        let mut e = vec![0; n * n];
        for i in 0..n {
            e[i * n + i] = 1;
        }
        self.make(n, n, e)
    }
    fn add(&self, a: u32, b: u32) -> u32 {
        ((u64::from(a) + u64::from(b)) % u64::from(self.p)) as u32
    }
    fn neg(&self, a: u32) -> u32 {
        if a == 0 { 0 } else { self.p - a }
    }
    fn mul(&self, a: u32, b: u32) -> u32 {
        (u64::from(a) * u64::from(b) % u64::from(self.p)) as u32
    }
    /// `a^{p−2}` (Fermat), independent of the crate's Euclid.
    fn inv(&self, a: u32) -> u32 {
        let (mut base, mut e, mut out) = (a, self.p - 2, 1);
        while e > 0 {
            if e & 1 == 1 {
                out = self.mul(out, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        out
    }
    fn product(&self, a: &Matrix, b: &Matrix) -> Matrix {
        let (n, k, m) = (a.rows(), a.cols(), b.cols());
        let mut e = vec![0; n * m];
        for i in 0..n {
            for j in 0..m {
                e[i * m + j] = (0..k).fold(0, |s, l| {
                    self.add(s, self.mul(a.entry(i, l), b.entry(l, j)))
                });
            }
        }
        self.make(n, m, e)
    }
    /// e852848's `echelon`, on the entries of a `rows × cols` matrix.
    fn echelon(
        &self,
        rows: usize,
        cols: usize,
        mut m: Vec<u32>,
        pivot_cols: usize,
    ) -> (Vec<u32>, Vec<usize>) {
        let mut pivots = Vec::new();
        for j in 0..pivot_cols {
            let r = pivots.len();
            if r == rows {
                break;
            }
            let Some(found) = (r..rows).find(|&i| m[i * cols + j] != 0) else {
                continue;
            };
            if found != r {
                for t in j..cols {
                    m.swap(found * cols + t, r * cols + t);
                }
            }
            let inv = self.inv(m[r * cols + j]);
            for t in j..cols {
                m[r * cols + t] = self.mul(m[r * cols + t], inv);
            }
            let pivot_row = m[r * cols..(r + 1) * cols].to_vec();
            for i in 0..rows {
                let c = m[i * cols + j];
                if i == r || c == 0 {
                    continue;
                }
                let minus_c = self.neg(c);
                for t in j..cols {
                    m[i * cols + t] = self.add(m[i * cols + t], self.mul(minus_c, pivot_row[t]));
                }
            }
            pivots.push(j);
        }
        (m, pivots)
    }
    fn null_space_rows(&self, a: &Matrix) -> Matrix {
        let cols = a.cols();
        let (reduced, pivots) = self.echelon(a.rows(), cols, a.entries().to_vec(), cols);
        let free: Vec<usize> = (0..cols).filter(|j| !pivots.contains(j)).collect();
        let mut basis = vec![0; free.len() * cols];
        for (v, &j) in free.iter().enumerate() {
            basis[v * cols + j] = 1;
            for (i, &pc) in pivots.iter().enumerate() {
                basis[v * cols + pc] = self.neg(reduced[i * cols + j]);
            }
        }
        self.make(free.len(), cols, basis)
    }
    fn solve_right(&self, m: &Matrix, b: &Matrix) -> Option<Matrix> {
        let (s, t) = (m.cols(), b.cols());
        let mut augmented = Vec::with_capacity(m.rows() * (s + t));
        for i in 0..m.rows() {
            augmented.extend_from_slice(m.row(i));
            augmented.extend_from_slice(b.row(i));
        }
        let (reduced, pivots) = self.echelon(m.rows(), s + t, augmented, s);
        let row = |i: usize| &reduced[i * (s + t)..(i + 1) * (s + t)];
        if (pivots.len()..m.rows()).any(|i| row(i)[s..].iter().any(|&x| x != 0)) {
            return None;
        }
        let mut z = vec![0; s * t];
        for (i, &pc) in pivots.iter().enumerate() {
            z[pc * t..(pc + 1) * t].copy_from_slice(&row(i)[s..]);
        }
        Some(self.make(s, t, z))
    }
    fn solve_left(&self, m: &Matrix, y: &Matrix) -> Option<Matrix> {
        self.solve_right(&m.transpose(), &y.transpose())
            .map(|x| x.transpose())
    }
    fn rank(&self, a: &Matrix) -> usize {
        self.echelon(a.rows(), a.cols(), a.entries().to_vec(), a.cols())
            .1
            .len()
    }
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
            .any(|(t, &w)| t.rows() != test || t.cols() != w)
        {
            return Err(Error::NotACone);
        }
        let total: usize = widths.iter().sum();
        let mut out = Vec::with_capacity(test * total);
        for i in 0..test {
            for t in tau {
                out.extend_from_slice(t.row(i));
            }
        }
        Ok(self.make(test, total, out))
    }
    fn rows_stacked(&self, test: usize, heights: &[usize], tau: &[Matrix]) -> Result<Matrix> {
        check_len("test morphisms", heights.len(), tau.len())?;
        if tau
            .iter()
            .zip(heights)
            .any(|(t, &h)| t.cols() != test || t.rows() != h)
        {
            return Err(Error::NotACone);
        }
        let entries = tau
            .iter()
            .flat_map(|t| t.entries().iter().copied())
            .collect();
        Ok(self.make(heights.iter().sum(), test, entries))
    }
    fn summands(&self, vertex: usize, legs: &[Matrix], projections: bool) -> Result<Vec<usize>> {
        let ends = |l: &Matrix| {
            if projections {
                (l.rows(), l.cols())
            } else {
                (l.cols(), l.rows())
            }
        };
        let dims: Vec<usize> = legs.iter().map(|l| ends(l).1).collect();
        if dims.iter().sum::<usize>() != vertex || legs.iter().any(|l| ends(l).0 != vertex) {
            return Err(Error::NotWellDefined("direct sum"));
        }
        Ok(dims)
    }
    fn lift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        if alpha.cols() != beta.cols() {
            return Err(Error::NotADiagram);
        }
        Ok(self.solve_left(beta, alpha))
    }
    fn colift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        if alpha.rows() != beta.rows() {
            return Err(Error::NotADiagram);
        }
        Ok(self.solve_right(beta, alpha))
    }
    fn inverse(&self, f: &Matrix) -> Result<Matrix> {
        if f.rows() != f.cols() {
            return Err(Error::NotInvertible);
        }
        self.solve_right(f, &self.identity(f.rows()))
            .ok_or(Error::NotInvertible)
    }
    fn image_factorization(&self, f: &Matrix) -> ImageFactorization<usize, Matrix> {
        let (reduced, pivots) = self.echelon(f.rows(), f.cols(), f.entries().to_vec(), f.cols());
        let r = pivots.len();
        let embedding = self.make(r, f.cols(), reduced[..r * f.cols()].to_vec());
        let coastriction = (0..f.rows())
            .flat_map(|x| pivots.iter().map(move |&pc| f.entry(x, pc)))
            .collect();
        ImageFactorization {
            image: r,
            coastriction: self.make(f.rows(), r, coastriction),
            embedding,
        }
    }
    fn is_mono_epi_iso(&self, f: &Matrix) -> (bool, bool, bool) {
        let rank = self.rank(f);
        (
            rank == f.rows(),
            rank == f.cols(),
            f.rows() == f.cols() && rank == f.rows(),
        )
    }
    fn terminal(&self, t: usize, a: usize) -> Result<Matrix> {
        if t != 0 {
            return Err(Error::NotWellDefined("terminal object"));
        }
        Ok(self.zero(a, 0))
    }
    fn initial(&self, i: usize, a: usize) -> Result<Matrix> {
        if i != 0 {
            return Err(Error::NotWellDefined("initial object"));
        }
        Ok(self.zero(0, a))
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

impl Category for Reference {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        f.rows()
    }
    fn range(&self, f: &Matrix) -> usize {
        f.cols()
    }
    fn identity_morphism(&self, &a: &usize) -> Matrix {
        self.identity(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if f.cols() != g.rows() {
            return Err(Error::NotComposable);
        }
        Ok(self.product(f, g))
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, _: &usize) -> bool {
        true
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.c.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for Reference {
    fn morphisms(&self, &a: &usize, &b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        let len = a.checked_mul(b).ok_or(Error::LimitExceeded { limit })?;
        let count = u32::try_from(len)
            .ok()
            .and_then(|e| (self.p as usize).checked_pow(e))
            .filter(|&n| n <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut out = Vec::with_capacity(count);
        let mut entries = vec![0u32; len];
        for _ in 0..count {
            out.push(self.make(a, b, entries.clone()));
            for x in entries.iter_mut().rev() {
                *x += 1;
                if *x < self.p {
                    break;
                }
                *x = 0;
            }
        }
        Ok(out)
    }
}

impl PreAdditive for Reference {
    fn zero_morphism(&self, &a: &usize, &b: &usize) -> Result<Matrix> {
        a.checked_mul(b).ok_or(Error::TooLarge)?;
        Ok(self.zero(a, b))
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if !self.is_parallel(f, g) {
            return Err(Error::NotParallel);
        }
        let e = f
            .entries()
            .iter()
            .zip(g.entries())
            .map(|(&x, &y)| self.add(x, y))
            .collect();
        Ok(self.make(f.rows(), f.cols(), e))
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        let e = f.entries().iter().map(|&x| self.neg(x)).collect();
        Ok(self.make(f.rows(), f.cols(), e))
    }
    fn subtraction_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if !self.is_parallel(f, g) {
            return Err(Error::NotParallel);
        }
        let e = f
            .entries()
            .iter()
            .zip(g.entries())
            .map(|(&x, &y)| self.add(x, self.neg(y)))
            .collect();
        Ok(self.make(f.rows(), f.cols(), e))
    }
    fn is_zero_for_morphisms(&self, f: &Matrix) -> Result<bool> {
        Ok(f.entries().iter().all(|&x| x == 0))
    }
}

impl HasDirectSums for Reference {
    fn direct_sum(&self, summands: &[usize]) -> Result<BiproductOf<Self>> {
        let total = summands
            .iter()
            .try_fold(0usize, |s, &n| s.checked_add(n))
            .ok_or(Error::TooLarge)?;
        let mut offset = 0;
        let (mut projections, mut injections) = (Vec::new(), Vec::new());
        for &n in summands {
            let mut pi = vec![0; total * n];
            for i in 0..n {
                pi[(offset + i) * n + i] = 1;
            }
            let pi = self.make(total, n, pi);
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

impl HasKernels for Reference {
    fn kernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let embedding = self.null_space_rows(&f.transpose());
        Ok(Cone {
            vertex: embedding.rows(),
            legs: vec![embedding],
        })
    }
    fn kernel_lift(&self, f: &Matrix, kernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        check_len("kernel legs", 1, kernel.legs.len())?;
        let iota = &kernel.legs[0];
        if iota.cols() != f.rows() || iota.rows() != kernel.vertex {
            return Err(Error::NotWellDefined("kernel cone"));
        }
        if tau.cols() != f.rows() || !self.is_zero_for_morphisms(&self.pre_compose(tau, f)?)? {
            return Err(Error::NotACone);
        }
        self.solve_left(iota, tau)
            .ok_or(Error::NotWellDefined("kernel cone"))
    }
}

impl HasCokernels for Reference {
    fn cokernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let projection = self.null_space_rows(f).transpose();
        Ok(Cone {
            vertex: projection.cols(),
            legs: vec![projection],
        })
    }
    fn cokernel_colift(&self, f: &Matrix, cokernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        check_len("cokernel legs", 1, cokernel.legs.len())?;
        let q = &cokernel.legs[0];
        if q.rows() != f.cols() || q.cols() != cokernel.vertex {
            return Err(Error::NotWellDefined("cokernel cocone"));
        }
        if tau.rows() != f.cols() || !self.is_zero_for_morphisms(&self.pre_compose(f, tau)?)? {
            return Err(Error::NotACone);
        }
        self.solve_right(q, tau)
            .ok_or(Error::NotWellDefined("cokernel cocone"))
    }
}

/// The category under test and its reference over `F_p`.
fn both(p: u32) -> (MatrixCategory, Reference) {
    (MatrixCategory::new(p).unwrap(), Reference::new(p))
}

/// A random invertible `n × n` matrix: an upper unitriangular one times a
/// lower one, with random non-zero diagonal.
fn invertible(rng: &mut Rng, r: &Reference, n: usize) -> Matrix {
    let mut upper = vec![0; n * n];
    let mut lower = vec![0; n * n];
    for i in 0..n {
        for j in 0..n {
            if i < j {
                upper[i * n + j] = rng.entry(r.p);
            } else if i > j {
                lower[i * n + j] = rng.entry(r.p);
            } else {
                upper[i * n + j] = 1;
                lower[i * n + j] = 1 + rng.entry(r.p - 1);
            }
        }
    }
    r.product(&r.make(n, n, upper), &r.make(n, n, lower))
}

/// Shapes to try: random small ones, the empty ones, and a few that cross
/// one or two 64-bit words.
fn shapes(rng: &mut Rng, count: usize, max: usize) -> Vec<(usize, usize)> {
    let mut out = vec![(0, 0), (0, 3), (3, 0), (1, 1), (65, 3), (3, 65), (70, 130)];
    out.extend((0..count).map(|_| (rng.dim(max), rng.dim(max))));
    out
}

#[test]
fn products_ranks_and_isomorphism_tests() {
    let mut rng = Rng(1);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 25, 9) {
            let k = if n > 60 || m > 60 { 67 } else { rng.dim(9) };
            let a = rng.matrix(&r, n, k);
            let b = rng.matrix(&r, k, m);
            assert_eq!(c.pre_compose(&a, &b), r.pre_compose(&a, &b), "p = {p}");
            assert_eq!(
                c.pre_compose(&a, &a.transpose()),
                r.pre_compose(&a, &a.transpose())
            );
            if k != n {
                assert_eq!(c.pre_compose(&a, &a), Err(Error::NotComposable));
            }
            for f in [&a, &b] {
                assert_eq!(c.rank(f), r.rank(f), "p = {p}, {f:?}");
                let (mono, epi, iso) = r.is_mono_epi_iso(f);
                assert_eq!(c.is_monomorphism(f), Ok(mono));
                assert_eq!(c.is_epimorphism(f), Ok(epi));
                assert_eq!(c.is_isomorphism(f), Ok(iso));
            }
        }
        // Long sums of the largest products, past every batch.
        let a = r.make(3, 40, vec![p - 1; 120]);
        let b = r.make(40, 2, vec![p - 1; 80]);
        assert_eq!(c.pre_compose(&a, &b), r.pre_compose(&a, &b));
    }
}

#[test]
fn kernels_cokernels_and_their_lifts() {
    let mut rng = Rng(2);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 30, 8) {
            let f = rng.matrix(&r, n, m);
            let k = c.kernel(&f).unwrap();
            assert_eq!(k, r.kernel(&f).unwrap(), "p = {p}, {f:?}");
            let q = c.cokernel(&f).unwrap();
            assert_eq!(q, r.cokernel(&f).unwrap(), "p = {p}, {f:?}");
            let t = rng.dim(4);
            // Through the kernel, zero, and (usually) not killed by `f`.
            let through = r.product(&rng.uniform(&r, t, k.vertex), &k.legs[0]);
            let other = rng.uniform(&r, t, n);
            for tau in [through, r.zero(t, n), other] {
                assert_eq!(c.kernel_lift(&f, &k, &tau), r.kernel_lift(&f, &k, &tau));
                // Another basis of the kernel (no identity at any columns,
                // as a rule), and a part of it.
                let g = invertible(&mut rng, &r, k.vertex);
                let other_basis = Cone {
                    vertex: k.vertex,
                    legs: vec![r.product(&g, &k.legs[0])],
                };
                assert_eq!(
                    c.kernel_lift(&f, &other_basis, &tau),
                    r.kernel_lift(&f, &other_basis, &tau)
                );
                if k.vertex > 0 {
                    let iota = &k.legs[0];
                    let part = r.make(k.vertex - 1, n, iota.entries()[n..].to_vec());
                    let part = Cone {
                        vertex: k.vertex - 1,
                        legs: vec![part],
                    };
                    assert_eq!(
                        c.kernel_lift(&f, &part, &tau),
                        r.kernel_lift(&f, &part, &tau)
                    );
                }
            }
            let through = r.product(&q.legs[0], &rng.uniform(&r, q.vertex, t));
            let other = rng.uniform(&r, m, t);
            for tau in [through, r.zero(m, t), other] {
                assert_eq!(
                    c.cokernel_colift(&f, &q, &tau),
                    r.cokernel_colift(&f, &q, &tau)
                );
                let g = invertible(&mut rng, &r, q.vertex);
                let other_basis = Cone {
                    vertex: q.vertex,
                    legs: vec![r.product(&q.legs[0], &g)],
                };
                assert_eq!(
                    c.cokernel_colift(&f, &other_basis, &tau),
                    r.cokernel_colift(&f, &other_basis, &tau)
                );
            }
            // Malformed cones and test morphisms.
            let wrong = rng.uniform(&r, t, n + 1);
            assert_eq!(c.kernel_lift(&f, &k, &wrong), r.kernel_lift(&f, &k, &wrong));
            let two = Cone {
                vertex: k.vertex,
                legs: vec![k.legs[0].clone(), k.legs[0].clone()],
            };
            assert_eq!(
                c.kernel_lift(&f, &two, &wrong),
                r.kernel_lift(&f, &two, &wrong)
            );
            let shifted = Cone {
                vertex: k.vertex + 1,
                legs: k.legs.clone(),
            };
            assert_eq!(
                c.kernel_lift(&f, &shifted, &wrong),
                r.kernel_lift(&f, &shifted, &wrong)
            );
            let wrong = rng.uniform(&r, m + 1, t);
            assert_eq!(
                c.cokernel_colift(&f, &q, &wrong),
                r.cokernel_colift(&f, &q, &wrong)
            );
            let none = Cone {
                vertex: q.vertex,
                legs: vec![],
            };
            assert_eq!(
                c.cokernel_colift(&f, &none, &wrong),
                r.cokernel_colift(&f, &none, &wrong)
            );
            let shifted = Cone {
                vertex: q.vertex + 1,
                legs: q.legs.clone(),
            };
            assert_eq!(
                c.cokernel_colift(&f, &shifted, &wrong),
                r.cokernel_colift(&f, &shifted, &wrong)
            );
        }
    }
}

#[test]
fn lifts_colifts_inverses_and_images() {
    let mut rng = Rng(3);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 30, 7) {
            let k = if n > 60 || m > 60 { 66 } else { rng.dim(7) };
            // `X · beta = alpha`, with `alpha` through `beta` or not.
            let beta = rng.matrix(&r, k, m);
            let through = r.product(&rng.uniform(&r, n, k), &beta);
            let other = rng.matrix(&r, n, m);
            for alpha in [&through, &other] {
                assert_eq!(c.lift(alpha, &beta), r.lift(alpha, &beta), "p = {p}");
            }
            // `beta` with the identity at some columns (a kernel embedding).
            let embedding = c.kernel(&rng.matrix(&r, m, k)).unwrap().legs.remove(0);
            let through = r.product(&rng.uniform(&r, n, embedding.rows()), &embedding);
            for alpha in [&through, &other] {
                assert_eq!(c.lift(alpha, &embedding), r.lift(alpha, &embedding));
            }
            // `beta · Z = alpha`.
            let beta = rng.matrix(&r, n, k);
            let through = r.product(&beta, &rng.uniform(&r, k, m));
            for alpha in [&through, &other] {
                assert_eq!(c.colift(alpha, &beta), r.colift(alpha, &beta), "p = {p}");
            }
            let projection = c.cokernel(&rng.matrix(&r, k, n)).unwrap().legs.remove(0);
            let through = r.product(&projection, &rng.uniform(&r, projection.cols(), m));
            for alpha in [&through, &other] {
                assert_eq!(c.colift(alpha, &projection), r.colift(alpha, &projection));
            }
            // `beta` is `n × k`: no lift of a matrix of `k + 1` columns, no
            // colift of one of `n + 1` rows.
            let wrong = rng.matrix(&r, n + 1, k + 1);
            assert_eq!(c.lift(&wrong, &beta), Err(Error::NotADiagram));
            assert_eq!(c.lift(&wrong, &beta), r.lift(&wrong, &beta));
            assert_eq!(c.colift(&wrong, &beta), Err(Error::NotADiagram));
            assert_eq!(c.colift(&wrong, &beta), r.colift(&wrong, &beta));
            // Inverses of invertible, random and non-square matrices.
            let g = invertible(&mut rng, &r, n);
            for f in [&g, &rng.matrix(&r, n, n), &other] {
                assert_eq!(c.inverse(f), r.inverse(f), "p = {p}, {f:?}");
            }
            let f = rng.matrix(&r, n, m);
            assert_eq!(
                c.image_factorization(&f).unwrap(),
                r.image_factorization(&f)
            );
            assert_eq!(derived::image(&c, &f), derived::image(&r, &f));
        }
    }
}

#[test]
fn equalizers_and_coequalizers() {
    let mut rng = Rng(4);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 20, 6) {
            let f = rng.matrix(&r, n, m);
            let family: Vec<Matrix> = (0..3)
                .map(|_| {
                    // Often equal to `f` on a subspace: `f + (low rank)`.
                    let rank = rng.dim(2);
                    r.addition_for_morphisms(&f, &rng.low_rank(&r, n, m, rank))
                        .unwrap()
                })
                .collect();
            for k in 1..=3 {
                let family = &family[..k];
                let e = c.equalizer(family);
                assert_eq!(e, derived::equalizer(&r, family), "p = {p}");
                let e = e.unwrap();
                let t = rng.dim(3);
                let through = r.product(&rng.uniform(&r, t, e.vertex), &e.legs[0]);
                for tau in [through, rng.uniform(&r, t, n), rng.uniform(&r, t, n + 1)] {
                    assert_eq!(
                        c.universal_morphism_into_equalizer(family, &e, &tau),
                        derived::universal_morphism_into_equalizer(&r, family, &e, &tau)
                    );
                }
                let q = c.coequalizer(family);
                assert_eq!(q, derived::coequalizer(&r, family), "p = {p}");
                let q = q.unwrap();
                let through = r.product(&q.legs[0], &rng.uniform(&r, q.vertex, t));
                for tau in [through, rng.uniform(&r, m, t), rng.uniform(&r, m + 1, t)] {
                    assert_eq!(
                        c.universal_morphism_from_coequalizer(family, &q, &tau),
                        derived::universal_morphism_from_coequalizer(&r, family, &q, &tau)
                    );
                }
            }
            let not_parallel = [f.clone(), rng.matrix(&r, n, m + 1)];
            for family in [&not_parallel[..], &[]] {
                assert_eq!(c.equalizer(family), Err(Error::NotParallel));
                assert_eq!(c.equalizer(family), derived::equalizer(&r, family));
                assert_eq!(c.coequalizer(family), derived::coequalizer(&r, family));
            }
        }
    }
}

#[test]
fn fiber_products_and_pushouts() {
    let mut rng = Rng(5);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 20, 6) {
            // A cospan into `m` and a span out of `n`, of up to three.
            let cospan: Vec<Matrix> = (0..3)
                .map(|_| {
                    let rows = if m > 60 { 3 } else { rng.dim(5) };
                    rng.matrix(&r, rows, m)
                })
                .collect();
            let span: Vec<Matrix> = (0..3)
                .map(|_| {
                    let cols = if n > 60 { 3 } else { rng.dim(5) };
                    rng.matrix(&r, n, cols)
                })
                .collect();
            for k in 1..=3 {
                let (cospan, span) = (&cospan[..k], &span[..k]);
                let fp = c.fiber_product(cospan);
                assert_eq!(fp, derived::fiber_product(&r, cospan), "p = {p}");
                let fp = fp.unwrap();
                let t = rng.dim(3);
                let u = rng.uniform(&r, t, fp.vertex);
                let through: Vec<Matrix> = fp.legs.iter().map(|l| r.product(&u, l)).collect();
                let other: Vec<Matrix> = cospan
                    .iter()
                    .map(|f| rng.uniform(&r, t, f.rows()))
                    .collect();
                let wide: Vec<Matrix> = cospan
                    .iter()
                    .map(|f| rng.uniform(&r, t, f.rows() + 1))
                    .collect();
                for tau in [&through[..], &other, &wide, &through[1..], &[]] {
                    assert_eq!(
                        c.universal_morphism_into_fiber_product(cospan, &fp, tau),
                        derived::universal_morphism_into_fiber_product(&r, cospan, &fp, tau)
                    );
                }
                let fewer = Cone {
                    vertex: fp.vertex,
                    legs: fp.legs[1..].to_vec(),
                };
                assert_eq!(
                    c.universal_morphism_into_fiber_product(cospan, &fewer, &through),
                    derived::universal_morphism_into_fiber_product(&r, cospan, &fewer, &through)
                );
                let po = c.pushout(span);
                assert_eq!(po, derived::pushout(&r, span), "p = {p}");
                let po = po.unwrap();
                let u = rng.uniform(&r, po.vertex, t);
                let through: Vec<Matrix> = po.legs.iter().map(|l| r.product(l, &u)).collect();
                let other: Vec<Matrix> =
                    span.iter().map(|f| rng.uniform(&r, f.cols(), t)).collect();
                let tall: Vec<Matrix> = span
                    .iter()
                    .map(|f| rng.uniform(&r, f.cols() + 1, t))
                    .collect();
                for tau in [&through[..], &other, &tall, &through[1..], &[]] {
                    assert_eq!(
                        c.universal_morphism_from_pushout(span, &po, tau),
                        derived::universal_morphism_from_pushout(&r, span, &po, tau)
                    );
                }
                let shifted = Cone {
                    vertex: po.vertex + 1,
                    legs: po.legs.clone(),
                };
                assert_eq!(
                    c.universal_morphism_from_pushout(span, &shifted, &through),
                    derived::universal_morphism_from_pushout(&r, span, &shifted, &through)
                );
            }
            // Not a cospan or a span, and empty diagrams.
            let bad = [cospan[0].clone(), rng.matrix(&r, 2, m + 1)];
            assert_eq!(c.fiber_product(&bad), derived::fiber_product(&r, &bad));
            assert_eq!(c.fiber_product(&[]), derived::fiber_product(&r, &[]));
            let bad = [span[0].clone(), rng.matrix(&r, n + 1, 2)];
            assert_eq!(c.pushout(&bad), derived::pushout(&r, &bad));
            assert_eq!(c.pushout(&[]), derived::pushout(&r, &[]));
            assert_eq!(
                c.universal_morphism_into_fiber_product(
                    &[],
                    &Cone {
                        vertex: 0,
                        legs: vec![]
                    },
                    &[]
                ),
                Err(Error::NotADiagram)
            );
        }
    }
}

#[test]
fn direct_sums_products_and_coproducts() {
    let mut rng = Rng(6);
    for p in PRIMES {
        let (c, r) = both(p);
        for summands in [vec![], vec![0], vec![3], vec![2, 0, 1], vec![1, 70, 2]] {
            let sum = c.direct_sum(&summands).unwrap();
            assert_eq!(sum, r.direct_sum(&summands).unwrap());
            assert_eq!(
                c.direct_product(&summands).unwrap(),
                Cone {
                    vertex: sum.vertex,
                    legs: sum.projections.clone()
                }
            );
            assert_eq!(
                c.coproduct(&summands).unwrap(),
                Cone {
                    vertex: sum.vertex,
                    legs: sum.injections.clone()
                }
            );
            let t = rng.dim(3);
            let into: Vec<Matrix> = summands.iter().map(|&n| rng.matrix(&r, t, n)).collect();
            let from: Vec<Matrix> = summands.iter().map(|&n| rng.matrix(&r, n, t)).collect();
            let product = c.direct_product(&summands).unwrap();
            let coproduct = c.coproduct(&summands).unwrap();
            for tau in [&into[..], &from, &into[summands.len().min(1)..]] {
                assert_eq!(
                    c.universal_morphism_into_direct_sum(&sum, &t, tau),
                    r.universal_morphism_into_direct_sum(&sum, &t, tau)
                );
                assert_eq!(
                    c.universal_morphism_from_direct_sum(&sum, &t, tau),
                    r.universal_morphism_from_direct_sum(&sum, &t, tau)
                );
                assert_eq!(
                    c.universal_morphism_into_direct_product(&product, &t, tau),
                    r.universal_morphism_into_direct_sum(&sum, &t, tau)
                );
                assert_eq!(
                    c.universal_morphism_from_coproduct(&coproduct, &t, tau),
                    r.universal_morphism_from_direct_sum(&sum, &t, tau)
                );
            }
            // A direct sum whose vertex does not match its legs.
            let wrong = Biproduct {
                vertex: sum.vertex + 1,
                ..sum.clone()
            };
            assert_eq!(
                c.universal_morphism_into_direct_sum(&wrong, &t, &into),
                Err(Error::NotWellDefined("direct sum"))
            );
            assert_eq!(
                c.universal_morphism_from_direct_sum(&wrong, &t, &from),
                r.universal_morphism_from_direct_sum(&wrong, &t, &from)
            );
        }
        assert_eq!(c.direct_sum(&[usize::MAX, 1]), Err(Error::TooLarge));
    }
}

#[test]
fn hom_sets_zero_objects_and_group_structure() {
    let mut rng = Rng(7);
    for p in [2, 3, 5] {
        let (c, r) = both(p);
        for (a, b) in [(0, 0), (0, 2), (2, 0), (1, 1), (1, 3), (2, 2), (3, 2)] {
            assert_eq!(c.morphisms(&a, &b, 1 << 12), r.morphisms(&a, &b, 1 << 12));
            assert_eq!(c.morphisms(&a, &b, 8), r.morphisms(&a, &b, 8));
        }
        assert_eq!(
            c.morphisms(&usize::MAX, &2, 8),
            r.morphisms(&usize::MAX, &2, 8)
        );
    }
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m) in shapes(&mut rng, 10, 5) {
            let (f, g) = (rng.matrix(&r, n, m), rng.matrix(&r, n, m));
            let h = rng.matrix(&r, m, n + 1);
            assert_eq!(
                c.addition_for_morphisms(&f, &g),
                r.addition_for_morphisms(&f, &g)
            );
            assert_eq!(
                c.subtraction_for_morphisms(&f, &g),
                r.subtraction_for_morphisms(&f, &g)
            );
            assert_eq!(c.addition_for_morphisms(&f, &h), Err(Error::NotParallel));
            assert_eq!(c.subtraction_for_morphisms(&f, &h), Err(Error::NotParallel));
            assert_eq!(
                c.additive_inverse_for_morphisms(&f),
                r.additive_inverse_for_morphisms(&f)
            );
            assert_eq!(c.is_zero_for_morphisms(&f), r.is_zero_for_morphisms(&f));
            assert_eq!(c.zero_morphism(&n, &m), r.zero_morphism(&n, &m));
            assert_eq!(c.identity_morphism(&n), r.identity_morphism(&n));
            assert_eq!(
                c.universal_morphism_into_terminal_object(&0, &n),
                r.terminal(0, n)
            );
            assert_eq!(
                c.universal_morphism_into_terminal_object(&1, &n),
                r.terminal(1, n)
            );
            assert_eq!(
                c.universal_morphism_from_initial_object(&0, &n),
                r.initial(0, n)
            );
            assert_eq!(
                c.universal_morphism_from_initial_object(&2, &n),
                r.initial(2, n)
            );
            assert!(c.is_well_defined_morphism(&f));
        }
        assert_eq!(c.zero_morphism(&usize::MAX, &2), Err(Error::TooLarge));
        assert_eq!(c.terminal_object(), Ok(0));
        assert_eq!(c.initial_object(), Ok(0));
    }
}

/// Larger eliminations: many pivots (past the batch of deferred
/// reductions), rows of several words over `F_2` (the largest shape is for
/// it alone, as the reference would take most of a debug run on it), and
/// the derived constructions on them.
#[test]
fn larger_eliminations() {
    let mut rng = Rng(8);
    for p in PRIMES {
        let (c, r) = both(p);
        for (n, m, rank) in [
            (40, 40, 40),
            (40, 40, 23),
            (30, 140, 30),
            (140, 30, 17),
            (129, 129, 128),
        ] {
            // Only the `129 × 129` shape.
            let largest = n.min(m) > 64;
            if largest && p != 2 {
                continue;
            }
            let f = if rank == n.min(m) && n == m {
                invertible(&mut rng, &r, n)
            } else {
                rng.low_rank(&r, n, m, rank)
            };
            assert_eq!(c.rank(&f), r.rank(&f));
            assert_eq!(c.kernel(&f), r.kernel(&f), "p = {p}, {n} × {m}");
            assert_eq!(c.cokernel(&f), r.cokernel(&f), "p = {p}, {n} × {m}");
            assert_eq!(c.inverse(&f), r.inverse(&f));
            assert_eq!(
                c.image_factorization(&f).unwrap(),
                r.image_factorization(&f)
            );
            let x = rng.uniform(&r, 5, n);
            let alpha = r.product(&x, &f);
            assert_eq!(c.lift(&alpha, &f), r.lift(&alpha, &f));
            let y = rng.uniform(&r, m, 5);
            let gamma = r.product(&f, &y);
            assert_eq!(c.colift(&gamma, &f), r.colift(&gamma, &f));
            if largest {
                continue;
            }
            let pair = [f, rng.low_rank(&r, n, m, rank / 2)];
            assert_eq!(c.equalizer(&pair), derived::equalizer(&r, &pair));
            assert_eq!(c.fiber_product(&pair), derived::fiber_product(&r, &pair));
            assert_eq!(c.pushout(&pair), derived::pushout(&r, &pair));
        }
    }
}
