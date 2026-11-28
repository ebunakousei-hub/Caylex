//! Chain complexes over matrices.
//!
//! - The category of complexes by definition: category and preadditive
//!   axioms, kernels, cokernels and direct sums against test objects that
//!   detect isomorphisms; the homology functors.
//! - Known answers: the simplicial chain complexes of the circle, the disk,
//!   the sphere `S²`, the torus, the projective plane (Betti numbers `(1,
//!   1, 1)` over `F_2`, `(1, 0, 0)` over `F_3`) and `S³`, also in windows
//!   of negative degrees; the long exact sequence of the pairs (disk,
//!   circle) and (projective plane, projective line), whose connecting
//!   morphism is zero over `F_2` and not over `F_3`; the snake lemma on a
//!   two-term example.
//! - Against linear algebra written here (Gaussian elimination over `F_p`,
//!   independent of the crate), on random complexes: `dim H_k = dim C_k −
//!   rank d_k − rank d_{k+1}` and the Euler characteristic; the homology of
//!   random chain maps (functor, additive); the long exact sequence of
//!   random subcomplexes and their quotients (exact by ranks); the
//!   naturality of the connecting morphism for `A ⊆ A' ⊆ B`, and its
//!   independence of the lift of step 1.
//! - Regressions of the audit (2026-11-28; fa69d4b panicked, overflowed or
//!   answered for these inputs): complexes of another window or category,
//!   the index of a degree outside the window, windows past `i64::MAX`,
//!   the lengths reported for a wrong number of differentials, a listing of
//!   chain maps over a long window, the errors of the connecting morphism
//!   (a category whose lifts fail).
use caylex_cap::additive::derived;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::{
    BiproductOf, Category, ConeOf, Error, FiniteHomSets, HasCokernels, HasDirectSums, HasKernels,
    HasLifts, HasZeroObject, IsomorphismTests, Matrix, MatrixCategory, PreAdditive, Result, check,
};

const LIMIT: usize = 1 << 16;

fn m(c: &MatrixCategory, rows: usize, cols: usize, entries: &[i64]) -> Matrix {
    c.reduce(rows, cols, entries).unwrap()
}

/// Over `F_p` in degrees `0, 1`: the complexes `F[0]`, `F[1]` and `D = (F
/// –id→ F)`, which detect isomorphisms (`Hom(F[0], X) ≅ X_0`, `Hom(D, X) ≅
/// X_1`; `Hom(X, F[1]) ≅ X_1*`, `Hom(X, D) ≅ X_0*`).
fn small(
    p: u32,
) -> (
    ChainComplexes<MatrixCategory>,
    Vec<ChainComplex<MatrixCategory>>,
) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, 2).unwrap();
    let f0 = ch.complex(vec![1, 0], vec![m(&c, 0, 1, &[])]).unwrap();
    let f1 = ch.complex(vec![0, 1], vec![m(&c, 1, 0, &[])]).unwrap();
    let d = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[1])]).unwrap();
    let zero_d = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
    (ch, vec![f0, f1, d, zero_d])
}

#[test]
fn the_category_of_complexes() {
    let (ch, objects) = small(2);
    let tests = &objects[..3];
    check::category_axioms(&ch, &objects, LIMIT).unwrap();
    check::preadditive_axioms(&ch, &objects, LIMIT).unwrap();
    check::direct_sum(&ch, &[objects[2].clone(), objects[3].clone()], tests, LIMIT).unwrap();
    for a in &objects {
        for b in &objects {
            for f in ch.morphisms(a, b, LIMIT).unwrap() {
                check::kernel(&ch, &f, tests, LIMIT).unwrap();
                check::cokernel(&ch, &f, tests, LIMIT).unwrap();
            }
        }
    }
    let z = ch.zero_object().unwrap();
    assert_eq!(z.objects(), &[0, 0]);
    // A non-complex and a non-chain map are refused.
    let c = *ch.category();
    let three = ChainComplexes::new(c, 0, 3).unwrap();
    assert!(
        three
            .complex(vec![1, 1, 1], vec![m(&c, 1, 1, &[1]), m(&c, 1, 1, &[1])])
            .is_err()
    );
    let (f0, d) = (&objects[0], &objects[2]);
    assert!(
        ch.chain_map(d, f0, vec![m(&c, 1, 1, &[1]), m(&c, 1, 0, &[])])
            .is_err()
    );
}

/// The circle (boundary of a triangle) and the disk (the filled triangle):
/// vertices `v_0, v_1, v_2`, edges `e_0 = v_0 → v_1`, `e_1 = v_1 → v_2`, `e_2
/// = v_2 → v_0` (`∂e = head − tail`), and the face `∂f = e_0 + e_1 + e_2`.
fn circle_and_disk(
    p: u32,
) -> (
    ChainComplexes<MatrixCategory>,
    ChainComplex<MatrixCategory>,
    ChainComplex<MatrixCategory>,
    ChainMap<MatrixCategory>,
) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, 3).unwrap();
    let d1 = m(&c, 3, 3, &[-1, 1, 0, 0, -1, 1, 1, 0, -1]);
    let d2 = m(&c, 1, 3, &[1, 1, 1]);
    let circle = ch
        .complex(vec![3, 3, 0], vec![d1.clone(), m(&c, 0, 3, &[])])
        .unwrap();
    let disk = ch.complex(vec![3, 3, 1], vec![d1, d2]).unwrap();
    let inclusion = ch
        .chain_map(
            &circle,
            &disk,
            vec![
                c.identity_morphism(&3),
                c.identity_morphism(&3),
                m(&c, 0, 1, &[]),
            ],
        )
        .unwrap();
    (ch, circle, disk, inclusion)
}

#[test]
fn homology_of_the_circle_and_the_disk() {
    for p in [2, 3, 5] {
        let (ch, circle, disk, inclusion) = circle_and_disk(p);
        let betti = |x: &ChainComplex<MatrixCategory>| -> Vec<usize> {
            (0..3).map(|k| ch.homology_object(x, k).unwrap()).collect()
        };
        assert_eq!(betti(&circle), vec![1, 1, 0], "p = {p}");
        assert_eq!(betti(&disk), vec![1, 0, 0], "p = {p}");
        // `H_0` of the inclusion is an isomorphism (both connected), `H_1`
        // goes to zero.
        let h0 = ch.homology_morphism(&inclusion, 0).unwrap();
        assert_eq!((h0.rows(), h0.cols()), (1, 1));
        assert_eq!(ch.category().rank(&h0), 1);
        let h1 = ch.homology_morphism(&inclusion, 1).unwrap();
        assert_eq!((h1.rows(), h1.cols()), (1, 0));
    }
}

#[test]
fn homology_functors() {
    let (ch, objects) = small(3);
    for degree in [0, 1] {
        let h = ch.homology_functor(degree).unwrap();
        check::functor_axioms(&h, &objects, LIMIT).unwrap();
    }
}

/// The pair (disk, circle): `0 → S → D → D/S → 0` with `D/S` the face alone
/// in degree 2. Its long exact sequence is exact, and `δ_2: H_2(D/S) →
/// H_1(S)` is an isomorphism (both are `F_p`), as `H_2(D) = H_1(D) = 0`.
#[test]
fn the_long_exact_sequence_of_a_pair() {
    for p in [2, 3, 7] {
        let (ch, _, _, inclusion) = circle_and_disk(p);
        let quotient = ch.cokernel(&inclusion).unwrap();
        let q = quotient.legs[0].clone();
        assert_eq!(quotient.vertex.objects(), &[0, 0, 1]);
        ch.check_long_exact_sequence(&inclusion, &q).unwrap();
        let delta = ch.connecting_morphism(&inclusion, &q, 2).unwrap();
        assert_eq!((delta.rows(), delta.cols()), (1, 1));
        assert_eq!(ch.category().rank(&delta), 1);
        let les = ch.long_exact_sequence(&inclusion, &q).unwrap();
        assert_eq!(les.len(), 8);
        // At the lowest degree, `δ_0: H_0(D/S) → H_{−1}(S) = 0`.
        let delta0 = ch.connecting_morphism(&inclusion, &q, 0).unwrap();
        assert_eq!((delta0.rows(), delta0.cols()), (0, 0));
    }
    // A sequence that is not short exact is refused.
    let (ch, _, _, inclusion) = circle_and_disk(2);
    let zero = ch
        .zero_morphism(&inclusion.range().clone(), &inclusion.range().clone())
        .unwrap();
    assert!(matches!(
        ch.connecting_morphism(&inclusion, &zero, 2),
        Err(Error::NotWellDefined(_))
    ));
}

// ----- linear algebra over `F_p`, written here -----

/// A dense matrix over `F_p`, rows as vectors (as the crate's convention:
/// a morphism `r → c` is an `r × c` matrix acting on the right).
#[derive(Clone, Debug, PartialEq)]
struct M {
    r: usize,
    c: usize,
    e: Vec<u64>,
}

impl M {
    fn zero(r: usize, c: usize) -> M {
        M {
            r,
            c,
            e: vec![0; r * c],
        }
    }
    fn identity(n: usize) -> M {
        let mut i = M::zero(n, n);
        for k in 0..n {
            i.e[k * n + k] = 1;
        }
        i
    }
    fn at(&self, i: usize, j: usize) -> u64 {
        self.e[i * self.c + j]
    }
    fn set(&mut self, i: usize, j: usize, x: u64) {
        self.e[i * self.c + j] = x;
    }
    fn transpose(&self) -> M {
        let mut t = M::zero(self.c, self.r);
        for i in 0..self.r {
            for j in 0..self.c {
                t.set(j, i, self.at(i, j));
            }
        }
        t
    }
    fn rows(&self, rows: &[usize]) -> M {
        let mut s = M::zero(rows.len(), self.c);
        for (k, &i) in rows.iter().enumerate() {
            for j in 0..self.c {
                s.set(k, j, self.at(i, j));
            }
        }
        s
    }
    fn columns(&self, cols: std::ops::Range<usize>) -> M {
        let mut s = M::zero(self.r, cols.len());
        for i in 0..self.r {
            for (k, j) in cols.clone().enumerate() {
                s.set(i, k, self.at(i, j));
            }
        }
        s
    }
    /// The rows of `self` above those of `other` (same width).
    fn above(&self, other: &M) -> M {
        assert_eq!(self.c, other.c);
        let mut e = self.e.clone();
        e.extend_from_slice(&other.e);
        M {
            r: self.r + other.r,
            c: self.c,
            e,
        }
    }
    fn of(x: &Matrix) -> M {
        M {
            r: x.rows(),
            c: x.cols(),
            e: x.entries().iter().map(|&v| u64::from(v)).collect(),
        }
    }
    fn to(&self, c: &MatrixCategory) -> Matrix {
        c.matrix(self.r, self.c, self.e.iter().map(|&v| v as u32).collect())
            .unwrap()
    }
}

/// `F_p` with the operations on [`M`].
struct Fp {
    p: u64,
}

impl Fp {
    fn neg(&self, x: u64) -> u64 {
        (self.p - x) % self.p
    }
    fn inv(&self, x: u64) -> u64 {
        // Fermat: `x^{p−2}`.
        let (mut base, mut exp, mut acc) = (x % self.p, self.p - 2, 1u64);
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base % self.p;
            }
            base = base * base % self.p;
            exp >>= 1;
        }
        acc
    }
    fn mul(&self, a: &M, b: &M) -> M {
        assert_eq!(a.c, b.r);
        let mut out = M::zero(a.r, b.c);
        for i in 0..a.r {
            for l in 0..a.c {
                let x = a.at(i, l);
                if x == 0 {
                    continue;
                }
                for j in 0..b.c {
                    let v = (out.at(i, j) + x * b.at(l, j)) % self.p;
                    out.set(i, j, v);
                }
            }
        }
        out
    }
    fn add(&self, a: &M, b: &M) -> M {
        assert_eq!((a.r, a.c), (b.r, b.c));
        M {
            r: a.r,
            c: a.c,
            e: a.e
                .iter()
                .zip(&b.e)
                .map(|(x, y)| (x + y) % self.p)
                .collect(),
        }
    }
    fn scale(&self, s: u64, a: &M) -> M {
        M {
            r: a.r,
            c: a.c,
            e: a.e.iter().map(|x| x * s % self.p).collect(),
        }
    }
    /// The reduced row echelon form, with pivots among the first `limit`
    /// columns, and the pivot columns.
    fn rref(&self, a: &M, limit: usize) -> (M, Vec<usize>) {
        let mut r = a.clone();
        let mut pivots = Vec::new();
        let mut row = 0;
        for col in 0..limit.min(a.c) {
            let Some(found) = (row..r.r).find(|&i| r.at(i, col) != 0) else {
                continue;
            };
            for j in 0..r.c {
                let (x, y) = (r.at(row, j), r.at(found, j));
                r.set(row, j, y);
                r.set(found, j, x);
            }
            let s = self.inv(r.at(row, col));
            for j in 0..r.c {
                let v = r.at(row, j) * s % self.p;
                r.set(row, j, v);
            }
            for i in 0..r.r {
                let f = r.at(i, col);
                if i == row || f == 0 {
                    continue;
                }
                for j in 0..r.c {
                    let v = (r.at(i, j) + self.neg(f) * r.at(row, j)) % self.p;
                    r.set(i, j, v);
                }
            }
            pivots.push(col);
            row += 1;
        }
        (r, pivots)
    }
    fn rank(&self, a: &M) -> usize {
        self.rref(a, a.c).1.len()
    }
    /// A basis of `{z : a · z = 0}`, as the rows of the result.
    fn right_null(&self, a: &M) -> M {
        let (r, pivots) = self.rref(a, a.c);
        let free: Vec<usize> = (0..a.c).filter(|j| !pivots.contains(j)).collect();
        let mut basis = M::zero(free.len(), a.c);
        for (v, &j) in free.iter().enumerate() {
            basis.set(v, j, 1);
            for (i, &pc) in pivots.iter().enumerate() {
                basis.set(v, pc, self.neg(r.at(i, j)));
            }
        }
        basis
    }
    /// A basis of `{x : x · a = 0}`, as rows.
    fn left_null(&self, a: &M) -> M {
        self.right_null(&a.transpose())
    }
    /// `Z` with `m · Z = b`, if any.
    fn solve_right(&self, m: &M, b: &M) -> Option<M> {
        let joined = m.transpose().above(&b.transpose()).transpose();
        let (r, pivots) = self.rref(&joined, m.c);
        if (pivots.len()..r.r).any(|i| (m.c..joined.c).any(|j| r.at(i, j) != 0)) {
            return None;
        }
        let mut z = M::zero(m.c, b.c);
        for (i, &pc) in pivots.iter().enumerate() {
            for t in 0..b.c {
                z.set(pc, t, r.at(i, m.c + t));
            }
        }
        Some(z)
    }
    /// `X` with `X · m = y`, if any.
    fn solve_left(&self, m: &M, y: &M) -> Option<M> {
        self.solve_right(&m.transpose(), &y.transpose())
            .map(|z| z.transpose())
    }
    fn inverse(&self, m: &M) -> Option<M> {
        (m.r == m.c && self.rank(m) == m.r)
            .then(|| self.solve_right(m, &M::identity(m.r)))
            .flatten()
    }
}

/// A deterministic sequence of integers.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn matrix(&mut self, p: u64, r: usize, c: usize) -> M {
        M {
            r,
            c,
            e: (0..r * c).map(|_| self.next() % p).collect(),
        }
    }
    /// A random subspace of the row space of `basis` (independent rows), as
    /// the independent rows of the result.
    fn subspace(&mut self, fp: &Fp, basis: &M) -> M {
        let dim = self.below(basis.r + 1);
        loop {
            let s = fp.mul(&self.matrix(fp.p, dim, basis.r), basis);
            if fp.rank(&s) == dim {
                return s;
            }
        }
    }
}

/// A random complex in the window of length `dims.len()`: `d_1` of random
/// rank, then each `d_{k+1}` a random combination of a basis of the left
/// null space of `d_k`, so that `d ; d = 0`. `differentials[k]: dims[k + 1]
/// → dims[k]`.
fn random_differentials(fp: &Fp, rng: &mut Lcg, dims: &[usize]) -> Vec<M> {
    let mut ds: Vec<M> = Vec::new();
    for k in 1..dims.len() {
        let d = if k == 1 {
            let r = rng.below(dims[0].min(dims[1]) + 1);
            fp.mul(&rng.matrix(fp.p, dims[1], r), &rng.matrix(fp.p, r, dims[0]))
        } else {
            let null = fp.left_null(&ds[k - 2]);
            fp.mul(&rng.matrix(fp.p, dims[k], null.r), &null)
        };
        ds.push(d);
    }
    ds
}

struct Random {
    c: MatrixCategory,
    fp: Fp,
    ch: ChainComplexes<MatrixCategory>,
}

impl Random {
    fn new(p: u32, lowest: i64, length: usize) -> Random {
        let c = MatrixCategory::new(p).unwrap();
        Random {
            c,
            fp: Fp { p: u64::from(p) },
            ch: ChainComplexes::new(c, lowest, length).unwrap(),
        }
    }
    fn complex(&self, dims: &[usize], ds: &[M]) -> ChainComplex<MatrixCategory> {
        self.ch
            .complex(dims.to_vec(), ds.iter().map(|d| d.to(&self.c)).collect())
            .unwrap()
    }
    fn random_complex(&self, rng: &mut Lcg, top: usize) -> (Vec<usize>, Vec<M>) {
        let dims: Vec<usize> = (0..self.ch.length()).map(|_| rng.below(top + 1)).collect();
        let ds = random_differentials(&self.fp, rng, &dims);
        (dims, ds)
    }
    /// A random chain map `X → Y`: a random combination of a basis of the
    /// solutions of `d^X_k ; f_{k−1} = f_k ; d^Y_k`, the unknowns the
    /// entries of the components.
    fn random_chain_map(
        &self,
        rng: &mut Lcg,
        (xd, xs): (&[usize], &[M]),
        (yd, ys): (&[usize], &[M]),
    ) -> Vec<M> {
        let fp = &self.fp;
        let l = xd.len();
        let offsets: Vec<usize> = (0..=l)
            .map(|k| (0..k).map(|t| xd[t] * yd[t]).sum())
            .collect();
        let unknowns = offsets[l];
        let var = |k: usize, i: usize, j: usize| offsets[k] + i * yd[k] + j;
        let mut equations: Vec<Vec<u64>> = Vec::new();
        for k in 1..l {
            // Entry `(r, s)` of `d^X_k ; f_{k−1} − f_k ; d^Y_k` (`x_k × y_{k−1}`).
            for r in 0..xd[k] {
                for s in 0..yd[k - 1] {
                    let mut eq = vec![0u64; unknowns];
                    for t in 0..xd[k - 1] {
                        let v = var(k - 1, t, s);
                        eq[v] = (eq[v] + xs[k - 1].at(r, t)) % fp.p;
                    }
                    for t in 0..yd[k] {
                        let v = var(k, r, t);
                        eq[v] = (eq[v] + fp.neg(ys[k - 1].at(t, s))) % fp.p;
                    }
                    equations.push(eq);
                }
            }
        }
        let system = M {
            r: equations.len(),
            c: unknowns,
            e: equations.concat(),
        };
        let basis = fp.right_null(&system);
        let mut solution = vec![0u64; unknowns];
        for v in 0..basis.r {
            let s = rng.next() % fp.p;
            for (x, j) in solution.iter_mut().zip(0..unknowns) {
                *x = (*x + s * basis.at(v, j)) % fp.p;
            }
        }
        (0..l)
            .map(|k| M {
                r: xd[k],
                c: yd[k],
                e: solution[offsets[k]..offsets[k + 1]].to_vec(),
            })
            .collect()
    }
    fn chain_map(
        &self,
        x: &ChainComplex<MatrixCategory>,
        y: &ChainComplex<MatrixCategory>,
        fs: &[M],
    ) -> ChainMap<MatrixCategory> {
        self.ch
            .chain_map(x, y, fs.iter().map(|f| f.to(&self.c)).collect())
            .unwrap()
    }
}

/// A subcomplex `A ⊆ B` and the quotient `B/A`, computed here: `A_0` a
/// random subspace, each `A_k` a random subspace of `{x : x · d_k ∈
/// A_{k−1}}`; the basis of `A_k` completed by unit vectors to a basis `T_k`
/// of `B_k`, the projection `g_k` the last columns of `T_k^{-1}`, and the
/// induced differentials solved for.
struct Pair {
    a_dims: Vec<usize>,
    a_ds: Vec<M>,
    /// `f_k: A_k → B_k`, the basis of `A_k` as rows.
    f: Vec<M>,
    c_dims: Vec<usize>,
    c_ds: Vec<M>,
    g: Vec<M>,
}

fn random_pair(fp: &Fp, rng: &mut Lcg, dims: &[usize], ds: &[M]) -> Pair {
    let l = dims.len();
    let mut f: Vec<M> = Vec::new();
    for k in 0..l {
        let room = if k == 0 {
            M::identity(dims[0])
        } else {
            // `x · d_k ∈ A_{k−1}` iff `x · d_k · N = 0`, `N` spanning the
            // annihilator of `A_{k−1}`.
            let annihilator = fp.right_null(&f[k - 1]).transpose();
            fp.left_null(&fp.mul(&ds[k - 1], &annihilator))
        };
        f.push(rng.subspace(fp, &room));
    }
    sub_and_quotient(fp, dims, ds, f)
}

/// The subcomplex with the given bases (`d_k` maps `A_k` into `A_{k−1}`),
/// and the quotient.
fn sub_and_quotient(fp: &Fp, dims: &[usize], ds: &[M], f: Vec<M>) -> Pair {
    let l = dims.len();
    let a_dims: Vec<usize> = f.iter().map(|b| b.r).collect();
    let a_ds: Vec<M> = (1..l)
        .map(|k| {
            fp.solve_left(&f[k - 1], &fp.mul(&f[k], &ds[k - 1]))
                .expect("d maps A_k into A_{k−1}")
        })
        .collect();
    let mut g = Vec::new();
    let mut sections = Vec::new();
    for k in 0..l {
        let (_, pivots) = fp.rref(&f[k], dims[k]);
        let others: Vec<usize> = (0..dims[k]).filter(|j| !pivots.contains(j)).collect();
        let e = M::identity(dims[k]).rows(&others);
        let t = f[k].above(&e);
        let inverse = fp.inverse(&t).expect("a basis");
        g.push(inverse.columns(a_dims[k]..dims[k]));
        sections.push(e);
    }
    let c_dims: Vec<usize> = (0..l).map(|k| dims[k] - a_dims[k]).collect();
    let c_ds: Vec<M> = (1..l)
        .map(|k| fp.mul(&fp.mul(&sections[k], &ds[k - 1]), &g[k - 1]))
        .collect();
    for k in 1..l {
        assert_eq!(
            fp.mul(&g[k], &c_ds[k - 1]),
            fp.mul(&ds[k - 1], &g[k - 1]),
            "the quotient differential"
        );
    }
    Pair {
        a_dims,
        a_ds,
        f,
        c_dims,
        c_ds,
        g,
    }
}

/// `dim H_k = dim C_k − rank d_k − rank d_{k+1}`, by the ranks computed
/// here (`d_k` zero at the ends).
fn betti_by_ranks(fp: &Fp, dims: &[usize], ds: &[M]) -> Vec<usize> {
    let rank = |k: usize| {
        if k == 0 || k >= dims.len() {
            0
        } else {
            fp.rank(&ds[k - 1])
        }
    };
    (0..dims.len())
        .map(|k| dims[k] - rank(k) - rank(k + 1))
        .collect()
}

#[test]
fn homology_dimensions_by_rank_and_nullity() {
    for (p, lowest, length, top) in [(2, 0, 5, 5), (3, -2, 4, 6), (7, 1, 6, 4), (5, 0, 1, 4)] {
        let r = Random::new(p, lowest, length);
        let mut rng = Lcg(u64::from(p) * 1000 + length as u64);
        for _ in 0..12 {
            let (dims, ds) = r.random_complex(&mut rng, top);
            let x = r.complex(&dims, &ds);
            let homology: Vec<usize> = (0..length)
                .map(|k| r.ch.homology_object(&x, lowest + k as i64).unwrap())
                .collect();
            assert_eq!(homology, betti_by_ranks(&r.fp, &dims, &ds), "p = {p}");
            // The Euler characteristic.
            let euler = |v: &[usize]| -> i64 {
                v.iter()
                    .enumerate()
                    .map(|(k, &n)| if k % 2 == 0 { n as i64 } else { -(n as i64) })
                    .sum()
            };
            assert_eq!(euler(&dims), euler(&homology));
        }
    }
}

#[test]
fn homology_is_an_additive_functor_on_random_chain_maps() {
    for (p, length) in [(2, 4), (3, 3), (5, 4)] {
        let r = Random::new(p, 0, length);
        let fp = &r.fp;
        let mut rng = Lcg(77 + u64::from(p));
        for _ in 0..6 {
            let (xd, xs) = r.random_complex(&mut rng, 4);
            let (yd, ys) = r.random_complex(&mut rng, 4);
            let (zd, zs) = r.random_complex(&mut rng, 4);
            let (x, y, z) = (
                r.complex(&xd, &xs),
                r.complex(&yd, &ys),
                r.complex(&zd, &zs),
            );
            let f = r.random_chain_map(&mut rng, (&xd, &xs), (&yd, &ys));
            let f2 = r.random_chain_map(&mut rng, (&xd, &xs), (&yd, &ys));
            let g = r.random_chain_map(&mut rng, (&yd, &ys), (&zd, &zs));
            let (f, f2, g) = (
                r.chain_map(&x, &y, &f),
                r.chain_map(&x, &y, &f2),
                r.chain_map(&y, &z, &g),
            );
            let fg = r.ch.pre_compose(&f, &g).unwrap();
            let sum = r.ch.addition_for_morphisms(&f, &f2).unwrap();
            let minus = r.ch.additive_inverse_for_morphisms(&f).unwrap();
            for k in 0..length as i64 {
                let h =
                    |u: &ChainMap<MatrixCategory>| M::of(&r.ch.homology_morphism(u, k).unwrap());
                assert_eq!(h(&fg), fp.mul(&h(&f), &h(&g)), "H(f ; g)");
                assert_eq!(h(&sum), fp.add(&h(&f), &h(&f2)), "H(f + f')");
                assert_eq!(h(&minus), fp.scale(fp.p - 1, &h(&f)), "H(−f)");
                let id = r.ch.identity_morphism(&x);
                assert_eq!(h(&id), M::identity(r.ch.homology_object(&x, k).unwrap()));
            }
        }
    }
}

/// `α ; β = 0` and `rank α + rank β = dim V`, for `α: U → V`, `β: V → W`.
fn exact_by_ranks(fp: &Fp, alpha: &M, beta: &M) -> bool {
    alpha.c == beta.r
        && fp.mul(alpha, beta).e.iter().all(|&x| x == 0)
        && fp.rank(alpha) + fp.rank(beta) == alpha.c
}

#[test]
fn long_exact_sequences_of_random_subcomplexes() {
    for (p, length) in [(2, 4), (3, 4), (5, 3), (3, 1)] {
        let r = Random::new(p, -1, length);
        let fp = &r.fp;
        let mut rng = Lcg(5 + u64::from(p) * 31 + length as u64);
        for _ in 0..8 {
            let (dims, ds) = r.random_complex(&mut rng, 5);
            let pair = random_pair(fp, &mut rng, &dims, &ds);
            let b = r.complex(&dims, &ds);
            let a = r.complex(&pair.a_dims, &pair.a_ds);
            let c = r.complex(&pair.c_dims, &pair.c_ds);
            let f = r.chain_map(&a, &b, &pair.f);
            let g = r.chain_map(&b, &c, &pair.g);
            let les: Vec<M> =
                r.ch.long_exact_sequence(&f, &g)
                    .unwrap()
                    .iter()
                    .map(M::of)
                    .collect();
            assert_eq!(les.len(), 3 * length - 1);
            for pair in les.windows(2) {
                assert!(exact_by_ranks(fp, &pair[0], &pair[1]));
            }
            assert_eq!(fp.rank(&les[0]), les[0].r, "0 → H_top(A)");
            let last = les.last().unwrap();
            assert_eq!(fp.rank(last), last.c, "H_lowest(C) → 0");
            // The dimensions of the terms, by ranks.
            let (ha, hb, hc) = (
                betti_by_ranks(fp, &pair.a_dims, &pair.a_ds),
                betti_by_ranks(fp, &dims, &ds),
                betti_by_ranks(fp, &pair.c_dims, &pair.c_ds),
            );
            for (t, k) in (0..length).rev().enumerate() {
                assert_eq!((les[3 * t].r, les[3 * t].c), (ha[k], hb[k]));
                assert_eq!((les[3 * t + 1].r, les[3 * t + 1].c), (hb[k], hc[k]));
                if k > 0 {
                    assert_eq!((les[3 * t + 2].r, les[3 * t + 2].c), (hc[k], ha[k - 1]));
                    let delta = r.ch.connecting_morphism(&f, &g, -1 + k as i64).unwrap();
                    assert_eq!(M::of(&delta), les[3 * t + 2]);
                }
            }
            r.ch.check_long_exact_sequence(&f, &g).unwrap();
        }
    }
}

/// The connecting morphism does not depend on the lift of step 1: the
/// recipe followed here with `u + v ; f_k` (`v` random) in place of the
/// crate's lift `u`, through the homology of `C` at `k` and of `A` at `k −
/// 1` as `derived::homology` computes it (the bases the crate uses), gives
/// the crate's `δ_k`.
#[test]
fn the_connecting_morphism_does_not_depend_on_the_lift() {
    for (p, length) in [(2, 4), (3, 4), (5, 3)] {
        let r = Random::new(p, 0, length);
        let (c, fp) = (&r.c, &r.fp);
        let mut rng = Lcg(313 + u64::from(p));
        for _ in 0..6 {
            let (dims, ds) = r.random_complex(&mut rng, 5);
            let pair = random_pair(fp, &mut rng, &dims, &ds);
            let (a, b, q) = (
                r.complex(&pair.a_dims, &pair.a_ds),
                r.complex(&dims, &ds),
                r.complex(&pair.c_dims, &pair.c_ds),
            );
            let (f, g) = (r.chain_map(&a, &b, &pair.f), r.chain_map(&b, &q, &pair.g));
            // The differentials into and out of position `k`, zero past the
            // window.
            let around = |x: &ChainComplex<MatrixCategory>, k: usize| {
                let o = x.objects();
                let incoming = if k + 1 < length {
                    x.differentials()[k].clone()
                } else {
                    c.zero_morphism(&0, &o[k]).unwrap()
                };
                let outgoing = if k > 0 {
                    x.differentials()[k - 1].clone()
                } else {
                    c.zero_morphism(&o[k], &0).unwrap()
                };
                derived::homology(c, &incoming, &outgoing).map(|h| (h, outgoing))
            };
            assert_eq!(pair.a_dims.len(), length);
            for (k, &a_dim) in pair.a_dims.iter().enumerate().take(length).skip(1) {
                let (hc, _) = around(&q, k).unwrap();
                let (ha, a_out) = around(&a, k - 1).unwrap();
                let iota = &hc.kernel.legs[0];
                let u = c.lift(iota, &g.components()[k]).unwrap().unwrap();
                let v = rng.matrix(fp.p, hc.kernel.vertex, a_dim);
                let u = fp.add(&M::of(&u), &fp.mul(&v, &M::of(&f.components()[k])));
                assert_eq!(fp.mul(&u, &M::of(&g.components()[k])), M::of(iota));
                let ud = fp.mul(&u, &M::of(&b.differentials()[k - 1])).to(c);
                let w = c.lift(&ud, &f.components()[k - 1]).unwrap().unwrap();
                let w_cycle = c.kernel_lift(&a_out, &ha.kernel, &w).unwrap();
                let onto = c.pre_compose(&w_cycle, &ha.cokernel.legs[0]).unwrap();
                let delta = c.cokernel_colift(&hc.lift, &hc.cokernel, &onto).unwrap();
                assert_eq!(r.ch.connecting_morphism(&f, &g, k as i64), Ok(delta));
            }
        }
    }
}

/// For `A ⊆ A' ⊆ B`, the morphism of short exact sequences `(α, id, γ)`
/// from `A → B → B/A` to `A' → B → B/A'`: `δ ; H(α) = H(γ) ; δ'`.
#[test]
fn the_connecting_morphism_is_natural() {
    for (p, length) in [(2, 4), (3, 4), (7, 3)] {
        let r = Random::new(p, 0, length);
        let fp = &r.fp;
        let mut rng = Lcg(901 + u64::from(p));
        for _ in 0..6 {
            let (dims, ds) = r.random_complex(&mut rng, 5);
            let big = random_pair(fp, &mut rng, &dims, &ds);
            // `A ⊆ A'`, a random subcomplex of `A'` in its coordinates.
            let inner = random_pair(fp, &mut rng, &big.a_dims, &big.a_ds);
            let in_b: Vec<M> = (0..length)
                .map(|k| fp.mul(&inner.f[k], &big.f[k]))
                .collect();
            let small = sub_and_quotient(fp, &dims, &ds, in_b);
            let b = r.complex(&dims, &ds);
            let (a, a2) = (
                r.complex(&small.a_dims, &small.a_ds),
                r.complex(&big.a_dims, &big.a_ds),
            );
            let (c, c2) = (
                r.complex(&small.c_dims, &small.c_ds),
                r.complex(&big.c_dims, &big.c_ds),
            );
            let (f, g) = (r.chain_map(&a, &b, &small.f), r.chain_map(&b, &c, &small.g));
            let (f2, g2) = (r.chain_map(&a2, &b, &big.f), r.chain_map(&b, &c2, &big.g));
            let alpha = r.chain_map(&a, &a2, &inner.f);
            // `γ` with `g ; γ = g'`: `g` has the section of the unit rows.
            let gamma: Vec<M> = (0..length)
                .map(|k| fp.solve_right(&small.g[k], &big.g[k]).unwrap())
                .collect();
            let gamma = r.chain_map(&c, &c2, &gamma);
            for k in 1..length as i64 {
                let delta = M::of(&r.ch.connecting_morphism(&f, &g, k).unwrap());
                let delta2 = M::of(&r.ch.connecting_morphism(&f2, &g2, k).unwrap());
                let h_alpha = M::of(&r.ch.homology_morphism(&alpha, k - 1).unwrap());
                let h_gamma = M::of(&r.ch.homology_morphism(&gamma, k).unwrap());
                assert_eq!(fp.mul(&delta, &h_alpha), fp.mul(&h_gamma, &delta2));
            }
        }
    }
}

/// The snake lemma as the long exact sequence of two-term complexes: the
/// rows `0 → F –ι→ F² –π→ F → 0` (`ι` the first coordinate, `π` the
/// second), the vertical maps `a = 0`, `b: (x_1, x_2) ↦ (x_2, 0)`, `c = 0`.
/// Then `ker a = F → ker b = F e_1` is an isomorphism, so `δ: ker c = F →
/// coker a = F` is one: `e_2 ↦ b(e_2) = e_1`, the generator, `δ = [1]`.
#[test]
fn the_snake_lemma() {
    for p in [2, 3, 5] {
        let c = MatrixCategory::new(p).unwrap();
        let ch = ChainComplexes::new(c, 0, 2).unwrap();
        // Window positions: `objects[0]` the bottom row, `objects[1]` the top.
        let a = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
        let b = ch
            .complex(vec![2, 2], vec![m(&c, 2, 2, &[0, 0, 1, 0])])
            .unwrap();
        let q = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
        let iota = m(&c, 1, 2, &[1, 0]);
        let pi = m(&c, 2, 1, &[0, 1]);
        let f = ch.chain_map(&a, &b, vec![iota.clone(), iota]).unwrap();
        let g = ch.chain_map(&b, &q, vec![pi.clone(), pi]).unwrap();
        let delta = ch.connecting_morphism(&f, &g, 1).unwrap();
        assert_eq!(delta, m(&c, 1, 1, &[1]));
        // `ker a → ker b → ker c → coker a → coker b → coker c → 0`.
        let les = ch.long_exact_sequence(&f, &g).unwrap();
        let ranks: Vec<usize> = les.iter().map(|x| c.rank(x)).collect();
        assert_eq!(ranks, vec![1, 0, 1, 0, 1]);
        ch.check_long_exact_sequence(&f, &g).unwrap();
    }
}

// ----- simplicial complexes -----

/// The simplicial chain complex of the complex generated by `facets` (sets
/// of vertices), over `F_p`, in the window `[lowest, lowest + top + 1)` (`top`
/// the largest dimension): the faces of each dimension in lexicographic
/// order, and `∂[v_0, …, v_k] = Σ_i (−1)^i [v_0, …, v̂_i, …, v_k]`.
fn simplicial(
    p: u32,
    facets: &[&[usize]],
    lowest: i64,
) -> (ChainComplexes<MatrixCategory>, ChainComplex<MatrixCategory>) {
    let top = facets.iter().map(|f| f.len() - 1).max().unwrap();
    let mut faces: Vec<Vec<Vec<usize>>> = vec![Vec::new(); top + 1];
    for facet in facets {
        let mut facet = facet.to_vec();
        facet.sort_unstable();
        for mask in 1u32..(1 << facet.len()) {
            let face: Vec<usize> = (0..facet.len())
                .filter(|&i| mask >> i & 1 == 1)
                .map(|i| facet[i])
                .collect();
            faces[face.len() - 1].push(face);
        }
    }
    for f in &mut faces {
        f.sort();
        f.dedup();
    }
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, lowest, top + 1).unwrap();
    let differentials = (1..=top)
        .map(|k| {
            let (rows, cols) = (&faces[k], &faces[k - 1]);
            let mut entries = vec![0i64; rows.len() * cols.len()];
            for (i, s) in rows.iter().enumerate() {
                for v in 0..s.len() {
                    let mut face = s.clone();
                    face.remove(v);
                    let j = cols.binary_search(&face).unwrap();
                    entries[i * cols.len() + j] = if v % 2 == 0 { 1 } else { -1 };
                }
            }
            c.reduce(rows.len(), cols.len(), &entries).unwrap()
        })
        .collect();
    let x = ch
        .complex(faces.iter().map(|f| f.len()).collect(), differentials)
        .unwrap();
    (ch, x)
}

fn betti(ch: &ChainComplexes<MatrixCategory>, x: &ChainComplex<MatrixCategory>) -> Vec<usize> {
    (0..ch.length() as i64)
        .map(|k| ch.homology_object(x, ch.lowest_degree() + k).unwrap())
        .collect()
}

/// The boundary of the tetrahedron.
const SPHERE: [&[usize]; 4] = [&[0, 1, 2], &[0, 1, 3], &[0, 2, 3], &[1, 2, 3]];
/// The boundary of the 4-simplex.
const SPHERE3: [&[usize]; 5] = [
    &[0, 1, 2, 3],
    &[0, 1, 2, 4],
    &[0, 1, 3, 4],
    &[0, 2, 3, 4],
    &[1, 2, 3, 4],
];
/// The projective plane with six vertices (the hemi-icosahedron).
const PROJECTIVE_PLANE: [&[usize]; 10] = [
    &[0, 1, 2],
    &[0, 2, 3],
    &[0, 3, 4],
    &[0, 4, 5],
    &[0, 5, 1],
    &[1, 2, 4],
    &[2, 3, 5],
    &[3, 4, 1],
    &[4, 5, 2],
    &[5, 1, 3],
];

/// The torus with seven vertices (Möbius, Császár): the triangles `{i, i +
/// 1, i + 3}` and `{i, i + 2, i + 3}` mod 7.
fn torus() -> Vec<Vec<usize>> {
    (0..7)
        .flat_map(|i| {
            [
                vec![i, (i + 1) % 7, (i + 3) % 7],
                vec![i, (i + 2) % 7, (i + 3) % 7],
            ]
        })
        .collect()
}

#[test]
fn betti_numbers_of_surfaces_and_spheres() {
    let torus = torus();
    let torus: Vec<&[usize]> = torus.iter().map(|t| t.as_slice()).collect();
    for p in [2, 3, 5] {
        for lowest in [0, -3] {
            let (ch, x) = simplicial(p, &SPHERE, lowest);
            assert_eq!(x.objects(), &[4, 6, 4]);
            assert_eq!(betti(&ch, &x), vec![1, 0, 1], "S², p = {p}");
            let (ch, x) = simplicial(p, &SPHERE3, lowest);
            assert_eq!(betti(&ch, &x), vec![1, 0, 0, 1], "S³, p = {p}");
            let (ch, x) = simplicial(p, &torus, lowest);
            assert_eq!(x.objects(), &[7, 21, 14]);
            assert_eq!(betti(&ch, &x), vec![1, 2, 1], "T², p = {p}");
            let (ch, x) = simplicial(p, &PROJECTIVE_PLANE, lowest);
            assert_eq!(x.objects(), &[6, 15, 10]);
            let expected = if p == 2 { vec![1, 1, 1] } else { vec![1, 0, 0] };
            assert_eq!(betti(&ch, &x), expected, "RP², p = {p}");
            // The same by ranks, computed here.
            let fp = Fp { p: u64::from(p) };
            let ds: Vec<M> = x.differentials().iter().map(M::of).collect();
            assert_eq!(betti_by_ranks(&fp, x.objects(), &ds), expected);
        }
    }
}

/// The pair (projective plane, projective line), the line the loop `0 → 1
/// → 3 → 0` (no two of its edges on a common triangle with the third, so it
/// is not a boundary; checked by the homology of the inclusion): over
/// `F_2`, `H_1(RP¹) → H_1(RP²)` is an isomorphism and `δ_2 = 0`; over
/// `F_3`, `H_1(RP²) = 0` and `δ_2: H_2(RP², RP¹) → H_1(RP¹)` is an
/// isomorphism (`2 ≠ 0`).
#[test]
fn the_projective_plane_and_a_projective_line() {
    for p in [2, 3] {
        let (ch, plane) = simplicial(p, &PROJECTIVE_PLANE, 0);
        let c = *ch.category();
        // The faces in the order of `simplicial`: vertices `0..6`, the
        // edges in lexicographic order.
        let mut edges = Vec::new();
        for t in PROJECTIVE_PLANE {
            for (u, v) in [(t[0], t[1]), (t[0], t[2]), (t[1], t[2])] {
                edges.push((u.min(v), u.max(v)));
            }
        }
        edges.sort_unstable();
        edges.dedup();
        let lines = [(0, 1), (1, 3), (0, 3)];
        let at: Vec<usize> = lines
            .iter()
            .map(|e| edges.iter().position(|x| x == e).unwrap())
            .collect();
        // The loop: vertices 0, 1, 3 and its three edges.
        let vertices = [0, 1, 3];
        let mut d1 = vec![0i64; 3 * 3];
        for (i, &(u, v)) in lines.iter().enumerate() {
            d1[i * 3 + vertices.iter().position(|&x| x == u).unwrap()] = -1;
            d1[i * 3 + vertices.iter().position(|&x| x == v).unwrap()] = 1;
        }
        let line = ch
            .complex(vec![3, 3, 0], vec![m(&c, 3, 3, &d1), m(&c, 0, 3, &[])])
            .unwrap();
        let mut v_incl = vec![0i64; 3 * 6];
        for (i, &v) in vertices.iter().enumerate() {
            v_incl[i * 6 + v] = 1;
        }
        let mut e_incl = vec![0i64; 3 * 15];
        for (i, &j) in at.iter().enumerate() {
            e_incl[i * 15 + j] = 1;
        }
        let inclusion = ch
            .chain_map(
                &line,
                &plane,
                vec![
                    m(&c, 3, 6, &v_incl),
                    m(&c, 3, 15, &e_incl),
                    m(&c, 0, 10, &[]),
                ],
            )
            .unwrap();
        let quotient = ch.cokernel(&inclusion).unwrap();
        let q = &quotient.legs[0];
        ch.check_long_exact_sequence(&inclusion, q).unwrap();
        let delta = ch.connecting_morphism(&inclusion, q, 2).unwrap();
        let h1 = ch.homology_morphism(&inclusion, 1).unwrap();
        assert_eq!(betti(&ch, &quotient.vertex), vec![0, 0, 1], "H(RP², RP¹)");
        if p == 2 {
            assert_eq!((c.rank(&h1), c.rank(&delta)), (1, 0));
        } else {
            assert_eq!((h1.rows(), h1.cols(), c.rank(&delta)), (1, 0, 1));
        }
    }
}

// ----- regressions of the audit -----

/// fa69d4b panicked (index out of bounds) on a complex of a shorter window,
/// answered for a complex of a shifted window, and computed with the
/// arithmetic of `F_7` on a complex over `F_5`.
#[test]
fn a_complex_of_another_window_or_category_is_refused() {
    let c = MatrixCategory::new(2).unwrap();
    let two = ChainComplexes::new(c, 0, 2).unwrap();
    let three = ChainComplexes::new(c, 0, 3).unwrap();
    let x = two.complex(vec![1, 1], vec![m(&c, 1, 1, &[1])]).unwrap();
    let id = two.identity_morphism(&x);
    fn refused<T: std::fmt::Debug>(r: Result<T>) {
        assert!(matches!(r, Err(Error::CategoryMismatch)), "{r:?}");
    }
    refused(three.homology_object(&x, 1));
    refused(three.homology_morphism(&id, 1));
    refused(three.kernel(&id));
    refused(three.cokernel(&id));
    refused(three.direct_sum(std::slice::from_ref(&x)));
    refused(three.morphisms(&x, &x, LIMIT));
    refused(three.pre_compose(&id, &id));
    refused(three.addition_for_morphisms(&id, &id));
    refused(three.zero_morphism(&x, &x));
    refused(three.connecting_morphism(&id, &id, 1));
    refused(three.long_exact_sequence(&id, &id));
    refused(three.chain_map(&x, &x, vec![m(&c, 1, 1, &[1]); 3]));
    assert!(!three.is_well_defined_object(&x));
    assert!(!three.is_well_defined_morphism(&id));
    // A shifted window of the same length: fa69d4b gave `H_5 = 1`.
    let shifted = ChainComplexes::new(c, 5, 2).unwrap();
    let f0 = two.complex(vec![1, 0], vec![m(&c, 0, 1, &[])]).unwrap();
    refused(shifted.homology_object(&f0, 5));
    let moved = shifted.complex(vec![1, 0], vec![m(&c, 0, 1, &[])]).unwrap();
    assert_ne!(f0, moved);
    assert_eq!(shifted.homology_object(&moved, 5), Ok(1));
    // Over `F_5`, `[[1, 2], [3, 1]]` has rank 1 (determinant `−5`), so `H_0 =
    // 1`; with the arithmetic of `F_7` (rank 2) fa69d4b gave `0`.
    let (f5, f7) = (
        MatrixCategory::new(5).unwrap(),
        MatrixCategory::new(7).unwrap(),
    );
    let (w5, w7) = (
        ChainComplexes::new(f5, 0, 2).unwrap(),
        ChainComplexes::new(f7, 0, 2).unwrap(),
    );
    let y = w5
        .complex(vec![2, 2], vec![m(&f5, 2, 2, &[1, 2, 3, 1])])
        .unwrap();
    assert_eq!(w5.homology_object(&y, 0), Ok(1));
    refused(w7.homology_object(&y, 0));
    // An equal window built separately is the same category.
    let again = ChainComplexes::new(c, 0, 2).unwrap();
    assert_eq!(again, two);
    assert_eq!(again.homology_object(&x, 0), Ok(0));
}

/// fa69d4b reported `|degree|` as the index (degree `2` in `[5, 7)` as
/// index 2, a position inside the window).
#[test]
fn out_of_window_degrees_say_where_they_are() {
    let c = MatrixCategory::new(2).unwrap();
    let ch = ChainComplexes::new(c, 5, 2).unwrap();
    let z = ch.zero_object().unwrap();
    let index = |degree: i64| match ch.homology_object(&z, degree) {
        Err(Error::OutOfRange { what, index }) => (what.contains("below"), index),
        other => panic!("{other:?}"),
    };
    assert_eq!(index(2), (true, 3));
    assert_eq!(index(7), (false, 2));
    assert_eq!(
        index(i64::MIN),
        (true, (5i128 - i128::from(i64::MIN)) as usize)
    );
    assert_eq!(ch.homology_object(&z, 6), Ok(0));
    assert!(ch.homology_functor(4).is_err());
}

/// fa69d4b accepted the window `[i64::MAX, i64::MAX + 2)` and its long
/// exact sequence overflowed (a panic in debug builds).
#[test]
fn windows_past_the_largest_degree_are_refused() {
    let c = MatrixCategory::new(3).unwrap();
    assert!(matches!(
        ChainComplexes::new(c, i64::MAX, 2),
        Err(Error::OutOfRange { .. })
    ));
    assert!(ChainComplexes::new(c, 0, 0).is_err());
    let ch = ChainComplexes::new(c, i64::MAX - 1, 2).unwrap();
    let x = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[1])]).unwrap();
    assert_eq!(ch.homology_object(&x, i64::MAX), Ok(0));
    let id = ch.identity_morphism(&x);
    let zero = ch.zero_object().unwrap();
    let to_zero = ch.zero_morphism(&x, &zero).unwrap();
    assert_eq!(ch.long_exact_sequence(&id, &to_zero).unwrap().len(), 5);
    ch.check_long_exact_sequence(&id, &to_zero).unwrap();
    let low = ChainComplexes::new(c, i64::MIN, 1).unwrap();
    let y = low.complex(vec![2], vec![]).unwrap();
    assert_eq!(low.homology_object(&y, i64::MIN), Ok(2));
}

/// fa69d4b reported `expected 3, actual 3` (the number of objects) for a
/// wrong number of differentials.
#[test]
fn wrong_numbers_of_objects_or_differentials() {
    let c = MatrixCategory::new(2).unwrap();
    let three = ChainComplexes::new(c, 0, 3).unwrap();
    match three.complex(vec![1, 1, 1], vec![m(&c, 1, 1, &[0])]) {
        Err(Error::WrongLength {
            expected, actual, ..
        }) => assert_eq!((expected, actual), (2, 1)),
        other => panic!("{other:?}"),
    }
    match three.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]) {
        Err(Error::WrongLength {
            expected, actual, ..
        }) => assert_eq!((expected, actual), (3, 2)),
        other => panic!("{other:?}"),
    }
    // A differential with the wrong ends, and `d ; d ≠ 0`.
    assert_eq!(
        three.complex(vec![1, 2, 1], vec![m(&c, 1, 1, &[1]), m(&c, 1, 2, &[1, 0])]),
        Err(Error::NotADiagram)
    );
    assert!(matches!(
        three.complex(vec![1, 1, 1], vec![m(&c, 1, 1, &[1]), m(&c, 1, 1, &[1])]),
        Err(Error::NotWellDefined(_))
    ));
    // A differential over another field (an entry not below `p`).
    let f5 = MatrixCategory::new(5).unwrap();
    assert!(matches!(
        three.complex(vec![1, 1, 1], vec![m(&f5, 1, 1, &[3]), m(&c, 1, 1, &[0])]),
        Err(Error::NotWellDefined(_))
    ));
    let x = three
        .complex(vec![1, 1, 1], vec![m(&c, 1, 1, &[0]), m(&c, 1, 1, &[0])])
        .unwrap();
    assert!(matches!(
        three.chain_map(&x, &x, vec![m(&c, 1, 1, &[1]); 2]),
        Err(Error::WrongLength { .. })
    ));
    assert_eq!(
        three
            .chain_map(
                &x,
                &x,
                vec![m(&c, 1, 1, &[1]), m(&c, 1, 1, &[1]), m(&c, 1, 2, &[1, 0])]
            )
            .map(|_| ()),
        Err(Error::NotADiagram)
    );
    assert_eq!(x.object(2), Some(&1));
    assert_eq!(x.object(3), None);
}

/// fa69d4b searched the chain maps recursively, one call per degree, and
/// overflowed the stack (an abort) on a window of 400 000 degrees.
#[test]
fn listing_chain_maps_over_a_long_window() {
    let c = MatrixCategory::new(2).unwrap();
    let ch = ChainComplexes::new(c, 0, 200_000).unwrap();
    let z = ch.zero_object().unwrap();
    assert_eq!(ch.morphisms(&z, &z, 10).unwrap().len(), 1);
    assert_eq!(
        ch.morphisms(&z, &z, 0).map(|_| ()),
        Err(Error::LimitExceeded { limit: 0 })
    );
}

/// Window length 1: complexes are objects, `H_0 = C_0`, the long exact
/// sequence is the short exact sequence itself, and `δ_0 = 0`.
#[test]
fn windows_of_one_degree() {
    let c = MatrixCategory::new(3).unwrap();
    let ch = ChainComplexes::new(c, -4, 1).unwrap();
    let (a, b, q) = (
        ch.complex(vec![1], vec![]).unwrap(),
        ch.complex(vec![3], vec![]).unwrap(),
        ch.complex(vec![2], vec![]).unwrap(),
    );
    assert_eq!(ch.homology_object(&b, -4), Ok(3));
    let f = ch.chain_map(&a, &b, vec![m(&c, 1, 3, &[1, 1, 0])]).unwrap();
    let g = ch
        .chain_map(&b, &q, vec![m(&c, 3, 2, &[1, 0, 2, 0, 0, 1])])
        .unwrap();
    let les = ch.long_exact_sequence(&f, &g).unwrap();
    assert_eq!(
        les,
        vec![f.components()[0].clone(), g.components()[0].clone()]
    );
    ch.check_long_exact_sequence(&f, &g).unwrap();
    let delta = ch.connecting_morphism(&f, &g, -4).unwrap();
    assert_eq!((delta.rows(), delta.cols()), (2, 0));
    check::category_axioms(&ch, &[a, q], LIMIT).unwrap();
}

// ----- the errors of the connecting morphism -----

/// Which lifts [`Stubborn`] refuses.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Along {
    /// Along an epimorphism that is not an isomorphism (as if the cycles
    /// were not projective).
    Epis,
    /// Along a monomorphism that is not an isomorphism (breaking the
    /// contract of [`HasLifts::lift`]).
    Monos,
}

/// The matrices over `F_p`, with some lifts refused.
#[derive(Clone, Debug, PartialEq)]
struct Stubborn {
    c: MatrixCategory,
    along: Along,
}

impl Category for Stubborn {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.c.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.c.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.c.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.c.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        self.c.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        self.c.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.c.is_well_defined_morphism(f)
    }
}

impl PreAdditive for Stubborn {
    fn zero_morphism(&self, a: &usize, b: &usize) -> Result<Matrix> {
        self.c.zero_morphism(a, b)
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.c.addition_for_morphisms(f, g)
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        self.c.additive_inverse_for_morphisms(f)
    }
}

impl HasZeroObject for Stubborn {
    fn zero_object(&self) -> Result<usize> {
        self.c.zero_object()
    }
    fn universal_morphism_into_zero_object(&self, a: &usize) -> Result<Matrix> {
        self.c.universal_morphism_into_zero_object(a)
    }
    fn universal_morphism_from_zero_object(&self, a: &usize) -> Result<Matrix> {
        self.c.universal_morphism_from_zero_object(a)
    }
}

impl HasKernels for Stubborn {
    fn kernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        self.c.kernel(f)
    }
    fn kernel_lift(&self, f: &Matrix, kernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        self.c.kernel_lift(f, kernel, tau)
    }
}

impl HasCokernels for Stubborn {
    fn cokernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        self.c.cokernel(f)
    }
    fn cokernel_colift(&self, f: &Matrix, cokernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        self.c.cokernel_colift(f, cokernel, tau)
    }
}

impl HasDirectSums for Stubborn {
    fn direct_sum(&self, summands: &[usize]) -> Result<BiproductOf<Self>> {
        self.c.direct_sum(summands)
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        self.c.universal_morphism_into_direct_sum(sum, test, tau)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        self.c.universal_morphism_from_direct_sum(sum, test, tau)
    }
}

impl IsomorphismTests for Stubborn {
    fn is_monomorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_monomorphism(f)
    }
    fn is_epimorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_epimorphism(f)
    }
    fn is_isomorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_isomorphism(f)
    }
    fn inverse(&self, f: &Matrix) -> Result<Matrix> {
        self.c.inverse(f)
    }
}

impl HasLifts for Stubborn {
    fn lift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        let refused = !self.c.is_isomorphism(beta)?
            && match self.along {
                Along::Epis => self.c.is_epimorphism(beta)?,
                Along::Monos => self.c.is_monomorphism(beta)?,
            };
        if refused {
            return Ok(None);
        }
        self.c.lift(alpha, beta)
    }
    fn colift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        self.c.colift(alpha, beta)
    }
}

/// Without a lift along `g_k` (as if the cycles were not projective) the
/// connecting morphism goes through the pullback of the cycles and `g_k`,
/// and is the same map (fa69d4b reported [`Error::NoLift`] there); without
/// one along `f_{k−1}`, which contradicts exactness, it is
/// [`Error::UniversalPropertyFails`]. The snake example, where `g_1` and
/// `f_0` are not isomorphisms.
#[test]
fn the_errors_of_the_connecting_morphism() {
    let c = MatrixCategory::new(3).unwrap();
    for (along, expected) in [
        (Along::Epis, None),
        (Along::Monos, Some("UniversalPropertyFails")),
    ] {
        let s = Stubborn { c, along };
        let ch = ChainComplexes::new(s.clone(), 0, 2).unwrap();
        let a = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
        let b = ch
            .complex(vec![2, 2], vec![m(&c, 2, 2, &[0, 0, 1, 0])])
            .unwrap();
        let q = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
        let (iota, pi) = (m(&c, 1, 2, &[1, 0]), m(&c, 2, 1, &[0, 1]));
        let f = ch.chain_map(&a, &b, vec![iota.clone(), iota]).unwrap();
        let g = ch.chain_map(&b, &q, vec![pi.clone(), pi]).unwrap();
        let name = |e: Error| format!("{e:?}");
        let delta = ch.connecting_morphism(&f, &g, 1).map_err(name);
        let les = ch.long_exact_sequence(&f, &g).map_err(name);
        match expected {
            Some(expected) => {
                assert!(delta.unwrap_err().starts_with(expected), "{along:?}");
                assert!(les.unwrap_err().starts_with(expected), "{along:?}");
            }
            None => {
                // The same map as with every lift available.
                let plain = ChainComplexes::new(c, 0, 2).unwrap();
                let pa = plain.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
                let pb = plain
                    .complex(vec![2, 2], vec![m(&c, 2, 2, &[0, 0, 1, 0])])
                    .unwrap();
                let pq = plain.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
                let (iota, pi) = (m(&c, 1, 2, &[1, 0]), m(&c, 2, 1, &[0, 1]));
                let pf = plain.chain_map(&pa, &pb, vec![iota.clone(), iota]).unwrap();
                let pg = plain.chain_map(&pb, &pq, vec![pi.clone(), pi]).unwrap();
                let expected = plain.connecting_morphism(&pf, &pg, 1).unwrap();
                assert_eq!(delta.unwrap(), expected);
                assert_eq!(les.unwrap(), plain.long_exact_sequence(&pf, &pg).unwrap());
                ch.check_long_exact_sequence(&f, &g).unwrap();
            }
        }
        // At the lowest degree no lift is needed.
        assert!(ch.connecting_morphism(&f, &g, 0).is_ok());
        // Not short exact, not composable, outside the window.
        assert!(matches!(
            ch.connecting_morphism(&g, &g, 1),
            Err(Error::NotComposable)
        ));
        let zero = ch.zero_morphism(&b, &q).unwrap();
        assert!(matches!(
            ch.connecting_morphism(&f, &zero, 1),
            Err(Error::NotWellDefined(_))
        ));
        let not_mono = ch.zero_morphism(&a, &b).unwrap();
        assert!(matches!(
            ch.connecting_morphism(&not_mono, &g, 1),
            Err(Error::NotWellDefined(_))
        ));
        assert!(matches!(
            ch.connecting_morphism(&f, &g, 2),
            Err(Error::OutOfRange { .. })
        ));
    }
}

/// The universal morphisms refuse test maps that do not form a cone
/// ([`Error::NotACone`]), also when the objects agree degreewise. fa69d4b
/// lifted such maps degreewise and checked only that the result is a chain
/// map: it returned `NotWellDefined` for some, and for others a morphism
/// whose composite with the leg is not the test map (its source or range
/// is another complex), as `Ok`.
#[test]
fn universal_morphisms_refuse_non_cones() {
    let (ch, objects) = small(3);
    let (f1, d, zero_d) = (&objects[1], &objects[2], &objects[3]);
    let z = ch.zero_object().unwrap();
    // `D` and `(F –0→ F)` have the same objects.
    let f = ch.identity_morphism(d);
    let kernel = ch.kernel(&f).unwrap();
    let tau = ch.identity_morphism(zero_d);
    assert_eq!(
        ch.kernel_lift(&f, &kernel, &tau).map(|_| ()),
        Err(Error::NotACone)
    );
    let cokernel = ch.cokernel(&f).unwrap();
    assert_eq!(
        ch.cokernel_colift(&f, &cokernel, &tau).map(|_| ()),
        Err(Error::NotACone)
    );
    // The kernel of `D → 0` is `D`; the zero map `D → (F –0→ F)` is killed
    // degreewise, and its degreewise lift `0: D → D` is a chain map (fa69d4b
    // returned it).
    let to_zero = ch.zero_morphism(d, &z).unwrap();
    let kernel = ch.kernel(&to_zero).unwrap();
    let zero_map = ch.zero_morphism(d, zero_d).unwrap();
    assert_eq!(
        ch.kernel_lift(&to_zero, &kernel, &zero_map).map(|_| ()),
        Err(Error::NotACone)
    );
    let from_zero = ch.zero_morphism(&z, d).unwrap();
    let cokernel = ch.cokernel(&from_zero).unwrap();
    let zero_map = ch.zero_morphism(zero_d, d).unwrap();
    assert_eq!(
        ch.cokernel_colift(&from_zero, &cokernel, &zero_map)
            .map(|_| ()),
        Err(Error::NotACone)
    );
    let sum = ch.direct_sum(&[d.clone(), d.clone()]).unwrap();
    let ids = [f.clone(), f.clone()];
    assert!(ch.universal_morphism_into_direct_sum(&sum, d, &ids).is_ok());
    assert_eq!(
        ch.universal_morphism_into_direct_sum(&sum, zero_d, &ids)
            .map(|_| ()),
        Err(Error::NotACone)
    );
    assert_eq!(
        ch.universal_morphism_from_direct_sum(&sum, zero_d, &ids)
            .map(|_| ()),
        Err(Error::NotACone)
    );
    assert!(matches!(
        ch.universal_morphism_into_direct_sum(&sum, d, &ids[..1]),
        Err(Error::WrongLength { .. })
    ));
    // Into `F[1] ⊕ F[1]` every family of components is a chain map, from
    // any complex: maps out of `D`, with `(F –0→ F)` as the test object
    // (fa69d4b returned a map out of the test object).
    let sum = ch.direct_sum(&[f1.clone(), f1.clone()]).unwrap();
    let c = *ch.category();
    let out_of_d = ch
        .chain_map(d, f1, vec![m(&c, 1, 0, &[]), m(&c, 1, 1, &[1])])
        .unwrap();
    let taus = [out_of_d.clone(), out_of_d];
    assert!(
        ch.universal_morphism_into_direct_sum(&sum, d, &taus)
            .is_ok()
    );
    assert_eq!(
        ch.universal_morphism_into_direct_sum(&sum, zero_d, &taus)
            .map(|_| ()),
        Err(Error::NotACone)
    );
}

/// The connecting morphisms through the pullback (every lift along a
/// non-invertible epimorphism refused) are those through a lift, on random
/// short exact sequences: the whole long exact sequence agrees.
#[test]
fn the_pullback_route_agrees_with_the_lift_on_random_sequences() {
    for (p, length) in [(2, 4), (3, 4), (5, 3)] {
        let r = Random::new(p, 0, length);
        let fp = &r.fp;
        let stubborn = Stubborn {
            c: r.c,
            along: Along::Epis,
        };
        let sch = ChainComplexes::new(stubborn, 0, length).unwrap();
        let mut rng = Lcg(77 + u64::from(p) * 13 + length as u64);
        for _ in 0..8 {
            let (dims, ds) = r.random_complex(&mut rng, 5);
            let pair = random_pair(fp, &mut rng, &dims, &ds);
            let to = |x: &[M]| -> Vec<Matrix> { x.iter().map(|d| d.to(&r.c)).collect() };
            let b = r.complex(&dims, &ds);
            let a = r.complex(&pair.a_dims, &pair.a_ds);
            let c = r.complex(&pair.c_dims, &pair.c_ds);
            let f = r.chain_map(&a, &b, &pair.f);
            let g = r.chain_map(&b, &c, &pair.g);
            let sb = sch.complex(dims.clone(), to(&ds)).unwrap();
            let sa = sch.complex(pair.a_dims.clone(), to(&pair.a_ds)).unwrap();
            let sc = sch.complex(pair.c_dims.clone(), to(&pair.c_ds)).unwrap();
            let sf = sch.chain_map(&sa, &sb, to(&pair.f)).unwrap();
            let sg = sch.chain_map(&sb, &sc, to(&pair.g)).unwrap();
            assert_eq!(
                sch.long_exact_sequence(&sf, &sg).unwrap(),
                r.ch.long_exact_sequence(&f, &g).unwrap()
            );
            sch.check_long_exact_sequence(&sf, &sg).unwrap();
        }
    }
}

/// The homology dimensions of a complex, by the crate.
fn betti_of(ch: &ChainComplexes<MatrixCategory>, x: &ChainComplex<MatrixCategory>) -> Vec<usize> {
    (0..ch.length())
        .map(|k| {
            ch.homology_object(x, ch.lowest_degree() + k as i64)
                .unwrap()
        })
        .collect()
}

/// A random complex and a random chain map out of it into another, over a
/// window.
fn random_map(
    r: &Random,
    rng: &mut Lcg,
    top: usize,
) -> (
    ChainComplex<MatrixCategory>,
    ChainComplex<MatrixCategory>,
    ChainMap<MatrixCategory>,
) {
    let (xd, xs) = r.random_complex(rng, top);
    let (yd, ys) = r.random_complex(rng, top);
    let f = r.random_chain_map(rng, (&xd, &xs), (&yd, &ys));
    let (x, y) = (r.complex(&xd, &xs), r.complex(&yd, &ys));
    let f = r.chain_map(&x, &y, &f);
    (x, y, f)
}

#[test]
fn padding_restriction_and_shifts() {
    let r = Random::new(3, -1, 4);
    let mut rng = Lcg(901);
    let wide = r.ch.widened(2, 3).unwrap();
    assert_eq!((wide.lowest_degree(), wide.length()), (-3, 9));
    for _ in 0..10 {
        let (x, _, f) = random_map(&r, &mut rng, 4);
        let padded = r.ch.pad(&x, &wide).unwrap();
        let betti = betti_of(&r.ch, &x);
        let wide_betti = betti_of(&wide, &padded);
        assert_eq!(wide_betti[2..6], betti[..]);
        assert!(
            wide_betti[..2]
                .iter()
                .chain(&wide_betti[6..])
                .all(|&b| b == 0)
        );
        assert_eq!(r.ch.restrict(&padded, &wide).unwrap(), x);
        let pf = r.ch.pad_map(&f, &wide).unwrap();
        assert_eq!(
            r.ch.restrict_map(&pf, &wide).unwrap().components(),
            f.components()
        );
        // Shifts: `H_k(X[n]) = H_{k+n}(X)`, and `X[n][−n] = X`.
        for n in [-2i64, -1, 1, 3] {
            let shifted = r.ch.shifted(n).unwrap();
            let xn = r.ch.shift(&x, n).unwrap();
            assert_eq!(xn.lowest_degree(), -1 - n);
            assert_eq!(betti_of(&shifted, &xn), betti);
            assert_eq!(shifted.shift(&xn, -n).unwrap(), x);
            let fnn = r.ch.shift_map(&f, n).unwrap();
            assert_eq!(
                shifted.shift_map(&fnn, -n).unwrap().components(),
                f.components()
            );
        }
    }
    // A complex with a nonzero object outside does not restrict; other
    // windows are refused.
    let (x, _, _) = random_map(&r, &mut rng, 4);
    let narrow = ChainComplexes::new(r.c, 0, 2).unwrap();
    let nonzero =
        r.ch.complex(vec![1, 1, 1, 1], vec![m(&r.c, 1, 1, &[0]); 3])
            .unwrap();
    assert!(matches!(
        narrow.restrict(&nonzero, &r.ch),
        Err(Error::NotWellDefined(_))
    ));
    assert!(matches!(wide.pad(&x, &r.ch), Err(Error::CategoryMismatch)));
}

#[test]
fn truncations_keep_the_homology_on_their_side() {
    let r = Random::new(5, 0, 5);
    let mut rng = Lcg(77);
    for _ in 0..10 {
        let (x, _, _) = random_map(&r, &mut rng, 4);
        let betti = betti_of(&r.ch, &x);
        for n in -1..=5i64 {
            let (above, into) = r.ch.good_truncation_above(&x, n).unwrap();
            let (below, onto) = r.ch.good_truncation_below(&x, n).unwrap();
            let (ba, bb) = (betti_of(&r.ch, &above), betti_of(&r.ch, &below));
            for k in 0..5i64 {
                let i = k as usize;
                if k >= n {
                    assert_eq!(ba[i], betti[i]);
                    let h = r.ch.homology_morphism(&into, k).unwrap();
                    assert!(r.c.is_isomorphism(&h).unwrap());
                } else {
                    assert_eq!(ba[i], 0);
                }
                if k <= n {
                    assert_eq!(bb[i], betti[i]);
                    let h = r.ch.homology_morphism(&onto, k).unwrap();
                    assert!(r.c.is_isomorphism(&h).unwrap());
                } else {
                    assert_eq!(bb[i], 0);
                }
            }
            // `σ_{≤n} X → X → σ_{≥n+1} X` is short exact, with its long
            // exact sequence.
            let (low, inclusion) = r.ch.brutal_truncation_below(&x, n).unwrap();
            let (_, projection) = r.ch.brutal_truncation_above(&x, n + 1).unwrap();
            assert_eq!(inclusion.source(), &low);
            r.ch.check_long_exact_sequence(&inclusion, &projection)
                .unwrap();
        }
    }
}

#[test]
fn the_mapping_cone_and_its_triangle() {
    let r = Random::new(3, 0, 4);
    let mut rng = Lcg(4242);
    for _ in 0..12 {
        let (x, _, f) = random_map(&r, &mut rng, 4);
        let cone = r.ch.mapping_cone(&f).unwrap();
        let wide = &cone.complexes;
        assert_eq!((wide.lowest_degree(), wide.length()), (0, 5));
        // The triangle is short exact, and its connecting morphism is `H(f)`.
        wide.check_long_exact_sequence(&cone.inclusion, &cone.projection)
            .unwrap();
        let fx = r.ch.pad_map(&f, wide).unwrap();
        for k in 1..5i64 {
            let delta = wide
                .connecting_morphism(&cone.inclusion, &cone.projection, k)
                .unwrap();
            let hf = wide.homology_morphism(&fx, k - 1).unwrap();
            // Equal as matrices: `H_k(X[−1])` and `H_{k−1}(X)` are computed
            // with the same bases (the kernels and cokernels of `±d`).
            assert_eq!(delta, hf);
        }
        // `f` is a quasi-isomorphism iff the cone is acyclic; over a field,
        // iff it is a homotopy equivalence, iff the cone is contractible.
        let quasi = (0..4i64).all(|k| {
            let h = r.ch.homology_morphism(&f, k).unwrap();
            r.c.is_isomorphism(&h).unwrap()
        });
        let acyclic = betti_of(wide, &cone.cone).iter().all(|&b| b == 0);
        assert_eq!(quasi, acyclic);
        assert_eq!(r.ch.is_homotopy_equivalence(&f).unwrap(), quasi);
        assert_eq!(wide.is_contractible(&cone.cone).unwrap(), acyclic);
        let _ = x;
    }
    // The cone of the identity is contractible.
    let (x, _, _) = random_map(&r, &mut rng, 4);
    let id = r.ch.identity_morphism(&x);
    assert!(r.ch.is_homotopy_equivalence(&id).unwrap());
}

#[test]
fn homotopies_are_found_exactly_between_maps_equal_on_homology() {
    let r = Random::new(2, -1, 4);
    let fp = &r.fp;
    let mut rng = Lcg(31337);
    let mut found = 0;
    for _ in 0..16 {
        let (xd, xs) = r.random_complex(&mut rng, 4);
        let (yd, ys) = r.random_complex(&mut rng, 4);
        let (x, y) = (r.complex(&xd, &xs), r.complex(&yd, &ys));
        let f = r.chain_map(
            &x,
            &y,
            &r.random_chain_map(&mut rng, (&xd, &xs), (&yd, &ys)),
        );
        // `g = f + d h + h d` for a random `h`.
        let h: Vec<Matrix> = (0..3)
            .map(|k| rng.matrix(fp.p, xd[k], yd[k + 1]).to(&r.c))
            .collect();
        let h = r.ch.chain_homotopy(&x, &y, h).unwrap();
        let g =
            r.ch.addition_for_morphisms(&f, &r.ch.homotopic_map(&h).unwrap())
                .unwrap();
        assert!(r.ch.is_homotopy_between(&h, &g, &f).unwrap());
        let solved = r.ch.homotopy_between(&g, &f).unwrap().unwrap();
        assert!(r.ch.is_homotopy_between(&solved, &g, &f).unwrap());
        // Another random map: homotopic iff equal on homology.
        let e = r.chain_map(
            &x,
            &y,
            &r.random_chain_map(&mut rng, (&xd, &xs), (&yd, &ys)),
        );
        let on_homology = (-1..3i64).all(|k| {
            r.ch.homology_morphism(&e, k).unwrap() == r.ch.homology_morphism(&f, k).unwrap()
        });
        assert_eq!(r.ch.are_homotopic(&e, &f).unwrap(), on_homology);
        found += usize::from(on_homology);
        // Contractible iff acyclic.
        let acyclic = betti_of(&r.ch, &x).iter().all(|&b| b == 0);
        assert_eq!(r.ch.is_contractible(&x).unwrap(), acyclic);
    }
    assert!(found < 16);
}
