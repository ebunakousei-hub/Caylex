//! Timing of the matrix category over `F_2`, `F_257` and `F_{2^31 − 1}`:
//! composition, rank, kernels and cokernels with their lifts, lifts,
//! inverses, the derived fiber products and pushouts, and the functors
//! from and to finite sets.
//!
//! `cargo run --release -p caylex-cap --example matrices_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 3), in seconds, on fixed
//! pseudo-random inputs (so two builds can be compared row for row). The
//! square matrices are `N × N` with `N = 400`, of rank `N/2` where a
//! kernel should be non-trivial.
use caylex_cap::functor::instances::{Linearization, UnderlyingSet};
use caylex_cap::{
    Category, FinMap, Functor, HasCokernels, HasFiberProducts, HasImages, HasKernels, HasLifts,
    HasPushouts, IsomorphismTests, Matrix, MatrixCategory,
};
use std::hint::black_box;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % u64::from(n.max(1))) as u32
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic();
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
    fn low_rank(&mut self, c: &MatrixCategory, rows: usize, cols: usize, rank: usize) -> Matrix {
        let a = self.matrix(c, rows, rank);
        let b = self.matrix(c, rank, cols);
        c.pre_compose(&a, &b).unwrap()
    }
}

struct Bench {
    reps: usize,
}
impl Bench {
    fn run<T>(&self, name: &str, size: impl Fn(&T) -> String, mut f: impl FnMut() -> T) -> T {
        let mut times = Vec::with_capacity(self.reps);
        let mut last = None;
        for _ in 0..self.reps {
            drop(last.take());
            let start = Instant::now();
            let x = black_box(f());
            times.push(start.elapsed().as_secs_f64());
            last = Some(x);
        }
        times.sort_by(f64::total_cmp);
        let x = last.expect("at least one repetition");
        println!("| {name} | {} | {:.4} |", size(&x), times[times.len() / 2]);
        x
    }
}

fn shape(m: &Matrix) -> String {
    format!("{} × {}", m.rows(), m.cols())
}

fn main() {
    let reps = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(3usize);
    let b = Bench { reps };
    let n = 400;
    println!("| construction | result | median (s) |");
    println!("|---|---|---|");
    for p in [2, 257, 2_147_483_647] {
        let c = MatrixCategory::new(p).unwrap();
        let mut rng = Rng(7);
        let a = rng.matrix(&c, n, n);
        let half = rng.low_rank(&c, n, n, n / 2);
        let x = rng.matrix(&c, n, n);
        b.run(&format!("p = {p}: A · B"), shape, || {
            c.pre_compose(&a, &x).unwrap()
        });
        b.run(
            &format!("p = {p}: rank"),
            |r: &usize| r.to_string(),
            || c.rank(&half),
        );
        let k = b.run(
            &format!("p = {p}: kernel (rank N/2)"),
            |k: &caylex_cap::ConeOf<MatrixCategory>| k.vertex.to_string(),
            || c.kernel(&half).unwrap(),
        );
        let q = b.run(
            &format!("p = {p}: cokernel (rank N/2)"),
            |q: &caylex_cap::ConeOf<MatrixCategory>| q.vertex.to_string(),
            || c.cokernel(&half).unwrap(),
        );
        let through_kernel = c
            .pre_compose(&rng.matrix(&c, n, k.vertex), &k.legs[0])
            .unwrap();
        b.run(&format!("p = {p}: kernel lift"), shape, || {
            c.kernel_lift(&half, &k, &through_kernel).unwrap()
        });
        let through_cokernel = c
            .pre_compose(&q.legs[0], &rng.matrix(&c, q.vertex, n))
            .unwrap();
        b.run(&format!("p = {p}: cokernel colift"), shape, || {
            c.cokernel_colift(&half, &q, &through_cokernel).unwrap()
        });
        let target = c.pre_compose(&x, &a).unwrap();
        b.run(
            &format!("p = {p}: lift X · A = B"),
            |l: &Option<Matrix>| l.as_ref().map_or("none".into(), shape),
            || c.lift(&target, &a).unwrap(),
        );
        b.run(
            &format!("p = {p}: inverse"),
            |i: &Option<Matrix>| i.as_ref().map_or("singular".into(), shape),
            || c.inverse(&a).ok(),
        );
        b.run(
            &format!("p = {p}: image factorization"),
            |f: &caylex_cap::ImageFactorization<usize, Matrix>| f.image.to_string(),
            || c.image_factorization(&half).unwrap(),
        );
        let g = rng.low_rank(&c, n, n, n / 2);
        b.run(
            &format!("p = {p}: fiber product of two (derived)"),
            |f: &caylex_cap::ConeOf<MatrixCategory>| f.vertex.to_string(),
            || c.fiber_product(&[half.clone(), g.clone()]).unwrap(),
        );
        b.run(
            &format!("p = {p}: pushout of two (derived)"),
            |f: &caylex_cap::ConeOf<MatrixCategory>| f.vertex.to_string(),
            || c.pushout(&[half.clone(), g.clone()]).unwrap(),
        );
    }
    // The functors between finite sets and matrices.
    let c = MatrixCategory::new(2).unwrap();
    let mut rng = Rng(11);
    let a = rng.matrix(&c, 20, 20);
    b.run(
        "U: F_2^20 → F_2^20 as a map of 2^20 elements",
        |f: &FinMap| f.source().to_string(),
        || UnderlyingSet::new(c).apply_morphism(&a).unwrap(),
    );
    let f = FinMap::new(4000, 4000, (0..4000).map(|_| rng.below(4000)).collect()).unwrap();
    b.run(
        "L: a map of 4000 elements as a 4000 × 4000 matrix",
        shape,
        || Linearization::new(c).apply_morphism(&f).unwrap(),
    );
}
