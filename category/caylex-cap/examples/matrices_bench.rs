//! Timing of the matrix category over `F_2`, `F_257` and `F_{2^31 − 1}`:
//! composition, rank, kernels and cokernels with their lifts, lifts and
//! colifts, inverses, images, the derived equalizers, coequalizers, fiber
//! products and pushouts with their universal morphisms, many small
//! matrices, and the functors from and to finite sets.
//!
//! `cargo run --release -p caylex-cap --example matrices_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 3), in seconds, on fixed
//! pseudo-random inputs (so two builds can be compared row for row; the
//! example uses only the public API, so it builds against older versions
//! too). The square matrices are `N × N` with `N = 400`, of rank `N/2`
//! where a kernel should be non-trivial; the small ones are `8 × 8`, of
//! rank 4, ten thousand of them.
use caylex_cap::functor::instances::{Linearization, UnderlyingSet};
use caylex_cap::{
    Category, ConeOf, FinMap, Functor, HasCoequalizers, HasCokernels, HasEqualizers,
    HasFiberProducts, HasImages, HasKernels, HasLifts, HasPushouts, IsomorphismTests, Matrix,
    MatrixCategory, PreAdditive,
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

fn vertex(cone: &ConeOf<MatrixCategory>) -> String {
    cone.vertex.to_string()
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
        let k = b.run(&format!("p = {p}: kernel (rank N/2)"), vertex, || {
            c.kernel(&half).unwrap()
        });
        let q = b.run(&format!("p = {p}: cokernel (rank N/2)"), vertex, || {
            c.cokernel(&half).unwrap()
        });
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
        let pair = [half.clone(), g.clone()];
        let fp = b.run(
            &format!("p = {p}: fiber product of two (derived)"),
            vertex,
            || c.fiber_product(&pair).unwrap(),
        );
        let po = b.run(
            &format!("p = {p}: pushout of two (derived)"),
            vertex,
            || c.pushout(&pair).unwrap(),
        );
        // Rows added in the improvement round, with their own inputs. The
        // parallel pair differs by a matrix of rank N/4, so its equalizer
        // and coequalizer have dimension 3N/4.
        let mut rng = Rng(13);
        let parallel = [
            half.clone(),
            c.addition_for_morphisms(&half, &rng.low_rank(&c, n, n, n / 4))
                .unwrap(),
        ];
        let e = b.run(
            &format!("p = {p}: equalizer of two (derived)"),
            vertex,
            || c.equalizer(&parallel).unwrap(),
        );
        let ce = b.run(
            &format!("p = {p}: coequalizer of two (derived)"),
            vertex,
            || c.coequalizer(&parallel).unwrap(),
        );
        let u = rng.matrix(&c, n, e.vertex);
        let tau = c.pre_compose(&u, &e.legs[0]).unwrap();
        b.run(
            &format!("p = {p}: universal morphism into the equalizer"),
            shape,
            || {
                c.universal_morphism_into_equalizer(&parallel, &e, &tau)
                    .unwrap()
            },
        );
        let u = rng.matrix(&c, ce.vertex, n);
        let tau = c.pre_compose(&ce.legs[0], &u).unwrap();
        b.run(
            &format!("p = {p}: universal morphism from the coequalizer"),
            shape,
            || {
                c.universal_morphism_from_coequalizer(&parallel, &ce, &tau)
                    .unwrap()
            },
        );
        let u = rng.matrix(&c, n, fp.vertex);
        let tau: Vec<Matrix> = fp
            .legs
            .iter()
            .map(|l| c.pre_compose(&u, l).unwrap())
            .collect();
        b.run(
            &format!("p = {p}: universal morphism into the fiber product"),
            shape,
            || {
                c.universal_morphism_into_fiber_product(&pair, &fp, &tau)
                    .unwrap()
            },
        );
        let u = rng.matrix(&c, po.vertex, n);
        let tau: Vec<Matrix> = po
            .legs
            .iter()
            .map(|l| c.pre_compose(l, &u).unwrap())
            .collect();
        b.run(
            &format!("p = {p}: universal morphism from the pushout"),
            shape,
            || c.universal_morphism_from_pushout(&pair, &po, &tau).unwrap(),
        );
        b.run(
            &format!("p = {p}: lift along the kernel embedding"),
            |l: &Option<Matrix>| l.as_ref().map_or("none".into(), shape),
            || c.lift(&through_kernel, &k.legs[0]).unwrap(),
        );
        let target = c.pre_compose(&a, &x).unwrap();
        b.run(
            &format!("p = {p}: colift A · Z = B"),
            |l: &Option<Matrix>| l.as_ref().map_or("none".into(), shape),
            || c.colift(&target, &a).unwrap(),
        );
        b.run(
            &format!("p = {p}: is isomorphism"),
            |i: &bool| i.to_string(),
            || c.is_isomorphism(&a).unwrap(),
        );
        let small: Vec<Matrix> = (0..10_000).map(|_| rng.low_rank(&c, 8, 8, 4)).collect();
        b.run(
            &format!("p = {p}: 10 000 products of 8 × 8"),
            |s: &usize| s.to_string(),
            || {
                small
                    .iter()
                    .zip(small.iter().rev())
                    .map(|(f, g)| c.pre_compose(f, g).unwrap().entry(0, 0) as usize)
                    .sum::<usize>()
            },
        );
        b.run(
            &format!("p = {p}: 10 000 kernels of 8 × 8"),
            |s: &usize| s.to_string(),
            || {
                small
                    .iter()
                    .map(|m| c.kernel(m).unwrap().vertex)
                    .sum::<usize>()
            },
        );
        b.run(
            &format!("p = {p}: 10 000 kernel lifts of 8 × 8"),
            |s: &usize| s.to_string(),
            || {
                small
                    .iter()
                    .map(|m| {
                        let k = c.kernel(m).unwrap();
                        let lift = c.kernel_lift(m, &k, &k.legs[0]).unwrap();
                        lift.rows()
                    })
                    .sum::<usize>()
            },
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
