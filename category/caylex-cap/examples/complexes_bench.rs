//! Timing of the chain complexes over matrices: building a complex and a
//! chain map (both checked), the homology of every degree, the homology of
//! a chain map, kernels, cokernels and direct sums of complexes, the
//! connecting morphism and the long exact sequence (and its check) of `0 →
//! Z → X → X/Z → 0`, `Z` the cycles of `X`; and the listing of chain maps
//! with the category axioms on small complexes.
//!
//! `cargo run --release -p caylex-cap --example complexes_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 3), in seconds, on fixed
//! pseudo-random inputs, so two builds can be compared row for row. The
//! example uses only the public API of fa69d4b, so it builds against that
//! version too. A complex of the shape `(L, h, r)` lives in the window `[0,
//! L)`; it is a direct sum of `h` spheres in each degree and `r` discs `F
//! –id→ F` across each pair of adjacent degrees (so `dim X_k = h + 2r` at
//! the inner degrees and `dim H_k = h`), in random bases.
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::{
    Category, FiniteHomSets, HasCokernels, HasDirectSums, HasKernels, IsomorphismTests, Matrix,
    MatrixCategory, check,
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
    /// A random invertible `n × n` matrix and its inverse.
    fn invertible(&mut self, c: &MatrixCategory, n: usize) -> (Matrix, Matrix) {
        loop {
            let m = self.matrix(c, n, n);
            if let Ok(inverse) = c.inverse(&m) {
                return (m, inverse);
            }
        }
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
        println!("| {name} | {} | {:.5} |", size(&x), times[times.len() / 2]);
        x
    }
}

type Complexes = ChainComplexes<MatrixCategory>;
type Complex = ChainComplex<MatrixCategory>;
type Map = ChainMap<MatrixCategory>;

/// The objects and differentials of a random complex of the shape `(L, h,
/// r)` (see the module documentation).
fn random_complex(
    c: &MatrixCategory,
    rng: &mut Rng,
    length: usize,
    h: usize,
    r: usize,
) -> (Vec<usize>, Vec<Matrix>) {
    // `rank[k]` is the rank of `d_k: X_k → X_{k−1}` (none at `k = 0`).
    let rank = |k: usize| if k == 0 || k >= length { 0 } else { r };
    let dims: Vec<usize> = (0..length).map(|k| h + rank(k) + rank(k + 1)).collect();
    let bases: Vec<(Matrix, Matrix)> = dims.iter().map(|&n| rng.invertible(c, n)).collect();
    let mut differentials = Vec::with_capacity(length - 1);
    for k in 1..length {
        // In the standard basis `X_k = H ⊕ U ⊕ W` (`U` the tops of the
        // discs down to degree `k − 1`, `W` the bottoms of those from `k +
        // 1`), `d_k` maps `U_k` onto `W_{k−1}` identically.
        let (rows, cols) = (dims[k], dims[k - 1]);
        let mut entries = vec![0; rows * cols];
        for i in 0..rank(k) {
            entries[(h + i) * cols + h + rank(k - 1) + i] = 1;
        }
        let standard = c.matrix(rows, cols, entries).unwrap();
        // `P_k · d · P_{k−1}^{-1}`.
        let d = c
            .pre_compose_list(&[bases[k].0.clone(), standard, bases[k - 1].1.clone()])
            .unwrap();
        differentials.push(d);
    }
    (dims, differentials)
}

/// The cycles `Z` of `x` (zero differential) and their inclusion.
fn cycles(ch: &Complexes, x: &Complex) -> (Complex, Map) {
    let c = ch.category();
    let mut embeddings = vec![c.identity_morphism(&x.objects()[0])];
    for d in x.differentials() {
        embeddings.push(c.kernel(d).unwrap().legs[0].clone());
    }
    let dims: Vec<usize> = embeddings.iter().map(|e| e.rows()).collect();
    let zero = (1..dims.len())
        .map(|k| c.matrix(dims[k], dims[k - 1], vec![0; dims[k] * dims[k - 1]]))
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let z = ch.complex(dims, zero).unwrap();
    let inclusion = ch.chain_map(&z, x, embeddings).unwrap();
    (z, inclusion)
}

fn dims(x: &Complex) -> String {
    let o = x.objects();
    format!(
        "dims {}..{}",
        o.iter().min().unwrap(),
        o.iter().max().unwrap()
    )
}

fn large(b: &Bench, p: u32, length: usize, h: usize, r: usize) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, length).unwrap();
    let mut rng = Rng(11);
    let (objects, differentials) = random_complex(&c, &mut rng, length, h, r);
    let tag = format!("p = {p}, (L, h, r) = ({length}, {h}, {r})");
    let x = b.run(&format!("{tag}: complex (checked)"), dims, || {
        ch.complex(objects.clone(), differentials.clone()).unwrap()
    });
    b.run(
        &format!("{tag}: homology of every degree"),
        |h: &Vec<usize>| format!("max {}", h.iter().max().unwrap()),
        || {
            (0..length as i64)
                .map(|k| ch.homology_object(&x, k).unwrap())
                .collect::<Vec<_>>()
        },
    );
    let identities: Vec<Matrix> = x.objects().iter().map(|o| c.identity_morphism(o)).collect();
    b.run(
        &format!("{tag}: chain map (checked), the identity"),
        |f: &Map| f.components().len().to_string(),
        || ch.chain_map(&x, &x, identities.clone()).unwrap(),
    );
    let (z, inclusion) = cycles(&ch, &x);
    b.run(
        &format!("{tag}: homology of Z → X, every degree"),
        |h: &Vec<Matrix>| format!("{} maps", h.len()),
        || {
            (0..length as i64)
                .map(|k| ch.homology_morphism(&inclusion, k).unwrap())
                .collect::<Vec<_>>()
        },
    );
    let quotient = b.run(
        &format!("{tag}: cokernel of Z → X"),
        |q: &caylex_cap::ConeOf<Complexes>| dims(&q.vertex),
        || ch.cokernel(&inclusion).unwrap(),
    );
    let projection = quotient.legs[0].clone();
    b.run(
        &format!("{tag}: kernel of X → X/Z"),
        |k: &caylex_cap::ConeOf<Complexes>| dims(&k.vertex),
        || ch.kernel(&projection).unwrap(),
    );
    b.run(
        &format!("{tag}: direct sum X ⊕ Z"),
        |s: &caylex_cap::BiproductOf<Complexes>| dims(&s.vertex),
        || ch.direct_sum(&[x.clone(), z.clone()]).unwrap(),
    );
    let middle = (length / 2) as i64;
    b.run(
        &format!("{tag}: connecting morphism, degree L/2"),
        |d: &Matrix| format!("{} × {}", d.rows(), d.cols()),
        || {
            ch.connecting_morphism(&inclusion, &projection, middle)
                .unwrap()
        },
    );
    b.run(
        &format!("{tag}: long exact sequence"),
        |l: &Vec<Matrix>| format!("{} maps", l.len()),
        || ch.long_exact_sequence(&inclusion, &projection).unwrap(),
    );
    b.run(
        &format!("{tag}: check of the long exact sequence"),
        |_: &()| "exact".into(),
        || {
            ch.check_long_exact_sequence(&inclusion, &projection)
                .unwrap()
        },
    );
}

/// Small complexes over `F_2` in the window `[0, length)`: all with
/// objects of dimension at most `top` and a few differentials each.
fn small(b: &Bench, length: usize, top: usize) {
    let c = MatrixCategory::new(2).unwrap();
    let ch = ChainComplexes::new(c, 0, length).unwrap();
    let mut rng = Rng(5);
    let mut objects = Vec::new();
    while objects.len() < 6 {
        let dims: Vec<usize> = (0..length)
            .map(|_| rng.below(top as u32 + 1) as usize)
            .collect();
        let mut differentials: Vec<Matrix> = Vec::new();
        for k in 1..length {
            // A random differential with `d ; d = 0`: try a few.
            let mut d = rng.matrix(&c, dims[k], dims[k - 1]);
            for _ in 0..8 {
                let ok = k == 1
                    || c.pre_compose(&d, &differentials[k - 2])
                        .unwrap()
                        .entries()
                        .iter()
                        .all(|&e| e == 0);
                if ok {
                    break;
                }
                d = rng.matrix(&c, dims[k], dims[k - 1]);
            }
            differentials.push(d);
        }
        if let Ok(x) = ch.complex(dims, differentials) {
            objects.push(x);
        }
    }
    let tag = format!("F_2, window {length}, dims ≤ {top}");
    let limit = 1 << 20;
    b.run(
        &format!("{tag}: all chain maps among 6 complexes"),
        |n: &usize| format!("{n} maps"),
        || {
            let mut n = 0;
            for a in &objects {
                for x in &objects {
                    n += ch.morphisms(a, x, limit).unwrap().len();
                }
            }
            n
        },
    );
    b.run(
        &format!("{tag}: category axioms on 6 complexes"),
        |_: &()| "ok".into(),
        || check::category_axioms(&ch, &objects, limit).unwrap(),
    );
    b.run(
        &format!("{tag}: preadditive axioms on 6 complexes"),
        |_: &()| "ok".into(),
        || check::preadditive_axioms(&ch, &objects, limit).unwrap(),
    );
    let tests: Vec<Complex> = objects[..3].to_vec();
    let maps = ch.morphisms(&objects[0], &objects[1], limit).unwrap();
    b.run(
        &format!(
            "{tag}: kernel and cokernel checks, {} maps",
            maps.len().min(16)
        ),
        |_: &()| "ok".into(),
        || {
            for f in maps.iter().take(16) {
                check::kernel(&ch, f, &tests, limit).unwrap();
                check::cokernel(&ch, f, &tests, limit).unwrap();
            }
        },
    );
}

fn main() {
    let reps = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(3usize);
    let b = Bench { reps };
    println!("| operation | result | median (s) |");
    println!("|---|---|---|");
    large(&b, 3, 6, 10, 40);
    large(&b, 3, 40, 3, 12);
    large(&b, 2, 6, 20, 90);
    large(&b, 257, 120, 2, 6);
    small(&b, 3, 2);
    small(&b, 4, 2);
}
