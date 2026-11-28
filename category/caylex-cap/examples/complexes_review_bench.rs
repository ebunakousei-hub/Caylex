//! Timing of the constructions of round 6 on complexes (review of
//! 2026-11-28): homotopies (`homotopy_between`, contractibility, homotopy
//! equivalence by the cone), good truncations, the mapping cone, and the
//! long exact sequence of complexes of modules whose connecting morphisms
//! go through the pullback.
//!
//! `cargo run --release -p caylex-cap --example complexes_review_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 5), in seconds, on fixed
//! pseudo-random inputs, with a digest of the result, so that two builds can
//! be compared row for row (the digests must agree). The example uses only
//! the public API of round 6, so it builds against that version too.
use caylex_bsgs::PermutationGroup;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::representations::{Representation, Representations};
use caylex_cap::{
    Category, HasCokernels, HasKernels, IsomorphismTests, Matrix, MatrixCategory, PreAdditive,
};
use caylex_permutation::Permutation;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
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
    filter: Option<String>,
}
impl Bench {
    fn run<T: std::fmt::Debug>(&self, name: &str, mut f: impl FnMut() -> T) -> Option<T> {
        if self
            .filter
            .as_ref()
            .is_some_and(|w| !name.contains(w.as_str()))
        {
            return None;
        }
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
        let mut hasher = DefaultHasher::new();
        format!("{x:?}").hash(&mut hasher);
        println!(
            "| {name} | {:.6} | {:016x} |",
            times[times.len() / 2],
            hasher.finish()
        );
        Some(x)
    }
}

type Complexes = ChainComplexes<MatrixCategory>;
type Complex = ChainComplex<MatrixCategory>;
type Map = ChainMap<MatrixCategory>;

/// A complex of the shape `(L, h, r)` in the window `[0, L)`: `h` spheres in
/// each degree and `r` discs across each pair of adjacent degrees, in random
/// bases (as `complexes_bench`).
fn shaped(ch: &Complexes, rng: &mut Rng, h: usize, r: usize) -> Complex {
    let c = *ch.category();
    let length = ch.length();
    let rank = |k: usize| if k == 0 || k >= length { 0 } else { r };
    let dims: Vec<usize> = (0..length).map(|k| h + rank(k) + rank(k + 1)).collect();
    let bases: Vec<(Matrix, Matrix)> = dims.iter().map(|&n| rng.invertible(&c, n)).collect();
    let mut differentials = Vec::with_capacity(length - 1);
    for k in 1..length {
        let (rows, cols) = (dims[k], dims[k - 1]);
        let mut entries = vec![0; rows * cols];
        for i in 0..rank(k) {
            entries[(h + i) * cols + h + rank(k - 1) + i] = 1;
        }
        let standard = c.matrix(rows, cols, entries).unwrap();
        let d = c
            .pre_compose(
                &c.pre_compose(&bases[k].0, &standard).unwrap(),
                &bases[k - 1].1,
            )
            .unwrap();
        differentials.push(d);
    }
    ch.complex(dims, differentials).unwrap()
}

/// `id + d s + s d` for a random `s`.
fn homotopic_to_identity(ch: &Complexes, rng: &mut Rng, x: &Complex) -> Map {
    let c = *ch.category();
    let s = (0..ch.length() - 1)
        .map(|k| rng.matrix(&c, x.objects()[k], x.objects()[k + 1]))
        .collect();
    let s = ch.chain_homotopy(x, x, s).unwrap();
    ch.addition_for_morphisms(&ch.identity_morphism(x), &ch.homotopic_map(&s).unwrap())
        .unwrap()
}

fn matrices(b: &Bench, p: u32, length: usize, h: usize, r: usize) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, length).unwrap();
    let mut rng = Rng(7 + u64::from(p) + length as u64);
    let x = shaped(&ch, &mut rng, h, r);
    let tag = format!(
        "p = {p}, (L, h, r) = ({length}, {h}, {r}), dims ≤ {}",
        x.objects().iter().max().unwrap()
    );
    let g = homotopic_to_identity(&ch, &mut rng, &x);
    let id = ch.identity_morphism(&x);
    b.run(
        &format!("{tag}: homotopy_between(id + dh + hd, id)"),
        || {
            ch.homotopy_between(&g, &id)
                .unwrap()
                .map(|h| h.components().to_vec())
        },
    );
    b.run(&format!("{tag}: is_contractible"), || {
        ch.is_contractible(&x).unwrap()
    });
    b.run(
        &format!("{tag}: is_homotopy_equivalence(id + dh + hd)"),
        || ch.is_homotopy_equivalence(&g).unwrap(),
    );
    b.run(&format!("{tag}: good truncations, every degree"), || {
        (0..length as i64)
            .map(|n| {
                let (above, _) = ch.good_truncation_above(&x, n).unwrap();
                let (below, _) = ch.good_truncation_below(&x, n).unwrap();
                (above.objects().to_vec(), below.objects().to_vec())
            })
            .collect::<Vec<_>>()
    });
    b.run(&format!("{tag}: mapping cone of id + dh + hd"), || {
        let cone = ch.mapping_cone(&g).unwrap();
        cone.cone.differentials().to_vec()
    });
}

fn cyclic(n: u32) -> PermutationGroup {
    let images: Vec<u32> = (0..n).map(|i| (i + 1) % n).collect();
    PermutationGroup::new(n as usize, vec![Permutation::new(images).unwrap()]).unwrap()
}

/// A complex `R` of free modules over `F_2[Z/n]` (`n` a power of 2),
/// copied `copies` times in each degree (`d = 1 + τ`, `τ = σ^{n/2}`), and
/// `φ = d` in each degree:
/// `0 → ker φ → R → coker → 0`, whose quotient has cycles that do not lift
/// (the pullback route at every degree).
fn modules(b: &Bench, n: u32, length: usize, copies: usize) {
    let reps = Representations::of_group(&cyclic(n), 2, 64).unwrap();
    let field = *reps.field();
    let sigma = reps.category().generating_set()[0];
    let p = reps.representable(0).unwrap();
    let sum: Representation = if copies == 1 {
        p.clone()
    } else {
        caylex_cap::HasDirectSums::direct_sum(&reps, &vec![p.clone(); copies])
            .unwrap()
            .vertex
    };
    let dim = sum.dimension();
    // `1 + τ` on the sum, `τ = σ^{n/2}` of order 2, so `(1 + τ)² = 0`.
    let mut tau = field.identity_morphism(&dim);
    for _ in 0..n / 2 {
        tau = field.pre_compose(&tau, sum.map(sigma)).unwrap();
    }
    let one_plus = field
        .addition_for_morphisms(&field.identity_morphism(&dim), &tau)
        .unwrap();
    let phi_k = reps.morphism(&sum, &sum, vec![one_plus]).unwrap();
    let ch = ChainComplexes::new(reps.clone(), 0, length).unwrap();
    let x = ch
        .complex(vec![sum.clone(); length], vec![phi_k.clone(); length - 1])
        .unwrap();
    let phi = ch.chain_map(&x, &x, vec![phi_k; length]).unwrap();
    let f = ch.kernel(&phi).unwrap().legs[0].clone();
    let g = ch.cokernel(&f).unwrap().legs[0].clone();
    let tag = format!("F_2[Z/{n}], {copies} copies, L = {length}");
    b.run(&format!("{tag}: long exact sequence (pullback)"), || {
        ch.long_exact_sequence(&f, &g)
            .unwrap()
            .iter()
            .map(|m| m.components().to_vec())
            .collect::<Vec<_>>()
    });
    b.run(&format!("{tag}: connecting morphism, degree 1"), || {
        ch.connecting_morphism(&f, &g, 1)
            .unwrap()
            .components()
            .to_vec()
    });
    let small = ChainComplexes::new(reps.clone(), 0, length.min(3)).unwrap();
    let xs = small
        .complex(
            vec![sum.clone(); length.min(3)],
            x.differentials()[..length.min(3) - 1].to_vec(),
        )
        .unwrap();
    b.run(&format!("{tag}: is_contractible (window of 3)"), || {
        small.is_contractible(&xs).unwrap()
    });
    // `id + d s + s d`, `s` the identity of the module in each degree.
    let s = (0..small.length() - 1)
        .map(|_| reps.identity_morphism(&sum))
        .collect();
    let s = small.chain_homotopy(&xs, &xs, s).unwrap();
    let id = small.identity_morphism(&xs);
    let near = small
        .addition_for_morphisms(&id, &small.homotopic_map(&s).unwrap())
        .unwrap();
    b.run(
        &format!("{tag}: homotopy_between(id + ds + sd, id) (window of 3)"),
        || {
            small
                .homotopy_between(&near, &id)
                .unwrap()
                .map(|h| h.components().to_vec())
        },
    );
    b.run(
        &format!("{tag}: is_homotopy_equivalence(id + ds + sd) (window of 3)"),
        || small.is_homotopy_equivalence(&near).unwrap(),
    );
}

fn main() {
    let reps = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(5);
    let filter = std::env::args().nth(2);
    let b = Bench { reps, filter };
    println!("| case | median s | digest |");
    println!("|---|---:|---|");
    for (p, length, h, r) in [
        (2, 5, 1, 2),
        (2, 6, 2, 3),
        (3, 5, 1, 2),
        (3, 6, 2, 3),
        (2, 8, 2, 4),
        (3, 8, 3, 5),
        (2, 10, 3, 6),
    ] {
        matrices(&b, p, length, h, r);
    }
    for (n, length, copies) in [(2, 4, 1), (4, 4, 1), (4, 5, 2), (8, 4, 1), (8, 5, 3)] {
        modules(&b, n, length, copies);
    }
}
