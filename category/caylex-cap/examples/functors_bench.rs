//! Timing of the functors and natural transformations of
//! `functor::instances`, on inputs whose results have about 10^6 elements
//! (up to 2^24 for the underlying set over `F_2`, and up to 2^20 · 20
//! entries for matrices): the underlying set of a matrix over `F_2`,
//! `F_3`, `F_5` and `F_1021`; the representable functors of finite sets,
//! of matrices and of a cyclic group, and the transformations between
//! them; restriction of graphs; linearization and the counit `L U ⇒ id`;
//! `− × A` and `(−)^A` on finite sets; and the functor axioms of a
//! representable as `check` runs them.
//!
//! `cargo run --release -p caylex-cap --example functors_bench [-- REPS
//! [FILTER]]`
//!
//! Each row is the median of `REPS` runs (default 5), in seconds, on fixed
//! pseudo-random inputs, so two builds can be compared row for row; with
//! `FILTER`, only the cases whose name contains it are run (on the same
//! inputs). Only the public API is used, so the same file runs against
//! older versions.
//!
//! **Allocator.** As in `csets_bench`, `main` first frees a 31 MiB block,
//! which raises glibc's `mmap` threshold to its maximum, so that the times
//! compare algorithms rather than allocation histories. The cases of a few
//! milliseconds still vary with what the cases before them allocated (by
//! up to 1.3× between two builds); `FILTER` runs them alone.
use caylex_cap::functor::instances::{
    ExponentialWith, Linearization, LinearizationCounit, ProductWith, Representable,
    RepresentableTransformation, Restriction, UnderlyingSet,
};
use caylex_cap::{
    CSet, Category, Copresheaves, FinMap, FinSets, FiniteCategory, Functor, HasTerminalObject,
    Matrix, MatrixCategory, NaturalMap, NaturalTransformation, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic() as usize;
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
}

struct Bench {
    reps: usize,
    /// Only the cases whose name contains this are run.
    filter: String,
}
impl Bench {
    fn run<T>(&self, name: &str, size: impl Fn(&T) -> String, mut f: impl FnMut() -> T) {
        if !name.contains(&self.filter) {
            return;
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
        println!("| {name} | {} | {:.6} |", size(&x), times[times.len() / 2]);
    }
}

fn map_size(f: &FinMap) -> String {
    format!("{} → {}", f.source(), f.range())
}
fn matrix_size(m: &Matrix) -> String {
    format!("{} × {}", m.rows(), m.cols())
}

/// The parallel pair `E ⇉ V` (objects `E = 0`, `V = 1`; morphisms `id_E`,
/// `id_V`, `s`, `t`).
fn graphs() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

/// A random graph with `v` vertices and `e` edges.
fn random_graph(category: &Arc<ValidatedFinCat>, rng: &mut Rng, v: usize, e: usize) -> CSet {
    let s = (0..e).map(|_| rng.below(v)).collect();
    let t = (0..e).map(|_| rng.below(v)).collect();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

/// The functor from the arrow `0 → 1` to graphs picking `s: E → V`.
fn source_map(arrow: &Arc<ValidatedFinCat>, graphs: &Arc<ValidatedFinCat>) -> FinFunctor {
    let morphisms = (0..arrow.morphism_count() as u32)
        .map(|f| {
            if arrow.is_identity(f) {
                arrow.dom(f)
            } else {
                2
            }
        })
        .collect();
    FinFunctor::new(Arc::clone(arrow), Arc::clone(graphs), vec![0, 1], morphisms).unwrap()
}

/// The one-object category of the cyclic group of order `n`.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

fn main() {
    // See "Allocator" above: harmless with other allocators.
    drop(black_box(vec![1u8; 31 << 20]));
    let mut args = std::env::args().skip(1);
    let reps = args
        .next()
        .map_or(5, |a| a.parse().expect("REPS is a number"));
    let filter = args.next().unwrap_or_default();
    let b = Bench { reps, filter };
    let mut rng = Rng(7);
    println!("| case | result | median (s) |");
    println!("|---|---|---|");

    // The underlying set of `A: F_p^n → F_p^m`, a map of `p^n` elements.
    for (p, n) in [(2, 20), (2, 24), (3, 13), (5, 9), (1021, 2)] {
        let c = MatrixCategory::new(p).unwrap();
        let a = rng.matrix(&c, n, n);
        let u = UnderlyingSet::new(c);
        b.run(&format!("U: F_{p}^{n} → F_{p}^{n}"), map_size, || {
            u.apply_morphism(&a).unwrap()
        });
    }

    // Representables: `Hom(a, g)` for `g: b → c`, and `Hom(h, b)`.
    for (a, n, m) in [(3, 16, 16), (3, 16, 17), (2, 64, 64)] {
        let hom = Representable::new(FinSets, a, 1 << 20);
        let g = rng.map(n, m);
        b.run(&format!("Hom({a}, g), g: {n} → {m}"), map_size, || {
            hom.apply_morphism(&g).unwrap()
        });
    }
    for (p, n) in [(2, 12), (3, 7)] {
        let c = MatrixCategory::new(p).unwrap();
        let hom = Representable::new(c, 1, 1 << 20);
        let g = rng.matrix(&c, n, n);
        b.run(
            &format!("Hom(F_{p}, g), g: F_{p}^{n} → F_{p}^{n}"),
            map_size,
            || hom.apply_morphism(&g).unwrap(),
        );
    }
    {
        let k = FiniteCategory::new(cyclic(300));
        let hom = Representable::new(k.clone(), 0, 1 << 20);
        let g = 17;
        b.run("Hom(*, g) in BZ/300", map_size, || {
            hom.apply_morphism(&g).unwrap()
        });
        let eta = RepresentableTransformation::new(k, 5, 1 << 20);
        b.run("Hom(h, *) in BZ/300", map_size, || {
            eta.component(&0).unwrap()
        });
    }
    {
        let h = rng.map(2, 3);
        let eta = RepresentableTransformation::new(FinSets, h, 1 << 20);
        b.run("Hom(h, 16), h: 2 → 3", map_size, || {
            eta.component(&16).unwrap()
        });
        let hom = Representable::new(FinSets, 3, 1 << 20);
        b.run(
            "|Hom(3, 64)|",
            |n: &usize| n.to_string(),
            || hom.apply_object(&64).unwrap(),
        );
        let hom = Representable::new(FinSets, 2, 1 << 20);
        let objects: Vec<usize> = (0..=4).collect();
        b.run(
            "functor axioms of Hom(2, −) on 0..=4",
            |_| "ok".into(),
            || check::functor_axioms(&hom, &objects, 1 << 20).unwrap(),
        );
    }

    // Restriction of graphs along the arrow picking `s`.
    {
        let g = graphs();
        let csets = Copresheaves::new(Arc::clone(&g));
        let arrow = Arc::new(ValidatedFinCat::preorder(2, |a, b| a <= b).unwrap());
        let restriction = Restriction::new(source_map(&arrow, &g));
        let x = random_graph(&g, &mut rng, 1 << 18, 1 << 20);
        let identity = csets.identity_morphism(&x);
        let terminal = csets.terminal_object().unwrap();
        let to_point = csets
            .universal_morphism_into_terminal_object(&terminal, &x)
            .unwrap();
        let size = |a: &NaturalMap| a.components()[0].len().to_string();
        b.run("Δ id_X, X with 2^20 edges", size, || {
            restriction.apply_morphism(&identity).unwrap()
        });
        b.run("Δ (X → 1), X with 2^20 edges", size, || {
            restriction.apply_morphism(&to_point).unwrap()
        });
    }

    // Linearization and the counit.
    for p in [2, 3] {
        let c = MatrixCategory::new(p).unwrap();
        let l = Linearization::new(c);
        for n in [1000, 4000] {
            let f = rng.map(n, n);
            b.run(
                &format!("L f over F_{p}, f: {n} → {n}"),
                matrix_size,
                || l.apply_morphism(&f).unwrap(),
            );
        }
    }
    for (p, n) in [(2, 20), (3, 12)] {
        let counit = LinearizationCounit::new(MatrixCategory::new(p).unwrap());
        b.run(&format!("ε at F_{p}^{n}"), matrix_size, || {
            counit.component(&n).unwrap()
        });
    }

    // `− × A` and `(−)^A` on finite sets.
    for (a, n, m) in [
        (10, 100_000, 100_000),
        (10, 100_000, 100_001),
        (1000, 1000, 1000),
    ] {
        let f = rng.map(n, m);
        let product = ProductWith::new(FinSets, a);
        b.run(&format!("f × {a}, f: {n} → {m}"), map_size, || {
            product.apply_morphism(&f).unwrap()
        });
    }
    for (a, n) in [(2, 1000), (4, 30), (20, 2)] {
        let g = rng.map(n, n);
        let exponential = ExponentialWith::new(FinSets, a);
        b.run(&format!("g^{a}, g: {n} → {n}"), map_size, || {
            exponential.apply_morphism(&g).unwrap()
        });
    }
}
