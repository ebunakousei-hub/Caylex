//! Timing of the code shared by the removal of duplicates (2026-11-28,
//! record §11): the search for compatible families of `caylex_fincat`
//! (natural transformations, limits, right Kan extensions), its union–find
//! (colimits, left Kan extensions), and the action check of `G`-sets. It
//! uses only what 8f408c8 has too, so that both versions can run it.
//!
//! `cargo run --release -p caylex-cap --example duplicates_bench [-- REPS
//! [FILTER]]` prints, for each case whose name contains `FILTER`, the
//! median of `REPS` runs (default 3) and the size of the answer (to compare
//! versions).
use caylex_cap::{Copresheaves, FiniteHomSets, GSets};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use caylex_permutation::Permutation;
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
}

/// `E ⇉ V`: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`.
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

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> Arc<Copresheaf> {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![edges.len(), v], &[2, 3], vec![s, t]).unwrap())
}

fn random_graph(c: &Arc<ValidatedFinCat>, rng: &mut Rng, v: usize, e: usize) -> Arc<Copresheaf> {
    let edges: Vec<(u32, u32)> = (0..e).map(|_| (rng.below(v), rng.below(v))).collect();
    graph(c, v, &edges)
}

fn path(c: &Arc<ValidatedFinCat>, n: usize) -> Arc<Copresheaf> {
    let edges: Vec<(u32, u32)> = (0..n as u32).map(|i| (i, i + 1)).collect();
    graph(c, n + 1, &edges)
}

/// `B(Z/n)`.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// The `Z/n`-set with the generator `1` acting by `sigma`.
fn z_set(c: &Arc<ValidatedFinCat>, sigma: Vec<u32>) -> Arc<Copresheaf> {
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![sigma.len()], &[1], vec![sigma]).unwrap())
}

/// `k` regular orbits of `Z/n` and `fixed` fixed points.
fn orbits(n: usize, k: usize, fixed: usize) -> Vec<u32> {
    let mut sigma = Vec::new();
    for o in 0..k {
        let base = (o * n) as u32;
        sigma.extend((0..n as u32).map(|i| base + (i + 1) % n as u32));
    }
    let start = (k * n) as u32;
    sigma.extend(start..start + fixed as u32);
    sigma
}

struct Bench {
    reps: usize,
    filter: String,
}
impl Bench {
    fn run(&self, name: &str, mut f: impl FnMut() -> usize) {
        if !name.contains(&self.filter) {
            return;
        }
        let mut times = Vec::with_capacity(self.reps);
        let mut answer = 0;
        for _ in 0..self.reps {
            let start = Instant::now();
            answer = f();
            times.push(start.elapsed().as_secs_f64() * 1e6);
        }
        times.sort_by(f64::total_cmp);
        println!("{name:<48} {:>12.1} µs   {answer}", times[times.len() / 2]);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let reps = args.next().and_then(|a| a.parse().ok()).unwrap_or(3);
    let filter = args.next().unwrap_or_default();
    let bench = Bench { reps, filter };
    let g = graphs();
    let mut rng = Rng(0x2026_1128);

    // Natural transformations (`Copresheaf::homomorphisms`).
    let big = random_graph(&g, &mut rng, 60, 240);
    let p3 = path(&g, 3);
    bench.run("homomorphisms: path(3) -> G(60, 240)", || {
        p3.homomorphisms(&big, 1 << 24).unwrap().len()
    });
    let p5 = path(&g, 5);
    let small = random_graph(&g, &mut rng, 12, 36);
    bench.run("homomorphisms: path(5) -> G(12, 36)", || {
        p5.homomorphisms(&small, 1 << 24).unwrap().len()
    });
    let x = random_graph(&g, &mut rng, 6, 8);
    let y = random_graph(&g, &mut rng, 8, 30);
    bench.run("homomorphisms: G(6, 8) -> G(8, 30)", || {
        x.homomorphisms(&y, 1 << 24).unwrap().len()
    });
    let cat = Copresheaves::new(Arc::clone(&g));
    bench.run("Copresheaves::morphisms: G(6, 8) -> G(8, 30)", || {
        cat.morphisms(&x, &y, 1 << 24).unwrap().len()
    });
    let z12 = cyclic(12);
    let a = z_set(&z12, orbits(12, 2, 1));
    let b = z_set(&z12, orbits(12, 3, 2));
    let zcat = Copresheaves::new(Arc::clone(&z12));
    bench.run("Copresheaves::morphisms: Z/12-sets 25 -> 38", || {
        zcat.morphisms(&a, &b, 1 << 24).unwrap().len()
    });

    // Limits and right Kan extensions.
    let loops: Vec<(u32, u32)> = (0..20000u32)
        .map(|i| {
            let v = i % 5000;
            if i % 3 == 0 {
                (v, v)
            } else {
                (v, (v + 1) % 5000)
            }
        })
        .collect();
    let looped = graph(&g, 5000, &loops);
    bench.run("limit: loops of a graph of 20000 edges", || {
        looped.limit(1 << 24).unwrap().len()
    });
    let point = Arc::new(ValidatedFinCat::preorder(1, |_, _| true).unwrap());
    let vertex = FinFunctor::new(Arc::clone(&point), Arc::clone(&g), vec![1], vec![1]).unwrap();
    let set = Arc::new(Copresheaf::extend(Arc::clone(&point), vec![30], &[], vec![]).unwrap());
    bench.run("right_kan: Π_V of a set of 30", || {
        let (pi, _) = set.right_kan(&vertex, 1 << 24).unwrap();
        pi.sizes().iter().sum()
    });

    // Union–find (colimits, left Kan extensions).
    let huge = random_graph(&g, &mut rng, 400_000, 300_000);
    bench.run("colimit: components of G(400000, 300000)", || {
        huge.colimit().size
    });
    let bang = FinFunctor::new(Arc::clone(&g), Arc::clone(&point), vec![0, 0], vec![0; 4]).unwrap();
    bench.run("left_kan: Σ_! of G(400000, 300000)", || {
        huge.left_kan(&bang).unwrap().0.size(0)
    });

    // The action check of `G`-sets.
    let cycle = |n: usize, c: &[u32]| Permutation::from_cycles(n, &[c]).unwrap();
    let s7 = GSets::new(7, vec![cycle(7, &[0, 1, 2, 3, 4, 5, 6]), cycle(7, &[0, 1])]).unwrap();
    let (cosets, _) = s7
        .coset_space(
            &caylex_bsgs::PermutationGroup::new(7, vec![cycle(7, &[0, 1, 2, 3, 4, 5])]).unwrap(),
            1 << 20,
        )
        .unwrap();
    let images = cosets.generator_images().to_vec();
    bench.run("GSets::gset: S_7 on 840 cosets", || {
        s7.gset(cosets.size(), images.clone()).unwrap().size()
    });
    bench.run("DeloopedGroup::action: S_7 on 840 cosets", || {
        s7.group()
            .action(cosets.size(), images.clone())
            .unwrap()
            .size()
    });
}
