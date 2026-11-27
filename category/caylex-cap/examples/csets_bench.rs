//! Timing of the pointwise limits and colimits of `C`-sets and of their
//! universal morphisms, on graphs (`C`-sets over the parallel pair `E ⇉ V`,
//! 4 morphisms) and on sets with an action of the full transformation
//! monoid `T_3` (27 morphisms, one object) and of the chain `0 → … → 7`
//! (36 morphisms, 8 objects). Sizes are chosen so that every result has
//! about 10^6 elements or fewer.
//!
//! `cargo run --release -p caylex-cap --example csets_bench [-- REPS]`
//! prints, for each case, the median of `REPS` runs (default 3). Run it
//! under `ulimit -v 8000000`: a `T_3`-set of 10^6 elements stores 27 maps.
//!
//! **Allocator.** glibc serves a large allocation by a fresh `mmap` (page
//! faults on first touch) until a freed one raises its threshold, so the
//! time of a step depends on what was freed before it, by up to 1.7× here
//! for the universal morphisms. `main` first frees a 31 MiB block, which
//! raises the threshold to its maximum (32 MiB), so that the measurements
//! compare algorithms, not allocation histories
//! (`GLIBC_TUNABLES=glibc.malloc.mmap_threshold=33554432` has the same
//! effect).
//!
//! Every input is built from free `C`-sets: `F = ⊔_j C(a_j, -)` maps to
//! any `Y` by a natural map determined by one element `y_j ∈ Y(a_j)` per
//! summand (`(j, g) ↦ Y(g)(y_j)`, the Yoneda lemma), so random natural maps
//! between large `C`-sets are easy to make for any `C`.
use caylex_cap::{
    CSet, Category, Copresheaves, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasPushouts, IsomorphismTests, NaturalMap,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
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

/// The parallel pair `E ⇉ V`: objects `E = 0`, `V = 1`; morphisms `id_E`,
/// `id_V`, `s`, `t`.
fn parallel_pair() -> Arc<ValidatedFinCat> {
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

/// The monoid of all maps `{0, 1, 2} → {0, 1, 2}`, the map `φ` numbered
/// `9 φ(0) + 3 φ(1) + φ(2)`, with `φ ; ψ = ψ ∘ φ`.
fn transformations() -> Arc<ValidatedFinCat> {
    let decode = |a: u32| [a / 9, (a / 3) % 3, a % 3];
    let table: Vec<Vec<u32>> = (0..27u32)
        .map(|a| {
            (0..27u32)
                .map(|b| {
                    let (phi, psi) = (decode(a), decode(b));
                    let c = [
                        psi[phi[0] as usize],
                        psi[phi[1] as usize],
                        psi[phi[2] as usize],
                    ];
                    9 * c[0] + 3 * c[1] + c[2]
                })
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 5).unwrap())
}

/// The chain `0 → 1 → … → n − 1` (the order `≤`).
fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

/// `C(a, d)` for every `a` and `d`, in increasing order, and the position
/// of each morphism in its hom-set.
struct Homs {
    hom: Vec<Vec<Vec<u32>>>,
    position: Vec<u32>,
}
impl Homs {
    fn new(c: &ValidatedFinCat) -> Self {
        let o = c.object_count();
        let mut hom = vec![vec![Vec::new(); o]; o];
        let mut position = vec![0; c.morphism_count()];
        for a in 0..o as u32 {
            for &g in c.leaving(a) {
                let list = &mut hom[a as usize][c.cod(g) as usize];
                position[g as usize] = list.len() as u32;
                list.push(g);
            }
        }
        Self { hom, position }
    }
}

/// The free `C`-set on `counts[a]` generators at each object `a`: its
/// elements at `d` are the `(a, j, g: a → d)`, numbered by `a`, then `j`,
/// then `g`; `f` acts by `g ↦ g ; f`.
fn free(c: &Arc<ValidatedFinCat>, counts: &[usize]) -> CSet {
    let homs = Homs::new(c);
    let o = c.object_count();
    // offset[a][d]: the elements at `d` before the summands of `a`.
    let mut offset = vec![vec![0usize; o]; o];
    let mut sizes = vec![0usize; o];
    for (a, &count) in counts.iter().enumerate() {
        offset[a].copy_from_slice(&sizes);
        for (size, hom) in sizes.iter_mut().zip(&homs.hom[a]) {
            *size += count * hom.len();
        }
    }
    let maps = (0..c.morphism_count() as u32)
        .map(|f| {
            let (d, e) = (c.dom(f) as usize, c.cod(f) as usize);
            let mut map = Vec::with_capacity(sizes[d]);
            for a in 0..o {
                let (n, m) = (homs.hom[a][d].len(), homs.hom[a][e].len());
                for j in 0..counts[a] {
                    for &g in &homs.hom[a][d] {
                        let h = c.then(g, f).unwrap();
                        map.push(
                            (offset[a][e] + j * m + homs.position[h as usize] as usize) as u32,
                        );
                    }
                }
                debug_assert_eq!(map.len(), offset[a][d] + counts[a] * n);
            }
            map
        })
        .collect();
    Arc::new(Copresheaf::new(Arc::clone(c), sizes, maps).unwrap())
}

/// The natural map `free(counts) → y` sending the generator `(a, j, id_a)`
/// to `choice[a][j] ∈ y(a)`.
fn from_free(
    c: &Arc<ValidatedFinCat>,
    x: &CSet,
    counts: &[usize],
    y: &CSet,
    choice: &[Vec<u32>],
) -> NaturalMap {
    let homs = Homs::new(c);
    let o = c.object_count();
    let components = (0..o)
        .map(|d| {
            let mut component = Vec::with_capacity(x.size(d as u32));
            for (a, generators) in choice.iter().enumerate() {
                for &image in &generators[..counts[a]] {
                    for &g in &homs.hom[a][d] {
                        component.push(y.map(g)[image as usize]);
                    }
                }
            }
            component
        })
        .collect();
    NaturalMap::new(Arc::clone(x), Arc::clone(y), components).unwrap()
}

/// Random choices of generator images in `y`, equal to `like` (if given)
/// with probability one half.
fn choose(rng: &mut Rng, counts: &[usize], y: &CSet, like: Option<&[Vec<u32>]>) -> Vec<Vec<u32>> {
    counts
        .iter()
        .enumerate()
        .map(|(a, &n)| {
            (0..n)
                .map(|j| match like {
                    Some(like) if rng.below(2) == 0 => like[a][j],
                    _ => rng.below(y.size(a as u32)),
                })
                .collect()
        })
        .collect()
}

/// A random graph.
fn random_graph(c: &Arc<ValidatedFinCat>, rng: &mut Rng, vertices: usize, edges: usize) -> CSet {
    let s: Vec<u32> = (0..edges).map(|_| rng.below(vertices)).collect();
    let t: Vec<u32> = (0..edges).map(|_| rng.below(vertices)).collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![edges, vertices], &[2, 3], vec![s, t]).unwrap())
}

/// `{0, 1, 2}` with `T_3` acting by evaluation.
fn three_points(c: &Arc<ValidatedFinCat>) -> CSet {
    let maps = (0..27u32)
        .map(|a| vec![a / 9, (a / 3) % 3, a % 3])
        .collect();
    Arc::new(Copresheaf::new(Arc::clone(c), vec![3], maps).unwrap())
}

fn total(x: &CSet) -> usize {
    x.sizes().iter().sum()
}

struct Bench {
    reps: usize,
    category: &'static str,
}
impl Bench {
    /// Runs `f` `reps` times and prints the median time with `describe`
    /// of the result.
    fn run<T>(&self, what: &str, describe: impl Fn(&T) -> String, mut f: impl FnMut() -> T) -> T {
        let mut times = Vec::with_capacity(self.reps);
        let mut out = None;
        for _ in 0..self.reps {
            // Drop the previous result first, so only one is alive.
            drop(out.take());
            let start = Instant::now();
            let x = f();
            times.push(start.elapsed().as_secs_f64());
            out = Some(x);
        }
        times.sort_by(f64::total_cmp);
        let out = out.expect("at least one run");
        println!(
            "| {} | {what} | {} | {:.4} |",
            self.category,
            describe(&out),
            times[times.len() / 2]
        );
        out
    }
    /// Like [`Self::run`], with an untimed `setup` before each run.
    fn run_prepared<S, T>(
        &self,
        what: &str,
        describe: impl Fn(&T) -> String,
        mut setup: impl FnMut() -> S,
        mut f: impl FnMut(S) -> T,
    ) -> T {
        let mut times = Vec::with_capacity(self.reps);
        let mut out = None;
        for _ in 0..self.reps {
            drop(out.take());
            let input = setup();
            let start = Instant::now();
            let x = f(input);
            times.push(start.elapsed().as_secs_f64());
            out = Some(x);
        }
        times.sort_by(f64::total_cmp);
        let out = out.expect("at least one run");
        println!(
            "| {} | {what} | {} | {:.4} |",
            self.category,
            describe(&out),
            times[times.len() / 2]
        );
        out
    }
}

/// The checks every construction pays (independent of how its maps were
/// computed): `Copresheaf::new` on the vertex's maps, and `NaturalMap::new`
/// on the legs.
fn validation(bench: &Bench, cat: &Copresheaves, cone: &caylex_cap::ConeOf<Copresheaves>) {
    let x = &cone.vertex;
    let c = x.category();
    let maps = || {
        (0..c.morphism_count() as u32)
            .map(|f| x.map(f).to_vec())
            .collect::<Vec<_>>()
    };
    bench.run_prepared(
        "  check: Copresheaf::new of the vertex",
        |_: &Copresheaf| String::new(),
        maps,
        |maps| Copresheaf::new(Arc::clone(c), x.sizes().to_vec(), maps).unwrap(),
    );
    bench.run_prepared(
        "  check: NaturalMap::new of the legs",
        |_: &Vec<NaturalMap>| String::new(),
        || {
            cone.legs
                .iter()
                .map(|l| (cat.source(l), cat.range(l), l.components().to_vec()))
                .collect::<Vec<_>>()
        },
        |legs| {
            legs.into_iter()
                .map(|(s, r, k)| NaturalMap::new(s, r, k).unwrap())
                .collect()
        },
    );
}

/// The six constructions and their universal morphisms (each applied to
/// the cone itself, so the result is the identity of the vertex), with
/// the inputs given.
struct Inputs {
    factors: [CSet; 2],
    cofactors: [CSet; 2],
    parallel: [NaturalMap; 2],
    coparallel: [NaturalMap; 2],
    cospan: [NaturalMap; 2],
    span: [NaturalMap; 2],
}

fn run_all(bench: &Bench, cat: &Copresheaves, inputs: &Inputs) {
    let sizes = |cone: &caylex_cap::ConeOf<Copresheaves>| format!("{:?}", cone.vertex.sizes());
    let u = |m: &NaturalMap| {
        format!(
            "{} elements",
            m.components().iter().map(Vec::len).sum::<usize>()
        )
    };

    let p = bench.run("product", sizes, || {
        cat.direct_product(&inputs.factors).unwrap()
    });
    validation(bench, cat, &p);
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_into_direct_product(&p, &p.vertex, &p.legs)
            .unwrap()
    });
    drop(p);
    let s = bench.run("coproduct", sizes, || {
        cat.coproduct(&inputs.cofactors).unwrap()
    });
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_from_coproduct(&s, &s.vertex, &s.legs)
            .unwrap()
    });
    drop(s);
    let e = bench.run("equalizer", sizes, || {
        cat.equalizer(&inputs.parallel).unwrap()
    });
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_into_equalizer(&inputs.parallel, &e, &e.legs[0])
            .unwrap()
    });
    bench.run(
        "  is_monomorphism(embedding)",
        |b: &bool| b.to_string(),
        || cat.is_monomorphism(&e.legs[0]).unwrap(),
    );
    drop(e);
    let q = bench.run("coequalizer", sizes, || {
        cat.coequalizer(&inputs.coparallel).unwrap()
    });
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_from_coequalizer(&inputs.coparallel, &q, &q.legs[0])
            .unwrap()
    });
    bench.run(
        "  is_epimorphism(projection)",
        |b: &bool| b.to_string(),
        || cat.is_epimorphism(&q.legs[0]).unwrap(),
    );
    drop(q);
    let fp = bench.run("fiber product", sizes, || {
        cat.fiber_product(&inputs.cospan).unwrap()
    });
    validation(bench, cat, &fp);
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_into_fiber_product(&inputs.cospan, &fp, &fp.legs)
            .unwrap()
    });
    // The identity of the vertex: an isomorphism, its own inverse.
    let id = cat.identity_morphism(&fp.vertex);
    bench.run(
        "  is_isomorphism(identity)",
        |b: &bool| b.to_string(),
        || cat.is_isomorphism(&id).unwrap(),
    );
    bench.run("  inverse(identity)", u, || cat.inverse(&id).unwrap());
    drop((fp, id));
    let po = bench.run("pushout", sizes, || cat.pushout(&inputs.span).unwrap());
    bench.run("  its universal morphism", u, || {
        cat.universal_morphism_from_pushout(&inputs.span, &po, &po.legs)
            .unwrap()
    });
}

fn graphs(reps: usize, rng: &mut Rng) {
    let c = parallel_pair();
    let cat = Copresheaves::new(Arc::clone(&c));
    let bench = Bench {
        reps,
        category: "graphs",
    };
    // Product: 10^3 vertices and edges each, so 10^6 of each.
    let factors = [
        random_graph(&c, rng, 1000, 1000),
        random_graph(&c, rng, 1000, 1000),
    ];
    // Coproduct: 5·10^5 vertices and edges each.
    let cofactors = [
        random_graph(&c, rng, 500_000, 500_000),
        random_graph(&c, rng, 500_000, 500_000),
    ];
    // Equalizer: two maps from 5·10^5 free edges (10^6 vertices) into a
    // random graph, agreeing on about half of the edges.
    let counts = [500_000, 0];
    let big_free = free(&c, &counts);
    let target = random_graph(&c, rng, 1000, 10_000);
    let a = choose(rng, &counts, &target, None);
    let b = choose(rng, &counts, &target, Some(&a));
    let parallel = [
        from_free(&c, &big_free, &counts, &target, &a),
        from_free(&c, &big_free, &counts, &target, &b),
    ];
    // Coequalizer: two maps from 10^4 free edges into a graph with 10^6
    // vertices and edges.
    let small_counts = [10_000, 0];
    let small_free = free(&c, &small_counts);
    let big = random_graph(&c, rng, 1_000_000, 1_000_000);
    let a = choose(rng, &small_counts, &big, None);
    let b = choose(rng, &small_counts, &big, None);
    let coparallel = [
        from_free(&c, &small_free, &small_counts, &big, &a),
        from_free(&c, &small_free, &small_counts, &big, &b),
    ];
    // Fiber product: two maps from 2200 free edges (4400 vertices) into a
    // graph with 30 vertices and 10 edges.
    let fp_counts = [2200, 0];
    let fp_free = free(&c, &fp_counts);
    let base = random_graph(&c, rng, 30, 10);
    let a = choose(rng, &fp_counts, &base, None);
    let b = choose(rng, &fp_counts, &base, None);
    let cospan = [
        from_free(&c, &fp_free, &fp_counts, &base, &a),
        from_free(&c, &fp_free, &fp_counts, &base, &b),
    ];
    // Pushout: two maps from 10^4 free edges into graphs with 5·10^5
    // vertices and edges.
    let (left, right) = (
        random_graph(&c, rng, 500_000, 500_000),
        random_graph(&c, rng, 500_000, 500_000),
    );
    let a = choose(rng, &small_counts, &left, None);
    let b = choose(rng, &small_counts, &right, None);
    let span = [
        from_free(&c, &small_free, &small_counts, &left, &a),
        from_free(&c, &small_free, &small_counts, &right, &b),
    ];
    let inputs = Inputs {
        factors,
        cofactors,
        parallel,
        coparallel,
        cospan,
        span,
    };
    run_all(&bench, &cat, &inputs);
}

/// Sets with an action of `C` (`T_3` or a chain), built from free ones.
fn actions(
    reps: usize,
    rng: &mut Rng,
    name: &'static str,
    c: Arc<ValidatedFinCat>,
    scale: [usize; 5],
    points: Option<CSet>,
) {
    let cat = Copresheaves::new(Arc::clone(&c));
    let bench = Bench {
        reps,
        category: name,
    };
    let o = c.object_count();
    let counts = |n: usize| vec![n; o];
    let [product, coproduct, big, small, fiber] = scale;
    let factors = [free(&c, &counts(product)), free(&c, &counts(product))];
    let cofactors = [free(&c, &counts(coproduct)), free(&c, &counts(coproduct))];
    // Equalizer: maps from a large free set into a smaller one, agreeing on
    // about half of the generators.
    let big_free = free(&c, &counts(big));
    let target = free(&c, &counts(small));
    let a = choose(rng, &counts(big), &target, None);
    let b = choose(rng, &counts(big), &target, Some(&a));
    let parallel = [
        from_free(&c, &big_free, &counts(big), &target, &a),
        from_free(&c, &big_free, &counts(big), &target, &b),
    ];
    // Coequalizer and pushout: maps from the smaller free set into large ones.
    let a = choose(rng, &counts(small), &big_free, None);
    let b = choose(rng, &counts(small), &big_free, None);
    let coparallel = [
        from_free(&c, &target, &counts(small), &big_free, &a),
        from_free(&c, &target, &counts(small), &big_free, &b),
    ];
    let half = &cofactors;
    let a = choose(rng, &counts(small), &half[0], None);
    let b = choose(rng, &counts(small), &half[1], None);
    let span = [
        from_free(&c, &target, &counts(small), &half[0], &a),
        from_free(&c, &target, &counts(small), &half[1], &b),
    ];
    // Fiber product: two maps from free sets over a small base.
    let fp_free = free(&c, &counts(fiber));
    let base = points.unwrap_or_else(|| free(&c, &counts(1)));
    let a = choose(rng, &counts(fiber), &base, None);
    let b = choose(rng, &counts(fiber), &base, None);
    let cospan = [
        from_free(&c, &fp_free, &counts(fiber), &base, &a),
        from_free(&c, &fp_free, &counts(fiber), &base, &b),
    ];
    let inputs = Inputs {
        factors,
        cofactors,
        parallel,
        coparallel,
        cospan,
        span,
    };
    println!(
        "| {name} | ({} morphisms, {} generators; largest input {} elements) | | |",
        c.morphism_count(),
        c.generating_set().len(),
        total(&big_free)
    );
    run_all(&bench, &cat, &inputs);
}

fn main() {
    // See "Allocator" above: harmless with other allocators.
    drop(std::hint::black_box(vec![1u8; 31 << 20]));
    let reps = std::env::args()
        .nth(1)
        .map_or(3, |a| a.parse().expect("REPS is a number"));
    let mut rng = Rng(7);
    println!("| category | construction | result | median time (s) |");
    println!("|---|---|---|---|");
    graphs(reps, &mut rng);
    let t3 = transformations();
    let points = three_points(&t3);
    // T_3: free sets on 37 generators (999 elements) for the product,
    // 18500 (499500) for the coproduct, 37000 (999000) and 1000 (27000)
    // for the parallel pairs, 64 (1728) over the three points.
    actions(
        reps,
        &mut rng,
        "T_3-sets",
        t3,
        [37, 18_500, 37_000, 1000, 64],
        Some(points),
    );
    // The chain on 8 objects: a free set on `n` generators at each object
    // has `n (d + 1)` elements at `d`, `36 n` in all, and the product of
    // two has `204 n²`.
    actions(
        reps,
        &mut rng,
        "chain-8 sets",
        chain(8),
        [70, 14_000, 28_000, 800, 130],
        None,
    );
}
