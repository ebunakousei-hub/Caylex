//! Timing of the derived and functorial constructions: limits and
//! colimits of finite diagrams of finite sets (and of `C`-sets) with their
//! universal morphisms, the `…_on_morphisms` and `…_functorial`
//! operations, exponentials on morphisms, and the homomorphism structures
//! with the lifts and colifts derived from them (finite sets, matrices,
//! finite categories, and `C`-sets through `ByListing`).
//!
//! `cargo run --release -p caylex-cap --example derivations_bench [-- SECONDS [FILTER]]`
//!
//! Each row is a case, a digest of its answer (a hash of the value or the
//! error, so two builds can be compared row for row: the digests must
//! agree) and its time in microseconds: the median of 7 samples, each the
//! mean of enough runs to fill `SECONDS / 7` (default 0.2 s in all) when
//! one run is shorter. The inputs are fixed (a seeded generator). With
//! `FILTER`, only the rows whose group or case contains it are run.
//!
//! The cost of a large allocation depends on what was allocated before:
//! glibc raises its mmap threshold after a large block is freed, and then
//! serves blocks of that size from the heap, without fresh pages. So a row
//! can measure differently in two builds whose earlier rows allocate
//! differently (seven times, for a product of `3 · 10⁵` elements). To
//! compare builds, fix the threshold:
//! `GLIBC_TUNABLES=glibc.malloc.mmap_threshold=268435456:glibc.malloc.trim_threshold=1073741824`.
use caylex_cap::hom_structure::derived;
use caylex_cap::{
    ByListing, CSet, CartesianClosed, Category, Copresheaves, Diagram, FinMap, FinSets,
    FiniteCategory, FiniteHomSets, HasCoequalizers, HasCokernels, HasCoproducts, HasDirectProducts,
    HasDirectSums, HasEqualizers, HasFiberProducts, HasFiniteColimits, HasFiniteLimits,
    HasHomomorphismStructure, HasKernels, HasLifts, HasPushouts, Matrix, MatrixCategory,
    NaturalMap, Result,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::hash_map::DefaultHasher;
use std::fmt::Debug;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

const LIMIT: usize = 1 << 20;
const SAMPLES: usize = 7;

/// The median over `SAMPLES` samples of the mean time of one run of `f`,
/// each sample running `f` enough times to fill `fill` seconds when one
/// run is shorter.
fn measure<T>(fill: f64, mut f: impl FnMut() -> T) -> f64 {
    let start = Instant::now();
    black_box(f());
    let once = start.elapsed().as_secs_f64();
    let runs = ((fill / once.max(1e-9)) as usize).clamp(1, 1_000_000);
    let mut samples: Vec<f64> = (0..SAMPLES)
        .map(|_| {
            let start = Instant::now();
            for _ in 0..runs {
                black_box(f());
            }
            start.elapsed().as_secs_f64() / runs as f64
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    samples[SAMPLES / 2]
}

/// Microseconds, to three significant digits.
fn micros(seconds: f64) -> String {
    match seconds * 1e6 {
        us if us < 10.0 => format!("{us:.2}"),
        us if us < 100.0 => format!("{us:.1}"),
        us => format!("{us:.0}"),
    }
}

/// The debug form of a value if it is short, and otherwise a hash of it.
fn digest<T: Debug>(value: &T) -> String {
    let text = format!("{value:?}");
    if text.len() <= 24 {
        return text;
    }
    let mut h = DefaultHasher::new();
    text.hash(&mut h);
    format!("{:08x}", h.finish() as u32)
}

struct Bench {
    fill: f64,
    /// Only the rows whose group or case contains this are run.
    filter: String,
}

impl Bench {
    /// One row: `f` is run once for the digest, then timed.
    fn row<T: Debug>(&self, group: &str, case: &str, mut f: impl FnMut() -> T) {
        if !group.contains(&self.filter) && !case.contains(&self.filter) {
            return;
        }
        let answer = digest(&f());
        let seconds = measure(self.fill, f);
        println!("| {group} | {case} | {answer} | {} |", micros(seconds));
    }
}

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
    /// A map that takes at most `values` values (so that equations hold
    /// often).
    fn coarse(&mut self, source: usize, range: usize, values: usize) -> FinMap {
        let picks: Vec<u32> = (0..values.max(1)).map(|_| self.below(range)).collect();
        FinMap::new(
            source,
            range,
            (0..source)
                .map(|_| picks[self.below(picks.len()) as usize])
                .collect(),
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

fn compose(f: &FinMap, g: &FinMap) -> FinMap {
    FinSets.pre_compose(f, g).unwrap()
}

/// A diagram of finite sets with a name, and a cone over it from a test
/// set (built from the limit, so it is one), and a cocone into one.
struct SetDiagram {
    name: &'static str,
    diagram: Diagram<usize, FinMap>,
}

fn set_diagrams(rng: &mut Rng) -> Vec<SetDiagram> {
    let d = |objects: Vec<usize>, morphisms: Vec<(usize, FinMap, usize)>| {
        Diagram::new(&FinSets, objects, morphisms).unwrap()
    };
    let mut out = Vec::new();
    // A cospan `A_1 → B ← A_2` (a fiber product).
    let (f, g) = (rng.map(300, 40), rng.map(300, 40));
    out.push(SetDiagram {
        name: "cospan 300→40←300",
        diagram: d(vec![300, 300, 40], vec![(0, f, 2), (1, g, 2)]),
    });
    // The same with the target first.
    let (f, g) = (rng.map(300, 40), rng.map(300, 40));
    out.push(SetDiagram {
        name: "cospan, target first",
        diagram: d(vec![40, 300, 300], vec![(1, f, 0), (2, g, 0)]),
    });
    // A parallel pair with a loop on its target.
    let (f, g) = (rng.coarse(1000, 200, 20), rng.coarse(1000, 200, 20));
    let h = FinSets.identity_morphism(&200);
    out.push(SetDiagram {
        name: "pair 1000⇉200, loop",
        diagram: d(vec![1000, 200], vec![(0, f, 1), (0, g, 1), (1, h, 1)]),
    });
    // A chain `A_0 → A_1 → A_2 → A_3`.
    let maps: Vec<FinMap> = (0..3).map(|_| rng.map(30, 30)).collect();
    out.push(SetDiagram {
        name: "chain 30→30→30→30",
        diagram: d(
            vec![30; 4],
            maps.into_iter()
                .enumerate()
                .map(|(i, f)| (i, f, i + 1))
                .collect(),
        ),
    });
    // A square `A → B → D`, `A → C → D` that commutes on part of `A`.
    let (ab, bd, ac) = (rng.map(60, 20), rng.map(20, 15), rng.map(60, 20));
    let cd = rng.map(20, 15);
    out.push(SetDiagram {
        name: "square 60,20,20,15",
        diagram: d(
            vec![60, 20, 20, 15],
            vec![(0, ab, 1), (1, bd, 3), (0, ac, 2), (2, cd, 3)],
        ),
    });
    // A cycle of three with a back edge.
    let (a, b, c) = (
        rng.coarse(50, 50, 8),
        rng.coarse(50, 50, 8),
        rng.map(50, 50),
    );
    let back = rng.coarse(50, 50, 8);
    out.push(SetDiagram {
        name: "cycle of 3 on 50, back edge",
        diagram: d(
            vec![50; 3],
            vec![(0, a, 1), (1, b, 2), (2, c, 0), (2, back, 1)],
        ),
    });
    // No edges: the product.
    out.push(SetDiagram {
        name: "discrete 100,100,30",
        diagram: d(vec![100, 100, 30], Vec::new()),
    });
    out
}

/// A cone over `diagram` from a set of `n` elements: the limit's legs after
/// a map into the limit (or the empty family if the limit is empty).
fn cone_from(diagram: &Diagram<usize, FinMap>, n: usize, rng: &mut Rng) -> (usize, Vec<FinMap>) {
    let limit = FinSets.limit(diagram).unwrap();
    if limit.vertex == 0 {
        return (
            0,
            limit
                .legs
                .iter()
                .map(|l| FinMap::new(0, l.range(), Vec::new()).unwrap())
                .collect(),
        );
    }
    let into = rng.map(n, limit.vertex);
    (n, limit.legs.iter().map(|l| compose(&into, l)).collect())
}

/// A cocone under `diagram` into a set: the colimit's legs after a map out
/// of it.
fn cocone_from(diagram: &Diagram<usize, FinMap>, rng: &mut Rng) -> (usize, Vec<FinMap>) {
    let colimit = FinSets.colimit(diagram).unwrap();
    let n = 50;
    let out = rng.map(colimit.vertex, n);
    (n, colimit.legs.iter().map(|l| compose(l, &out)).collect())
}

fn finite_sets(b: &Bench) {
    let mut rng = Rng(11);
    let g = "FinSets diagrams";
    for SetDiagram { name, diagram } in set_diagrams(&mut rng) {
        b.row(g, &format!("limit, {name}"), || {
            FinSets.limit(&diagram).map(|l| l.vertex)
        });
        let limit = FinSets.limit(&diagram).unwrap();
        let (test, tau) = cone_from(&diagram, 2000, &mut rng);
        b.row(g, &format!("into limit, {name}"), || {
            FinSets.universal_morphism_into_limit(&diagram, &limit, &test, &tau)
        });
        b.row(g, &format!("colimit, {name}"), || {
            FinSets.colimit(&diagram).map(|l| l.vertex)
        });
        let colimit = FinSets.colimit(&diagram).unwrap();
        let (test, tau) = cocone_from(&diagram, &mut rng);
        b.row(g, &format!("from colimit, {name}"), || {
            FinSets.universal_morphism_from_colimit(&diagram, &colimit, &test, &tau)
        });
    }

    let g = "FinSets functorial";
    let fs = [rng.map(100, 90), rng.map(100, 80), rng.map(100, 70)];
    let source = FinSets.direct_product(&[100, 100, 100]).unwrap();
    let range = FinSets.direct_product(&[90, 80, 70]).unwrap();
    b.row(g, "product 100³ → 90·80·70", || {
        FinSets.direct_product_on_morphisms(&source, &fs, &range)
    });
    let fs = [rng.map(100_000, 50_000), rng.map(200_000, 60_000)];
    let cosource = FinSets.coproduct(&[100_000, 200_000]).unwrap();
    let corange = FinSets.coproduct(&[50_000, 60_000]).unwrap();
    b.row(g, "coproduct 3·10⁵", || {
        FinSets.coproduct_on_morphisms(&cosource, &fs, &corange)
    });
    let mu = rng.map(200_000, 100_000);
    let range2 = [rng.coarse(100_000, 50, 3), rng.coarse(100_000, 50, 3)];
    let source2 = [compose(&mu, &range2[0]), compose(&mu, &range2[1])];
    let (eq, eq2) = (
        FinSets.equalizer(&source2).unwrap(),
        FinSets.equalizer(&range2).unwrap(),
    );
    b.row(g, "equalizer 2·10⁵ → 10⁵", || {
        FinSets.equalizer_functorial((&source2, &eq), &mu, (&range2, &eq2))
    });
    let nu = rng.map(100_000, 50_000);
    let cosource2 = [rng.map(80_000, 100_000), rng.map(80_000, 100_000)];
    let corange2 = [compose(&cosource2[0], &nu), compose(&cosource2[1], &nu)];
    let (q, q2) = (
        FinSets.coequalizer(&cosource2).unwrap(),
        FinSets.coequalizer(&corange2).unwrap(),
    );
    b.row(g, "coequalizer 10⁵ → 5·10⁴", || {
        FinSets.coequalizer_functorial((&cosource2, &q), &nu, (&corange2, &q2))
    });
    let mus = [rng.map(2000, 1500), rng.map(2000, 1500)];
    let cospan2 = [rng.map(1500, 300), rng.map(1500, 300)];
    let cospan = [compose(&mus[0], &cospan2[0]), compose(&mus[1], &cospan2[1])];
    let (p, p2) = (
        FinSets.fiber_product(&cospan).unwrap(),
        FinSets.fiber_product(&cospan2).unwrap(),
    );
    b.row(g, "fiber product 2000² over 300", || {
        FinSets.fiber_product_functorial((&cospan, &p), &mus, (&cospan2, &p2))
    });
    let span = [rng.map(100_000, 60_000), rng.map(100_000, 70_000)];
    let nus = [rng.map(60_000, 30_000), rng.map(70_000, 30_000)];
    let span2 = [compose(&span[0], &nus[0]), compose(&span[1], &nus[1])];
    let (s, s2) = (
        FinSets.pushout(&span).unwrap(),
        FinSets.pushout(&span2).unwrap(),
    );
    b.row(g, "pushout 10⁵", || {
        FinSets.pushout_functorial((&span, &s), &nus, (&span2, &s2))
    });

    let g = "FinSets exponentials";
    for (a2, a, bb, b2) in [(10, 8, 5, 8), (3, 12, 3, 9), (15, 4, 6, 4)] {
        let alpha = rng.map(a2, a);
        let beta = rng.map(bb, b2);
        b.row(g, &format!("on morphisms {a2}→{a}, {bb}→{b2}"), || {
            FinSets.exponential_on_morphisms(&alpha, &beta)
        });
        b.row(g, &format!("hom structure {a2}→{a}, {bb}→{b2}"), || {
            FinSets.hom_structure_on_morphisms(&alpha, &beta)
        });
    }
    let f = rng.map(20, 3);
    b.row(g, "interpret 20 → 3", || FinSets.interpret_morphism(&f));
    let x = FinSets.interpret_morphism(&f).unwrap();
    b.row(g, "interpret back 20 → 3", || {
        FinSets.interpret_as_morphism(&20, &3, &x)
    });
    let (alpha, beta) = (rng.map(6, 5), rng.map(4, 5));
    b.row(g, "derived lift 6→5 along 4→5", || {
        derived::lift(&FinSets, &alpha, &beta)
    });
    let (alpha, beta) = (rng.map(6, 4), rng.map(6, 5));
    b.row(g, "derived colift 6→4 along 6→5", || {
        derived::colift(&FinSets, &alpha, &beta)
    });
}

fn matrices(b: &Bench) {
    let mut rng = Rng(12);
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        let g = format!("matrices F_{p}");
        let (alpha, beta) = (rng.matrix(&m, 20, 18), rng.matrix(&m, 16, 22));
        b.row(&g, "hom structure 20×18, 16×22", || {
            m.hom_structure_on_morphisms(&alpha, &beta)
        });
        let f = rng.matrix(&m, 30, 30);
        b.row(&g, "interpret 30×30", || m.interpret_morphism(&f));
        let x = m.interpret_morphism(&f).unwrap();
        b.row(&g, "interpret back 30×30", || {
            m.interpret_as_morphism(&30, &30, &x)
        });
        let (alpha, beta) = (rng.matrix(&m, 3, 4), rng.matrix(&m, 5, 4));
        b.row(&g, "derived lift 3×4 along 5×4", || {
            derived::lift(&m, &alpha, &beta)
        });
        let fs = [
            rng.matrix(&m, 40, 30),
            rng.matrix(&m, 30, 40),
            rng.matrix(&m, 20, 20),
        ];
        let (source, range) = (
            m.direct_sum(&[40, 30, 20]).unwrap(),
            m.direct_sum(&[30, 40, 20]).unwrap(),
        );
        b.row(&g, "direct sum 90 → 90", || {
            m.direct_sum_functorial(&source, &fs, &range)
        });
        let mu = rng.matrix(&m, 40, 30);
        let f2 = rng.matrix(&m, 30, 20);
        let f = m.pre_compose(&mu, &f2).unwrap();
        let (k, k2) = (m.kernel(&f).unwrap(), m.kernel(&f2).unwrap());
        b.row(&g, "kernel 40 → 30", || {
            m.kernel_object_functorial((&f, &k), &mu, (&f2, &k2))
        });
        let nu = rng.matrix(&m, 20, 25);
        let g2 = m.pre_compose(&f, &nu).unwrap();
        let (c, c2) = (m.cokernel(&f).unwrap(), m.cokernel(&g2).unwrap());
        b.row(&g, "cokernel 20 → 25", || {
            m.cokernel_object_functorial((&f, &c), &nu, (&g2, &c2))
        });
        let (x, y) = (rng.matrix(&m, 6, 8), rng.matrix(&m, 5, 6));
        let diagram = Diagram::new(&m, vec![6, 8, 5], vec![(0, x, 1), (2, y, 0)]).unwrap();
        b.row(&g, "limit of a path 6,8,5", || m.limit(&diagram));
        b.row(&g, "colimit of a path 6,8,5", || m.colimit(&diagram));
    }
}

/// The full transformation monoid on `n` points: `a ; b` is `b ∘ a`.
fn transformations(n: usize) -> Arc<ValidatedFinCat> {
    let count = n.pow(n as u32);
    let digits = |code: usize| -> Vec<usize> {
        let mut out = vec![0; n];
        let mut c = code;
        for d in out.iter_mut().rev() {
            *d = c % n;
            c /= n;
        }
        out
    };
    let code = |d: &[usize]| d.iter().fold(0, |acc, &x| acc * n + x);
    let maps: Vec<Vec<usize>> = (0..count).map(digits).collect();
    let table: Vec<Vec<u32>> = maps
        .iter()
        .map(|a| {
            maps.iter()
                .map(|b| code(&a.iter().map(|&x| b[x]).collect::<Vec<_>>()) as u32)
                .collect()
        })
        .collect();
    let unit = code(&(0..n).collect::<Vec<_>>()) as u32;
    Arc::new(ValidatedFinCat::monoid(&table, unit).unwrap())
}

fn finite_categories(b: &Bench) {
    let g = "finite categories";
    let t4 = FiniteCategory::new(transformations(4));
    let n = 256u32;
    let betas: Vec<u32> = (0..n).step_by(17).collect();
    b.row(g, "T_4 lifts (256 × 16)", || {
        let mut found = 0usize;
        for alpha in 0..n {
            for beta in &betas {
                found += usize::from(t4.lift(&alpha, beta).unwrap().is_some());
            }
        }
        found
    });
    b.row(g, "T_4 colifts (256 × 16)", || {
        let mut found = 0usize;
        for alpha in 0..n {
            for beta in &betas {
                found += usize::from(t4.colift(&alpha, beta).unwrap().is_some());
            }
        }
        found
    });
    b.row(g, "T_4 hom structure (16 × 16)", || {
        betas
            .iter()
            .map(|alpha| {
                betas
                    .iter()
                    .map(|beta| t4.hom_structure_on_morphisms(alpha, beta).unwrap())
                    .fold(0u64, |acc, f| acc + f.images()[7] as u64)
            })
            .sum::<u64>()
    });
    let chain = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(40, |a, b| (b + 1) % (a + 1) == 0).unwrap(),
    ));
    let m = chain.category().morphism_count() as u32;
    b.row(g, "divisibility on 1..=40, lifts", || {
        let mut found = 0usize;
        for alpha in 0..m {
            for beta in (0..m).step_by(13) {
                if chain.range(&alpha) == chain.range(&beta) {
                    found += usize::from(chain.lift(&alpha, &beta).unwrap().is_some());
                }
            }
        }
        found
    });
    let by_listing = ByListing::new(t4.clone(), LIMIT);
    b.row(g, "T_4 by listing, lifts (64 × 4)", || {
        let mut found = 0usize;
        for alpha in (0..n).step_by(4) {
            for beta in betas.iter().step_by(4) {
                found += usize::from(by_listing.lift(&alpha, beta).unwrap().is_some());
            }
        }
        found
    });
}

/// Graphs `E ⇉ V`: objects `E = 0`, `V = 1`; morphisms `id_E = 0`, `id_V =
/// 1`, `s = 2`, `t = 3`.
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

fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

fn random_graph(category: &Arc<ValidatedFinCat>, v: usize, e: usize, rng: &mut Rng) -> CSet {
    let s = (0..e).map(|_| rng.below(v)).collect();
    let t = (0..e).map(|_| rng.below(v)).collect();
    graph(category, v, s, t)
}

fn csets(b: &Bench) -> Result<()> {
    let mut rng = Rng(13);
    let k = graphs();
    let c = Copresheaves::new(Arc::clone(&k));
    let listing = ByListing::new(c.clone(), LIMIT);
    let g = "C-sets (graphs)";
    // `A` a path of length 2, `B` a random graph, `C` a complete graph
    // with loops on 4 vertices.
    let a = graph(&k, 3, vec![0, 1], vec![1, 2]);
    let bb = random_graph(&k, 4, 9, &mut rng);
    let full = graph(
        &k,
        4,
        (0..16).map(|i| i / 4).collect(),
        (0..16).map(|i| i % 4).collect(),
    );
    let alphas = c.morphisms(&a, &full, LIMIT)?;
    let betas = c.morphisms(&bb, &full, LIMIT)?;
    let to_b = c.morphisms(&a, &bb, LIMIT)?;
    println!(
        "<!-- |Hom(A, C)| = {}, |Hom(B, C)| = {}, |Hom(A, B)| = {} -->",
        alphas.len(),
        betas.len(),
        to_b.len()
    );
    let few: Vec<_> = betas.iter().step_by(betas.len() / 8 + 1).collect();
    b.row(g, "lifts by listing (64 × 8)", || {
        let mut found = 0usize;
        for alpha in &alphas {
            for beta in &few {
                found += usize::from(listing.lift(alpha, beta).unwrap().is_some());
            }
        }
        found
    });
    b.row(g, "derived lifts by listing (16 × 8)", || {
        let mut found = 0usize;
        for alpha in alphas.iter().step_by(4) {
            for beta in &few {
                found += usize::from(derived::lift(&listing, alpha, beta).unwrap().is_some());
            }
        }
        found
    });
    // Colifts of `A → C` along `A → B`.
    let few_to_b: Vec<_> = to_b.iter().step_by(to_b.len() / 8 + 1).collect();
    b.row(g, "colifts by listing (64 × 8)", || {
        let mut found = 0usize;
        for alpha in &alphas {
            for beta in &few_to_b {
                found += usize::from(listing.colift(alpha, beta).unwrap().is_some());
            }
        }
        found
    });
    let ends = c.morphisms(&full, &full, LIMIT)?;
    let (alpha, beta) = (&to_b[to_b.len() / 2], &ends[ends.len() / 3]);
    b.row(g, "hom structure A→B, C→C", || {
        listing.hom_structure_on_morphisms(alpha, beta)
    });
    let id = c.identity_morphism(&full);
    b.row(g, "hom structure id_C, id_C", || {
        listing.hom_structure_on_morphisms(&id, &id)
    });
    b.row(g, "interpret A → C (all)", || {
        alphas
            .iter()
            .map(|f| listing.interpret_morphism(f).map(|x| x.images()[0]))
            .collect::<Result<Vec<_>>>()
    });
    let x = listing.interpret_morphism(&alphas[alphas.len() - 1])?;
    b.row(g, "interpret back A → C", || {
        listing.interpret_as_morphism(&a, &full, &x)
    });

    let g = "C-sets functorial";
    let xs = [
        random_graph(&k, 40, 120, &mut rng),
        random_graph(&k, 30, 100, &mut rng),
    ];
    let point = graph(&k, 1, vec![0], vec![0]);
    let ys = [full.clone(), point.clone()];
    // A random vertex map into the complete graph `full` (edge `(u, v)` is
    // `4u + v`), and the map onto the point.
    let vertices: Vec<u32> = (0..40).map(|_| rng.below(4)).collect();
    let x = &xs[0];
    let edges = (0..x.size(0))
        .map(|e| {
            let (s, t) = (x.map(2)[e], x.map(3)[e]);
            vertices[s as usize] * 4 + vertices[t as usize]
        })
        .collect();
    let fs = [
        NaturalMap::new(Arc::clone(x), full.clone(), vec![edges, vertices])?,
        NaturalMap::new(
            Arc::clone(&xs[1]),
            point.clone(),
            vec![vec![0; xs[1].size(0)], vec![0; xs[1].size(1)]],
        )?,
    ];
    let source = c.direct_product(&xs)?;
    let range = c.direct_product(&ys)?;
    b.row(g, "product of graphs 40·30 → 4·1", || {
        c.direct_product_on_morphisms(&source, &fs, &range)
    });
    let cosource = c.coproduct(&xs)?;
    let corange = c.coproduct(&ys)?;
    b.row(g, "coproduct of graphs", || {
        c.coproduct_on_morphisms(&cosource, &fs, &corange)
    });
    let edge = graph(&k, 2, vec![0], vec![1]);
    let path = graph(&k, 3, vec![0, 1], vec![1, 2]);
    let from_edge = c.morphisms(&edge, &path, LIMIT)?;
    let diagram = Diagram::new(
        &c,
        vec![edge.clone(), path.clone(), edge.clone()],
        vec![(0, from_edge[0].clone(), 1), (2, from_edge[1].clone(), 1)],
    )?;
    b.row(g, "limit of a cospan of graphs", || c.limit(&diagram));
    b.row(g, "colimit of a cospan of graphs", || c.colimit(&diagram));
    let limit = c.limit(&diagram)?;
    let tau = limit.legs.clone();
    b.row(g, "into the limit of graphs", || {
        c.universal_morphism_into_limit(&diagram, &limit, &limit.vertex, &tau)
    });
    Ok(())
}

fn main() {
    let fill = std::env::args()
        .nth(1)
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.2)
        / SAMPLES as f64;
    let filter = std::env::args().nth(2).unwrap_or_default();
    let b = Bench { fill, filter };
    println!("| group | case | answer | µs |");
    println!("|---|---|---|---|");
    finite_sets(&b);
    matrices(&b);
    finite_categories(&b);
    csets(&b).unwrap();
}
