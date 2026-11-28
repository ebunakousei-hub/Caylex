//! Timing of the Catlab-style operations on `C`-sets: the constrained
//! homomorphism search, double-pushout rewriting (the matches and the first
//! rewrite), exponentials, and data migration `Σ`, `Π` with their units and
//! counits. The inputs are random graphs (`C`-sets over `E ⇉ V`) with a few
//! hundred elements, reflexive graphs and `Z/4`-sets.
//!
//! `cargo run --release -p caylex-cap --example catlab_bench [-- REPS
//! [FILTER]]` prints, for each case whose name contains `FILTER`, the
//! median of `REPS` runs (default 3) and the size of the answer (to compare
//! versions).
use caylex_cap::homsearch::{self, SearchOptions};
use caylex_cap::migration::{
    LeftPushforward, PiCounit, PiUnit, RightPushforward, SigmaCounit, SigmaUnit,
};
use caylex_cap::rewriting::{self, Rule};
use caylex_cap::{
    CSet, CartesianClosed, CartesianMonoidal, Category, Copresheaves, FiniteHomSets, Functor,
    HasDirectProducts, NaturalMap, NaturalTransformation, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use std::sync::Arc;
use std::time::Instant;

const LIMIT: usize = 1 << 22;
/// The vertices of the random graph of the isomorphism case.
const ISO: usize = 40;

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

/// `E ⇉ V`: objects `E = 0`, `V = 1`; morphisms `id_E`, `id_V`, `src`,
/// `tgt`.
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

/// Reflexive graphs: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`, `4 =
/// refl`, `5 = src ; refl`, `6 = tgt ; refl`, with `refl ; src = refl ; tgt
/// = id_V`.
fn reflexive_graphs() -> Arc<ValidatedFinCat> {
    let table = |f: u32, g: u32| -> Option<u32> {
        let (dom, cod) = ([0, 1, 0, 0, 1, 0, 0], [0, 1, 1, 1, 0, 0, 0]);
        if cod[f as usize] != dom[g as usize] {
            return None;
        }
        Some(match (f, g) {
            (0, g) | (1, g) => g,
            (f, 0) | (f, 1) => f,
            (2, 4) => 5,
            (3, 4) => 6,
            (4, 2) | (4, 3) => 1,
            (4, 5) | (4, 6) => 4,
            (5, 2) | (5, 3) => 2,
            (6, 2) | (6, 3) => 3,
            (5, _) => 5,
            (6, _) => 6,
            _ => unreachable!(),
        })
    };
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0, 1, 0, 0],
            vec![0, 1, 1, 1, 0, 0, 0],
            vec![0, 1],
            table,
        )
        .unwrap(),
    )
}

/// `B(Z/n)`.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

fn point() -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::from_fn(1, vec![0], vec![0], vec![0], |_, _| Some(0)).unwrap())
}

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![edges.len(), v], &[2, 3], vec![s, t]).unwrap())
}

fn random_edges(rng: &mut Rng, vertices: usize, edges: usize) -> Vec<(u32, u32)> {
    (0..edges)
        .map(|_| (rng.below(vertices), rng.below(vertices)))
        .collect()
}

fn symmetric(edges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    edges.iter().flat_map(|&(a, b)| [(a, b), (b, a)]).collect()
}

fn cycle(n: u32) -> Vec<(u32, u32)> {
    (0..n).map(|i| (i, (i + 1) % n)).collect()
}

/// A reflexive graph with the given non-degenerate edges: the edges are
/// those, then one loop `refl(v)` per vertex.
fn reflexive(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let mut s: Vec<u32> = edges.iter().map(|e| e.0).collect();
    let mut t: Vec<u32> = edges.iter().map(|e| e.1).collect();
    s.extend(0..v as u32);
    t.extend(0..v as u32);
    let refl = (0..v as u32).map(|x| edges.len() as u32 + x).collect();
    Arc::new(
        Copresheaf::extend(
            Arc::clone(c),
            vec![edges.len() + v, v],
            &[2, 3, 4],
            vec![s, t, refl],
        )
        .unwrap(),
    )
}

/// The `Z/n`-set on `0..m` where `1` acts by `sigma`.
fn z_set(c: &Arc<ValidatedFinCat>, sigma: &[u32]) -> CSet {
    let n = c.morphism_count();
    let mut maps: Vec<Vec<u32>> = vec![(0..sigma.len() as u32).collect()];
    for k in 1..n {
        let previous: &Vec<u32> = &maps[k - 1];
        let next = previous.iter().map(|&x| sigma[x as usize]).collect();
        maps.push(next);
    }
    Arc::new(Copresheaf::new(Arc::clone(c), vec![sigma.len()], maps).unwrap())
}

fn map(x: &CSet, y: &CSet, components: Vec<Vec<u32>>) -> NaturalMap {
    NaturalMap::new(Arc::clone(x), Arc::clone(y), components).unwrap()
}

fn time<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut times = Vec::with_capacity(reps);
    let mut out = None;
    for _ in 0..reps {
        let start = Instant::now();
        let value = f();
        times.push(start.elapsed().as_secs_f64() * 1e3);
        out = Some(value);
    }
    times.sort_by(f64::total_cmp);
    (times[times.len() / 2], out.unwrap())
}

/// The repetitions, and the cases to run (those whose name contains
/// `filter`).
struct Bench {
    reps: usize,
    filter: String,
}
impl Bench {
    fn run(&self, name: &str, f: impl FnMut() -> String) {
        if name.contains(&self.filter) {
            let (ms, answer) = time(self.reps, f);
            println!("{name:<58} {ms:>10.3} ms   {answer}");
        }
    }
}

fn main() {
    let bench = Bench {
        reps: std::env::args()
            .nth(1)
            .and_then(|s| s.parse().ok())
            .unwrap_or(3),
        filter: std::env::args().nth(2).unwrap_or_default(),
    };
    let g = graphs();
    let cat = Copresheaves::new(Arc::clone(&g));
    let mut rng = Rng(2026_1128);
    let big = graph(&g, 200, &random_edges(&mut rng, 200, 800));
    let path3 = graph(&g, 4, &[(0, 1), (1, 2), (2, 3)]);
    let triangle = graph(&g, 3, &cycle(3));
    let none = SearchOptions::default();
    let monic = SearchOptions::monic();

    // The homomorphism search.
    bench.run("homs: path(3) -> G(200, 800)", || {
        let found = homsearch::homomorphisms(&cat, &path3, &big, &none, LIMIT).unwrap();
        found.len().to_string()
    });
    bench.run("homs monic: path(3) -> G(200, 800)", || {
        let found = homsearch::homomorphisms(&cat, &path3, &big, &monic, LIMIT).unwrap();
        found.len().to_string()
    });
    bench.run("homs monic: triangle -> G(200, 800)", || {
        let found = homsearch::homomorphisms(&cat, &triangle, &big, &monic, LIMIT).unwrap();
        found.len().to_string()
    });
    let edges300 = random_edges(&mut rng, ISO, 3 * ISO);
    let g300 = graph(&g, ISO, &edges300);
    let mut relabel: Vec<u32> = (0..ISO as u32).collect();
    for i in (1..ISO).rev() {
        relabel.swap(i, rng.below(i + 1) as usize);
    }
    let mut moved: Vec<(u32, u32)> = edges300
        .iter()
        .map(|&(a, b)| (relabel[a as usize], relabel[b as usize]))
        .collect();
    moved.reverse();
    let g300b = graph(&g, ISO, &moved);
    bench.run("isomorphism: G(ISO, 3 ISO) to a relabelling", || {
        let found = homsearch::isomorphism(&cat, &g300, &g300b).unwrap();
        found.is_some().to_string()
    });
    let c12 = graph(&g, 12, &symmetric(&cycle(12)));
    let k3 = graph(&g, 3, &symmetric(&cycle(3)));
    bench.run("homs: symmetric C_12 -> K_3 (colourings)", || {
        let found = homsearch::homomorphisms(&cat, &c12, &k3, &none, LIMIT).unwrap();
        found.len().to_string()
    });
    bench.run("homs epic: symmetric C_12 -> K_3", || {
        let found =
            homsearch::homomorphisms(&cat, &c12, &k3, &SearchOptions::epic(), LIMIT).unwrap();
        found.len().to_string()
    });
    let bipartite: Vec<(u32, u32)> = (0..120)
        .map(|_| (rng.below(30), 30 + rng.below(30)))
        .collect();
    let bip = graph(&g, 60, &symmetric(&bipartite));
    let c5 = graph(&g, 5, &symmetric(&cycle(5)));
    bench.run(
        "is_homomorphic: symmetric C_5 -> bipartite(60, 120)",
        || {
            homsearch::is_homomorphic(&cat, &c5, &bip, &none)
                .unwrap()
                .to_string()
        },
    );
    let discrete = graph(&g, 5000, &[]);
    let dot = graph(&g, 1, &[]);
    bench.run("homomorphism: 5000 points -> 1 point", || {
        let found = homsearch::homomorphism(&cat, &discrete, &dot, &none).unwrap();
        found.is_some().to_string()
    });

    // Rewriting.
    let edge = graph(&g, 2, &[(0, 1)]);
    let two = graph(&g, 2, &[]);
    let delete_edge = Rule::new(
        &cat,
        map(&two, &edge, vec![vec![], vec![0, 1]]),
        cat.identity_morphism(&two),
    )
    .unwrap();
    bench.run("matches: delete an edge in G(200, 800)", || {
        let found = rewriting::matches(&cat, &delete_edge, &big, LIMIT).unwrap();
        found.len().to_string()
    });
    let empty = graph(&g, 0, &[]);
    let delete_vertex = Rule::new(
        &cat,
        map(&empty, &dot, vec![vec![], vec![]]),
        cat.identity_morphism(&empty),
    )
    .unwrap();
    let sparse = graph(&g, 400, &random_edges(&mut rng, 400, 300));
    bench.run("matches: delete a vertex in G(400, 300)", || {
        let found = rewriting::matches(&cat, &delete_vertex, &sparse, LIMIT).unwrap();
        found.len().to_string()
    });
    let path2 = graph(&g, 3, &[(0, 1), (1, 2)]);
    let three = graph(&g, 3, &[]);
    let delete_path = Rule::new(
        &cat,
        map(&three, &path2, vec![vec![], vec![0, 1, 2]]),
        cat.identity_morphism(&three),
    )
    .unwrap();
    bench.run("matches: delete a 2-path in G(200, 800)", || {
        let found = rewriting::matches(&cat, &delete_path, &big, LIMIT).unwrap();
        found.len().to_string()
    });
    bench.run("rewrite: delete a 2-path in G(200, 800)", || {
        let (_, r) = rewriting::rewrite(&cat, &delete_path, &big)
            .unwrap()
            .unwrap();
        format!("{:?}", r.result.sizes())
    });

    // Exponentials. Each run starts from a fresh `Copresheaves`, so that a
    // cache of exponentials (if any) starts empty: the first call of a run
    // computes, the later ones of the same run may reuse.
    let small = graph(&g, 6, &random_edges(&mut rng, 6, 12));
    bench.run("exponential: G(6, 12)^edge", || {
        let e = Copresheaves::new(Arc::clone(&g))
            .exponential(&edge, &small)
            .unwrap();
        format!("{:?}", e.sizes())
    });
    let medium = graph(&g, 4, &random_edges(&mut rng, 4, 8));
    let x = graph(&g, 3, &[(0, 1), (1, 2), (2, 0)]);
    bench.run("lambda: every f: triangle × edge -> G(4, 8)", || {
        let fresh = Copresheaves::new(Arc::clone(&g));
        let product = fresh
            .direct_product(&[Arc::clone(&x), Arc::clone(&edge)])
            .unwrap();
        let fs = fresh.morphisms(&product.vertex, &medium, LIMIT).unwrap();
        let mut total = 0usize;
        for f in &fs {
            let l = fresh.cartesian_lambda(&product, &medium, f).unwrap();
            total += l.components()[1][0] as usize;
        }
        format!("{} maps, {total}", fs.len())
    });
    let r = reflexive_graphs();
    let robjects = [
        reflexive(&r, 1, &[]),
        reflexive(&r, 2, &[(0, 1)]),
        reflexive(&r, 2, &[(0, 1), (1, 0)]),
    ];
    bench.run("closed monoidal axioms: 3 reflexive graphs", || {
        check::closed_monoidal_axioms(
            &CartesianMonoidal(Copresheaves::new(Arc::clone(&r))),
            &robjects,
            LIMIT,
        )
        .unwrap();
        "ok".to_string()
    });
    let z4 = cyclic(4);
    let regular = z_set(&z4, &[1, 2, 3, 0]);
    let six = z_set(&z4, &[1, 0, 3, 2, 4, 5]);
    bench.run("exponential: Z/4-sets, six^regular", || {
        let e = Copresheaves::new(Arc::clone(&z4))
            .exponential(&regular, &six)
            .unwrap();
        format!("{:?}", e.sizes())
    });

    // Data migration.
    let one = point();
    let bang = FinFunctor::new(
        Arc::clone(&g),
        Arc::clone(&one),
        vec![0, 0],
        vec![0, 0, 0, 0],
    )
    .unwrap();
    let vertex = FinFunctor::new(Arc::clone(&one), Arc::clone(&g), vec![1], vec![1]).unwrap();
    let huge = graph(&g, 2000, &random_edges(&mut rng, 2000, 1500));
    let sigma = LeftPushforward::new(bang.clone());
    bench.run("Σ_!: components of G(2000, 1500)", || {
        format!("{:?}", sigma.apply_object(&huge).unwrap().sizes())
    });
    let id = cat.identity_morphism(&huge);
    bench.run("Σ_! on id of G(2000, 1500)", || {
        format!("{:?}", sigma.apply_morphism(&id).unwrap().range().sizes())
    });
    let unit = SigmaUnit::new(bang.clone()).unwrap();
    bench.run("η of Σ_! ⊣ Δ_! at G(2000, 1500)", || {
        format!("{:?}", unit.component(&huge).unwrap().range().sizes())
    });
    let set = |n: usize| -> CSet {
        Arc::new(Copresheaf::new(Arc::clone(&one), vec![n], vec![(0..n as u32).collect()]).unwrap())
    };
    let counit = SigmaCounit::new(bang.clone()).unwrap();
    bench.run("ε of Σ_! ⊣ Δ_! at a set of 3000", || {
        format!(
            "{:?}",
            counit.component(&set(3000)).unwrap().source().sizes()
        )
    });
    let loops = graph(&g, 300, &random_edges(&mut rng, 300, 600));
    let pi = RightPushforward::new(bang.clone(), LIMIT);
    bench.run("Π_!: loops of G(300, 600)", || {
        format!("{:?}", pi.apply_object(&loops).unwrap().sizes())
    });
    let pi_v = RightPushforward::new(vertex.clone(), LIMIT);
    let s40 = set(40);
    bench.run("Π_V: complete graph on 40", || {
        format!("{:?}", pi_v.apply_object(&s40).unwrap().sizes())
    });
    let id40 = Copresheaves::new(Arc::clone(&one)).identity_morphism(&s40);
    bench.run("Π_V on id of a set of 40", || {
        format!("{:?}", pi_v.apply_morphism(&id40).unwrap().range().sizes())
    });
    let pi_counit = PiCounit::new(vertex.clone(), LIMIT).unwrap();
    bench.run("ε of Δ_V ⊣ Π_V at a set of 40", || {
        format!("{:?}", pi_counit.component(&s40).unwrap().source().sizes())
    });
    let pi_unit = PiUnit::new(vertex.clone(), LIMIT).unwrap();
    let g60 = graph(&g, 60, &random_edges(&mut rng, 60, 200));
    bench.run("η of Δ_V ⊣ Π_V at G(60, 200)", || {
        format!("{:?}", pi_unit.component(&g60).unwrap().range().sizes())
    });
    let sigma_v = LeftPushforward::new(vertex);
    let sets = [set(0), set(1), set(3)];
    bench.run("functor axioms of Σ_V and Π_V on 3 sets", || {
        check::functor_axioms(&sigma_v, &sets, LIMIT).unwrap();
        check::functor_axioms(&pi_v, &sets, LIMIT).unwrap();
        "ok".to_string()
    });
}
