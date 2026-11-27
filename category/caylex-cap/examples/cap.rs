//! Timing of universal constructions on large inputs, chosen so that every
//! result has about 10^6 elements or fewer.
//! `cargo run --release -p caylex-cap --example cap`.
use caylex_cap::{
    Category, Copresheaves, FinMap, FinSets, HasCoequalizers, HasCoproducts, HasDirectProducts,
    HasEqualizers, HasFiberProducts, HasPushouts,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;
use std::time::Instant;

fn time<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64())
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n as u64) as u32
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
}

/// The parallel pair `E ⇉ V`, whose `C`-sets are directed graphs.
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

fn main() {
    let mut rng = Rng(5);
    println!("| construction | result | time (s) |");
    println!("|---|---|---|");
    let n = 1_000_000;
    // Two random maps into 10^6 points: about 10^6 pairs over a point.
    let (f, g) = (rng.map(n, n), rng.map(n, n));
    let (p, t) = time(|| FinSets.fiber_product(&[f.clone(), g.clone()]).unwrap());
    println!(
        "| FinSets fiber product of two maps 10^6 → 10^6 | {} | {t:.4} |",
        p.vertex
    );
    let (_, t) = time(|| {
        FinSets
            .universal_morphism_into_fiber_product(&[f.clone(), g.clone()], &p, &p.legs)
            .unwrap()
    });
    println!(
        "| its universal morphism (the cone itself) | {} | {t:.4} |",
        p.vertex
    );
    let (q, t) = time(|| FinSets.pushout(&[rng.map(n, n), rng.map(n, n)]).unwrap());
    println!(
        "| FinSets pushout of two maps 10^6 → 10^6 | {} | {t:.4} |",
        q.vertex
    );
    let (h, k) = (rng.map(n, 2), rng.map(n, 2));
    let (e, t) = time(|| FinSets.equalizer(&[h.clone(), k.clone()]).unwrap());
    println!(
        "| FinSets equalizer of two maps 10^6 → 2 | {} | {t:.4} |",
        e.vertex
    );
    let (c, t) = time(|| {
        FinSets
            .coequalizer(&[rng.map(n, n), rng.map(n, n)])
            .unwrap()
    });
    println!(
        "| FinSets coequalizer of two maps 10^6 → 10^6 | {} | {t:.4} |",
        c.vertex
    );
    let (d, t) = time(|| FinSets.direct_product(&[1000, 1000]).unwrap());
    println!("| FinSets product 10^3 × 10^3 | {} | {t:.4} |", d.vertex);

    let cat = parallel_pair();
    let graphs = Copresheaves::new(Arc::clone(&cat));
    let mut graph = |v: usize, e: usize| {
        let s = (0..e).map(|_| rng.below(v)).collect();
        let t = (0..e).map(|_| rng.below(v)).collect();
        Arc::new(Copresheaf::extend(Arc::clone(&cat), vec![e, v], &[2, 3], vec![s, t]).unwrap())
    };
    let (x, y) = (graph(1000, 1000), graph(1000, 1000));
    let (prod, t) = time(|| graphs.direct_product(&[x.clone(), y.clone()]).unwrap());
    println!(
        "| graph product, 10^3 vertices and edges each | {} vertices, {} edges | {t:.4} |",
        prod.vertex.size(1),
        prod.vertex.size(0)
    );
    let (sum, t) = time(|| graphs.coproduct(&[x.clone(), y.clone()]).unwrap());
    println!(
        "| graph coproduct of the same | {} vertices | {t:.4} |",
        sum.vertex.size(1)
    );
    let u = graph(300, 300);
    let square = graphs.direct_product(&[u.clone(), u.clone()]).unwrap();
    let (eq, t) = time(|| graphs.equalizer(&square.legs).unwrap());
    println!(
        "| graph equalizer of the projections of U × U (300 vertices and edges) | {} vertices | {t:.4} |",
        eq.vertex.size(1)
    );
    let (co, t) = time(|| graphs.coequalizer(&square.legs).unwrap());
    println!(
        "| graph coequalizer of the same | {} vertices | {t:.4} |",
        co.vertex.size(1)
    );
    let identity = graphs.identity_morphism(&u);
    let (fp, t) = time(|| {
        graphs
            .fiber_product(&[square.legs[0].clone(), identity.clone()])
            .unwrap()
    });
    println!(
        "| graph pullback of π_1: U × U → U along id_U | {} vertices | {t:.4} |",
        fp.vertex.size(1)
    );
    let (po, t) = time(|| {
        graphs
            .pushout(&[square.legs[0].clone(), square.legs[1].clone()])
            .unwrap()
    });
    println!(
        "| graph pushout of the two projections of U × U | {} vertices | {t:.4} |",
        po.vertex.size(1)
    );
}
