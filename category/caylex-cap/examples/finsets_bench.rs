//! Timing of every `FinSets` construction and its universal morphism, at
//! sizes where each result has about 10^6–10^7 elements.
//!
//! `cargo run --release -p caylex-cap --example finsets_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 3), in seconds. The
//! largest rows hold a few hundred MB at once, so run it under
//! `ulimit -v 8000000` on a small machine. The inputs are fixed
//! pseudo-random data, so two builds can be compared row for row; the
//! rows between `new-only:begin` and `new-only:end` are deleted (with
//! `sed '/new-only:begin/,/new-only:end/d'`) to build this file against the
//! first version of `FinSets`, which lacks them or runs out of memory there.
use caylex_cap::limits::derived;
use caylex_cap::structure::cartesian_uncurry;
use caylex_cap::{
    CartesianClosed, Category, FinMap, FinSets, FiniteHomSets, HasCoequalizers, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiberProducts, HasImages, HasInitialObject, HasLifts,
    HasPushouts, HasSubobjectClassifier, HasTerminalObject, IsomorphismTests,
};
use std::hint::black_box;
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
    fn permutation(&mut self, n: usize) -> FinMap {
        let mut images: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            images.swap(i, self.below(i + 1) as usize);
        }
        FinMap::new(n, n, images).unwrap()
    }
}

struct Bench {
    reps: usize,
}
impl Bench {
    /// Times `f` `reps` times and prints the median; `size` describes the
    /// result. Returns the last result.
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

fn vertex<M>(c: &caylex_cap::Cone<usize, M>) -> String {
    c.vertex.to_string()
}
fn source(f: &FinMap) -> String {
    f.source().to_string()
}

fn main() {
    let reps = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(3usize);
    let b = Bench { reps };
    let mut rng = Rng(7);
    println!("| construction | result size | median (s) |");
    println!("|---|---|---|");

    // Basic operations.
    let big = 10_000_000;
    b.run("identity on 10^7", source, || {
        FinSets.identity_morphism(&big)
    });
    let (f, g) = (rng.map(big, big), rng.map(big, big));
    b.run("compose two maps 10^7 → 10^7", source, || {
        FinSets.pre_compose(&f, &g).unwrap()
    });
    drop((f, g));
    b.run(
        "all maps 20 → 2 (2^20 maps)",
        |v: &Vec<FinMap>| v.len().to_string(),
        || FinSets.morphisms(&20, &2, 1 << 21).unwrap(),
    );
    b.run(
        "all maps 10^7 → 1",
        |v: &Vec<FinMap>| v.len().to_string(),
        || FinSets.morphisms(&big, &1, 1).unwrap(),
    );
    b.run(
        "all maps 10^9 → 0 (none)",
        |v: &Vec<FinMap>| v.len().to_string(),
        || FinSets.morphisms(&1_000_000_000, &0, 1).unwrap(),
    );

    // Terminal and initial objects.
    b.run("into the terminal object from 10^7", source, || {
        FinSets
            .universal_morphism_into_terminal_object(&1, &big)
            .unwrap()
    });
    b.run("from the initial object into 10^7", source, || {
        FinSets
            .universal_morphism_from_initial_object(&0, &big)
            .unwrap()
    });

    // Products.
    let p = b.run("product 1000 × 1000 × 10", vertex, || {
        FinSets.direct_product(&[1000, 1000, 10]).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_direct_product(&p, &p.vertex, &p.legs)
            .unwrap()
    });
    drop(p);
    let p = b.run("product 3000 × 3000", vertex, || {
        FinSets.direct_product(&[3000, 3000]).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_direct_product(&p, &p.vertex, &p.legs)
            .unwrap()
    });
    drop(p);

    // Coproducts.
    let half = 5_000_000;
    let s = b.run("coproduct 5·10^6 + 5·10^6", vertex, || {
        FinSets.coproduct(&[half, half]).unwrap()
    });
    let tau = [rng.map(half, 1000), rng.map(half, 1000)];
    b.run(
        "  its universal morphism (two maps into 1000)",
        source,
        || {
            FinSets
                .universal_morphism_from_coproduct(&s, &1000, &tau)
                .unwrap()
        },
    );
    drop((s, tau));

    // Equalizers.
    let pair = [rng.map(big, 2), rng.map(big, 2)];
    let e = b.run("equalizer of two maps 10^7 → 2", vertex, || {
        FinSets.equalizer(&pair).unwrap()
    });
    b.run(
        "  its universal morphism (the embedding itself)",
        source,
        || {
            FinSets
                .universal_morphism_into_equalizer(&pair, &e, &e.legs[0])
                .unwrap()
        },
    );
    let few = FinMap::new(
        1000,
        big,
        (0..1000).map(|i| e.legs[0].apply(i * 997)).collect(),
    )
    .unwrap();
    b.run("  its universal morphism (1000 elements)", source, || {
        FinSets
            .universal_morphism_into_equalizer(&pair, &e, &few)
            .unwrap()
    });
    drop((pair, e, few));
    let many: Vec<FinMap> = (0..16).map(|_| rng.map(1_000_000, 2)).collect();
    let e = b.run("equalizer of 16 maps 10^6 → 2", vertex, || {
        FinSets.equalizer(&many).unwrap()
    });
    b.run(
        "  its universal morphism (the embedding itself)",
        source,
        || {
            FinSets
                .universal_morphism_into_equalizer(&many, &e, &e.legs[0])
                .unwrap()
        },
    );
    drop((many, e));
    let mut same: Vec<FinMap> = vec![rng.map(1_000_000, 1000)];
    for _ in 0..15 {
        same.push(same[0].clone());
    }
    b.run("equalizer of 16 equal maps 10^6 → 1000", vertex, || {
        FinSets.equalizer(&same).unwrap()
    });
    drop(same);

    // Coequalizers.
    let n = 1_000_000;
    let pair = [rng.map(n, n), rng.map(n, n)];
    let q = b.run("coequalizer of two maps 10^6 → 10^6", vertex, || {
        FinSets.coequalizer(&pair).unwrap()
    });
    b.run(
        "  its universal morphism (the projection itself)",
        source,
        || {
            FinSets
                .universal_morphism_from_coequalizer(&pair, &q, &q.legs[0])
                .unwrap()
        },
    );
    drop((pair, q));
    let pair = [rng.map(big, big), rng.map(big, big)];
    b.run("coequalizer of two maps 10^7 → 10^7", vertex, || {
        FinSets.coequalizer(&pair).unwrap()
    });
    drop(pair);
    // x ↦ x and x ↦ x + 1: one class, built as a path.
    let chain = [
        FinMap::new(big - 1, big, (0..big as u32 - 1).collect()).unwrap(),
        FinMap::new(big - 1, big, (1..big as u32).collect()).unwrap(),
    ];
    b.run(
        "coequalizer of x ↦ x, x ↦ x + 1 on 10^7",
        vertex,
        || FinSets.coequalizer(&chain).unwrap(),
    );
    drop(chain);
    let three: Vec<FinMap> = (0..3).map(|_| rng.map(n, 3 * n)).collect();
    b.run("coequalizer of three maps 10^6 → 3·10^6", vertex, || {
        FinSets.coequalizer(&three).unwrap()
    });
    drop(three);

    // Fiber products.
    let cospan = [rng.map(n, n), rng.map(n, n)];
    let fp = b.run("fiber product of two maps 10^6 → 10^6", vertex, || {
        FinSets.fiber_product(&cospan).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_fiber_product(&cospan, &fp, &fp.legs)
            .unwrap()
    });
    let sample: Vec<u32> = (0..1000).map(|_| rng.below(fp.vertex)).collect();
    let tau: Vec<FinMap> = fp
        .legs
        .iter()
        .map(|l| {
            FinMap::new(
                1000,
                l.range(),
                sample.iter().map(|&x| l.apply(x)).collect(),
            )
            .unwrap()
        })
        .collect();
    b.run("  its universal morphism (1000 elements)", source, || {
        FinSets
            .universal_morphism_into_fiber_product(&cospan, &fp, &tau)
            .unwrap()
    });
    drop((cospan, fp, tau));
    let dense = [rng.map(3000, 1), rng.map(3000, 1)];
    let fp = b.run("fiber product of two maps 3000 → 1", vertex, || {
        FinSets.fiber_product(&dense).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_fiber_product(&dense, &fp, &fp.legs)
            .unwrap()
    });
    drop((dense, fp));
    let cospan: Vec<FinMap> = (0..3).map(|_| rng.map(n, n)).collect();
    let fp = b.run("fiber product of three maps 10^6 → 10^6", vertex, || {
        FinSets.fiber_product(&cospan).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_fiber_product(&cospan, &fp, &fp.legs)
            .unwrap()
    });
    drop((cospan, fp));
    let dense: Vec<FinMap> = (0..3).map(|_| rng.map(200, 2)).collect();
    let fp = b.run("fiber product of three maps 200 → 2", vertex, || {
        FinSets.fiber_product(&dense).unwrap()
    });
    b.run("  its universal morphism (the cone itself)", source, || {
        FinSets
            .universal_morphism_into_fiber_product(&dense, &fp, &fp.legs)
            .unwrap()
    });
    drop((dense, fp));
    let sparse = [rng.map(n, 1 << 26), rng.map(n, 1 << 26)];
    b.run(
        "fiber product of two maps 10^6 → 2^26 (sparse)",
        vertex,
        || FinSets.fiber_product(&sparse).unwrap(),
    );
    drop(sparse);
    // new-only:begin (the first version lists tuples until it runs out of
    // memory, about 16 GB, before refusing)
    // Not drawn from `rng`, so that both builds see the same later inputs.
    let constant = FinMap::new(100_000, 1, vec![0; 100_000]).unwrap();
    let huge = [constant.clone(), constant];
    let _ = b.run(
        "fiber product of two maps 10^5 → 1 (10^10: too large)",
        |r: &caylex_cap::Result<_>| r.as_ref().map_or_else(|e| format!("{e}"), vertex),
        || FinSets.fiber_product(&huge),
    );
    drop(huge);
    // new-only:end

    // Pushouts.
    let span = [rng.map(n, n), rng.map(n, n)];
    let po = b.run("pushout of two maps 10^6 → 10^6", vertex, || {
        FinSets.pushout(&span).unwrap()
    });
    b.run(
        "  its universal morphism (the cocone itself)",
        source,
        || {
            FinSets
                .universal_morphism_from_pushout(&span, &po, &po.legs)
                .unwrap()
        },
    );
    drop((span, po));
    let span: Vec<FinMap> = (0..3).map(|_| rng.map(big / 3, big / 3)).collect();
    b.run(
        "pushout of three maps 3.3·10^6 → 3.3·10^6",
        vertex,
        || FinSets.pushout(&span).unwrap(),
    );
    drop(span);

    // Monomorphisms, epimorphisms, isomorphisms, images, lifts.
    let perm = rng.permutation(big);
    b.run(
        "is_monomorphism of a permutation of 10^7",
        |x: &bool| x.to_string(),
        || FinSets.is_monomorphism(&perm).unwrap(),
    );
    b.run(
        "is_epimorphism of a permutation of 10^7",
        |x: &bool| x.to_string(),
        || FinSets.is_epimorphism(&perm).unwrap(),
    );
    b.run("inverse of a permutation of 10^7", source, || {
        FinSets.inverse(&perm).unwrap()
    });
    let wide = rng.map(big / 2, big);
    b.run(
        "is_epimorphism of a map 5·10^6 → 10^7",
        |x: &bool| x.to_string(),
        || FinSets.is_epimorphism(&wide).unwrap(),
    );
    let narrow = rng.map(big, big / 2);
    b.run(
        "is_monomorphism of a map 10^7 → 5·10^6",
        |x: &bool| x.to_string(),
        || FinSets.is_monomorphism(&narrow).unwrap(),
    );
    drop((wide, narrow));
    let f = rng.map(big, big);
    b.run(
        "image factorization of a map 10^7 → 10^7",
        |i: &caylex_cap::ImageFactorization<usize, FinMap>| i.image.to_string(),
        || FinSets.image_factorization(&f).unwrap(),
    );
    let m = 1_000_000;
    let beta = FinMap::new(big, m, (0..big as u32).map(|x| x % m as u32).collect()).unwrap();
    let alpha = rng.map(big, m);
    b.run(
        "lift of a map 10^7 → 10^6 along a surjection 10^7 → 10^6",
        |l: &Option<FinMap>| l.as_ref().map_or("none".to_string(), source),
        || FinSets.lift(&alpha, &beta).unwrap(),
    );
    let h = rng.map(m, 1000);
    let alpha = FinSets.pre_compose(&beta, &h).unwrap();
    b.run(
        "colift of a map 10^7 → 1000 along a surjection 10^7 → 10^6",
        |l: &Option<FinMap>| l.as_ref().map_or("none".to_string(), source),
        || FinSets.colift(&alpha, &beta).unwrap(),
    );
    drop((perm, f, beta, alpha, h));
    // Maps into a set much larger than their source.
    let wide = 1usize << 28;
    let spread = FinMap::new(n, wide, (0..n as u32).map(|x| x * 268).collect()).unwrap();
    b.run(
        "is_monomorphism of an injection 10^6 → 2^28",
        |x: &bool| x.to_string(),
        || FinSets.is_monomorphism(&spread).unwrap(),
    );
    let f = rng.map(n, wide);
    b.run(
        "image factorization of a map 10^6 → 2^28",
        |i: &caylex_cap::ImageFactorization<usize, FinMap>| i.image.to_string(),
        || FinSets.image_factorization(&f).unwrap(),
    );
    let h = rng.map(n, n);
    let alpha = FinSets.pre_compose(&h, &spread).unwrap();
    b.run(
        "lift of a map 10^6 → 2^28 along an injection 10^6 → 2^28",
        |l: &Option<FinMap>| l.as_ref().map_or("none".to_string(), source),
        || FinSets.lift(&alpha, &spread).unwrap(),
    );
    drop((spread, f, h, alpha));

    // Exponentials.
    let (a, bb) = (10usize, 4usize);
    let _ = b.run(
        "exponential 4^(10^8) (too large)",
        |r: &caylex_cap::Result<usize>| format!("{r:?}"),
        || FinSets.exponential(&100_000_000, &4),
    );
    let _ = b.run(
        "exponential 0^(10^8)",
        |r: &caylex_cap::Result<usize>| format!("{r:?}"),
        || FinSets.exponential(&100_000_000, &0),
    );
    b.run("evaluation 4^10 × 10 → 4", source, || {
        FinSets.evaluation(&a, &bb).unwrap()
    });
    let x = 1_000_000;
    let product = FinSets.direct_product(&[x, a]).unwrap();
    let f = rng.map(x * a, bb);
    let lambda = b.run("λ of a map 10^6 × 10 → 4", source, || {
        FinSets.cartesian_lambda(&product, &bb, &f).unwrap()
    });
    drop((product, f));
    let small = FinMap::new(100_000, lambda.range(), lambda.images()[..100_000].to_vec()).unwrap();
    b.run("uncurry (derived) of a map 10^5 → 4^10", source, || {
        cartesian_uncurry(&FinSets, &a, &bb, &small).unwrap()
    });
    // new-only:begin (the first version has no direct λ-elimination)
    let g = FinMap::new(n, lambda.range(), lambda.images().to_vec()).unwrap();
    b.run("uncurry (direct) of a map 10^6 → 4^10", source, || {
        FinSets.cartesian_lambda_elimination(&a, &bb, &g).unwrap()
    });
    drop(g);
    // new-only:end
    drop((lambda, small));

    // The subobject classifier.
    let evens = FinMap::new(half, big, (0..half as u32).map(|x| 2 * x).collect()).unwrap();
    b.run("classifying map of the evens in 10^7", source, || {
        FinSets.classifying_morphism(&evens).unwrap()
    });
    let chi = rng.map(big, 2);
    b.run("subobject of a random χ: 10^7 → 2", source, || {
        FinSets.subobject(&chi).unwrap()
    });
    drop((evens, chi));

    // Derived constructions.
    let cospan = [rng.map(3000, 3000), rng.map(3000, 3000)];
    let d = b.run(
        "derived fiber product of two maps 3000 → 3000",
        |d: &derived::FiberProductFromProduct<usize, FinMap>| d.cone.vertex.to_string(),
        || derived::fiber_product_from_product_and_equalizer(&FinSets, &cospan).unwrap(),
    );
    b.run("  its universal morphism (the cone itself)", source, || {
        derived::universal_morphism_into_derived_fiber_product(
            &FinSets,
            &d,
            &d.cone.vertex,
            &d.cone.legs,
        )
        .unwrap()
    });
    drop((cospan, d));
    let span = [rng.map(half, half), rng.map(half, half)];
    b.run(
        "derived pushout of two maps 5·10^6 → 5·10^6",
        |d: &derived::FiberProductFromProduct<usize, FinMap>| d.cone.vertex.to_string(),
        || derived::pushout_from_coproduct_and_coequalizer(&FinSets, &span).unwrap(),
    );
    drop(span);
    let perm = rng.permutation(n);
    let _ = b.run(
        "is_monomorphism by kernel pair, permutation of 10^6",
        |r: &caylex_cap::Result<bool>| format!("{r:?}"),
        || derived::is_monomorphism_by_kernel_pair(&FinSets, &perm),
    );
    let _ = b.run(
        "is_epimorphism by cokernel pair, permutation of 10^6",
        |r: &caylex_cap::Result<bool>| format!("{r:?}"),
        || derived::is_epimorphism_by_cokernel_pair(&FinSets, &perm),
    );
}
