//! Timing of the functor layer: Knuth–Bendix and Todd–Coxeter on growing
//! presentations, `Σ` along a functor, hom-set counting in an infinite
//! category, and functor checks between finite categories.
//! `cargo run --release -p caylex-fpcat --example functors -- <prefix>` runs
//! the cases whose name starts with `<prefix>` (all without an argument).
use caylex_cset::{CSetData, Path, Schema, ValidatedCSet};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use caylex_fpcat::{
    HomSize, Limits, Presentation, PresentedFunctor, Rewriting, enumerate_category,
};
use std::sync::Arc;
use std::time::Instant;

/// The Coxeter presentation of `S_n` on `s_1, …, s_{n−1}`.
fn coxeter_a(n: usize) -> Arc<Presentation> {
    let mut b = Schema::builder();
    let x = b.object("x");
    let s: Vec<_> = (1..n).map(|i| b.morphism(format!("s{i}"), x, x)).collect();
    let word = |w: &[usize]| Path::new(x, w.iter().map(|&i| s[i]));
    for i in 0..n - 1 {
        b.equation(word(&[i, i]), word(&[]));
        for j in i + 1..n - 1 {
            if j == i + 1 {
                b.equation(word(&[i, j, i]), word(&[j, i, j]));
            } else {
                b.equation(word(&[i, j]), word(&[j, i]));
            }
        }
    }
    Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap())
}

/// The free category on a random graph with `n` vertices and `m` edges.
fn random_graph(n: usize, m: usize) -> Arc<Presentation> {
    let mut b = Schema::builder();
    let v: Vec<_> = (0..n).map(|i| b.object(format!("v{i}"))).collect();
    let mut state = 7u64;
    let mut below = |k: usize| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((state >> 33) % k as u64) as usize
    };
    for i in 0..m {
        let (a, c) = (below(n), below(n));
        b.morphism(format!("e{i}"), v[a], v[c]);
    }
    Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap())
}

fn time<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64())
}

fn main() {
    let filter = std::env::args().nth(1).unwrap_or_default();
    let run = |name: &str| name.starts_with(&filter);
    let limits = Limits::default();
    println!("| case | size | rules | time (s) |");
    println!("|---|---|---|---|");
    for n in [4usize, 5, 6, 7, 8] {
        let name = format!("KB S{n}");
        if run(&name) {
            let p = coxeter_a(n);
            let (r, t1) = time(|| Rewriting::complete(Arc::clone(&p), &limits).unwrap());
            let (size, t2) = time(|| r.hom_size(0, 0).unwrap());
            let HomSize::Finite(size) = size else {
                panic!()
            };
            println!(
                "| {name} complete + count | {size} | {} | {:.4} |",
                r.rules().len(),
                t1 + t2
            );
            if n <= 7 {
                let ((c, _), t3) = time(|| r.to_fincat(1 << 20).unwrap());
                println!(
                    "| {name} to_fincat (|S| = {}) | {} | | {t3:.4} |",
                    c.generating_set().len(),
                    c.morphism_count()
                );
            }
        }
        let name = format!("TC S{n}");
        if run(&name) && n <= 7 {
            let p = coxeter_a(n);
            let ((c, _), t) = time(|| enumerate_category(&p, &limits).unwrap());
            println!(
                "| {name} enumerate_category | {} | | {t:.4} |",
                c.morphism_count()
            );
        }
    }
    // Larger Coxeter groups: completion and counting against Todd–Coxeter
    // enumeration of the representable.
    let coxeter = |rank: usize, m: &dyn Fn(usize, usize) -> usize| {
        let mut b = Schema::builder();
        let x = b.object("x");
        let s: Vec<_> = (0..rank)
            .map(|i| b.morphism(format!("s{i}"), x, x))
            .collect();
        for i in 0..rank {
            b.equation(Path::new(x, [s[i], s[i]]), Path::identity(x));
            for j in i + 1..rank {
                let braid = |p: usize, q: usize| {
                    Path::new(
                        x,
                        (0..m(i, j)).map(|k| if k % 2 == 0 { s[p] } else { s[q] }),
                    )
                };
                b.equation(braid(i, j), braid(j, i));
            }
        }
        Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap())
    };
    let path = |last: usize, rank: usize| {
        move |i: usize, j: usize| match j - i {
            1 if j == rank - 1 => last,
            1 => 3,
            _ => 2,
        }
    };
    // E_n: a path 0 - 1 - … - (n−2) with node n−1 attached to node 2.
    let e = |rank: usize| {
        move |i: usize, j: usize| {
            let edge = (j == i + 1 && j < rank - 1) || (i == 2 && j == rank - 1);
            if edge { 3 } else { 2 }
        }
    };
    let groups: Vec<(String, Arc<Presentation>)> = vec![
        ("B6".into(), coxeter(6, &path(4, 6))),
        ("H4".into(), coxeter(4, &path(5, 4))),
        ("E6".into(), coxeter(6, &e(6))),
        ("E7".into(), coxeter(7, &e(7))),
    ];
    for (g, p) in groups {
        let name = format!("Coxeter {g}");
        if run(&name) {
            let (r, t1) = time(|| Rewriting::complete(Arc::clone(&p), &limits).unwrap());
            let (size, t2) = time(|| r.hom_size(0, 0).unwrap());
            let HomSize::Finite(size) = size else {
                panic!()
            };
            println!(
                "| {name} complete + count | {size} | {} | {:.4} |",
                r.rules().len(),
                t1 + t2
            );
            let (rep, t3) = time(|| {
                caylex_fpcat::representable(&p, p.schema().object(0).unwrap(), &limits).unwrap()
            });
            println!(
                "| {name} Todd–Coxeter representable | {} | | {t3:.4} |",
                rep.0.data().sizes[0]
            );
        }
    }
    // A finite category given by a presentation of itself: the chain, by
    // Knuth–Bendix and by Todd–Coxeter (about 10⁷ composites each).
    for n in [200usize, 400] {
        let name = format!("Chain{n}");
        if run(&name) {
            let c = ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap();
            let p = Arc::new(Presentation::of_fincat(&c).unwrap().0);
            let r = Rewriting::complete(Arc::clone(&p), &limits).unwrap();
            let ((k, _), t1) = time(|| r.to_fincat(1 << 20).unwrap());
            let ((e, _), t2) = time(|| enumerate_category(&p, &limits).unwrap());
            println!(
                "| {name} to_fincat | {} | {} | {t1:.4} |",
                k.morphism_count(),
                r.rules().len()
            );
            println!(
                "| {name} enumerate_category | {} | | {t2:.4} |",
                e.morphism_count()
            );
        }
    }
    // (Z/2)^k: many short rules, so many overlaps.
    for k in [40usize, 80] {
        let name = format!("Elementary{k}");
        if run(&name) {
            let mut b = Schema::builder();
            let x = b.object("x");
            let a: Vec<_> = (0..k).map(|i| b.morphism(format!("a{i}"), x, x)).collect();
            for i in 0..k {
                b.equation(Path::new(x, [a[i], a[i]]), Path::identity(x));
                for j in i + 1..k {
                    b.equation(Path::new(x, [a[i], a[j]]), Path::new(x, [a[j], a[i]]));
                }
            }
            let p = Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap());
            let (r, t) = time(|| Rewriting::complete(Arc::clone(&p), &limits).unwrap());
            let (v, tv) = time(|| r.verify());
            v.unwrap();
            println!(
                "| {name} complete (verify {tv:.4}) | 2^{k} | {} | {t:.4} |",
                r.rules().len()
            );
        }
    }
    // Σ along ⟨s_1⟩ → S_n of an involution on `points` points (induction:
    // [S_n : C2] · |X| elements).
    for (n, points) in [(5usize, 1000usize), (6, 1000), (7, 200)] {
        let name = format!("Sigma S{n}");
        if run(&name) {
            let target = coxeter_a(n);
            let r = Rewriting::complete(Arc::clone(&target), &limits).unwrap();
            let mut b = Schema::builder();
            let x = b.object("x");
            let a = b.morphism("a", x, x);
            b.equation(Path::new(x, [a, a]), Path::identity(x));
            let c2 = Arc::new(Presentation::new(Arc::new(b.build().unwrap())).unwrap());
            let f = PresentedFunctor::new(
                Arc::clone(&c2),
                &r,
                vec![target.schema().object(0).unwrap()],
                vec![target.path(0, &[0]).unwrap()],
            )
            .unwrap();
            let map = (0..points as u32).map(|i| i ^ 1).collect();
            let set = ValidatedCSet::new(
                Arc::clone(c2.schema()),
                CSetData {
                    sizes: vec![points],
                    maps: vec![map],
                    attributes: vec![],
                },
            )
            .unwrap();
            let ((sigma, _), t) = time(|| f.pushforward(&set, &limits).unwrap());
            println!(
                "| {name}, \\|X\\| = {points} | {} | | {t:.4} |",
                sigma.data().sizes[0]
            );
        }
    }
    // Hom-set sizes out of one object of a free category on a random graph.
    for (n, m) in [(1000usize, 1500usize), (10_000, 15_000)] {
        let name = format!("Hom free{n}");
        if run(&name) {
            let p = random_graph(n, m);
            let (r, t1) = time(|| Rewriting::complete(Arc::clone(&p), &limits).unwrap());
            let (infinite, t2) = time(|| {
                r.hom_sizes(0)
                    .unwrap()
                    .iter()
                    .filter(|&size| *size == HomSize::Infinite)
                    .count()
            });
            println!(
                "| {name} ({m} edges), all hom(0, b) | {infinite} infinite | | {:.4} |",
                t1 + t2
            );
            // One query from every object: each counts only what it reaches.
            let (finite, t3) = time(|| {
                (0..n as u32)
                    .filter(|&a| r.hom_size(a, 0).unwrap() != HomSize::Infinite)
                    .count()
            });
            println!("| {name}, hom(a, 0) for every a | {finite} finite | | {t3:.4} |");
        }
    }
    // Functor checks between finite categories: a generating set keeps the
    // composite check at |Mor| · |S| instead of the composable pairs.
    for n in [100usize, 200, 400] {
        let name = format!("Functor chain{n}");
        if run(&name) {
            let c = Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap());
            let id = FinFunctor::identity(Arc::clone(&c));
            let (f, t) = time(|| {
                FinFunctor::new(
                    Arc::clone(&c),
                    Arc::clone(&c),
                    id.object_map().to_vec(),
                    id.morphism_map().to_vec(),
                )
                .unwrap()
            });
            println!(
                "| {name} new ({} pairs) | {} | | {t:.4} |",
                c.composable_pairs(),
                c.morphism_count()
            );
            let ((full, faithful), t) = time(|| (f.is_full(), f.is_faithful()));
            assert!(full && faithful);
            println!("| {name} is_full + is_faithful | | | {t:.4} |");
            let ((lan, _), t) = time(|| {
                Copresheaf::representable(Arc::clone(&c), 0)
                    .left_kan(&f)
                    .unwrap()
            });
            println!(
                "| {name} left_kan of C(0, -) | {} | | {t:.4} |",
                lan.sizes().iter().sum::<usize>()
            );
        }
    }
}
