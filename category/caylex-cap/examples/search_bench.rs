//! Timing of the search for limits and colimits in finite categories
//! (`caylex_cap::FiniteCategory`), on families of growing size: subset
//! lattices, chains, grids (products of chains), posets without meets,
//! discrete categories, groups and monoids `BM`, and the full category of
//! the sets with at most `s` points; then the checks of `caylex_cap::check`.
//! Each row is a construction, its answer (the vertex, or `none` when it
//! does not exist) and its time. Once a construction of a family takes
//! longer than the budget, its larger sizes are skipped. Times are in
//! microseconds, the mean of enough runs to fill 0.05 s.
//!
//! `cargo run --release -p caylex-cap --example search_bench [-- budget]`,
//! with the budget in seconds (default 2).
use caylex_cap::{
    Category, FinSets, FiniteCategory, FiniteHomSets, HasCoequalizers, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiberProducts, HasInitialObject, HasPushouts,
    HasTerminalObject, check,
};
use caylex_fincat::ValidatedFinCat;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use std::sync::Arc;
use std::time::Instant;

/// The time of one run of `f`, as the mean of enough runs to fill 0.05 s
/// when one run is short.
fn measure<T>(mut f: impl FnMut() -> T) -> (T, f64) {
    let start = Instant::now();
    let mut out = f();
    let once = start.elapsed().as_secs_f64();
    if once >= 0.02 {
        return (out, once);
    }
    let runs = ((0.05 / once.max(1e-8)) as usize).clamp(1, 1_000_000);
    let start = Instant::now();
    for _ in 0..runs {
        out = f();
    }
    (out, start.elapsed().as_secs_f64() / runs as f64)
}

/// Seconds as microseconds, to three significant digits.
fn micros(seconds: f64) -> String {
    let us = seconds * 1e6;
    match us {
        us if us < 10.0 => format!("{us:.2}"),
        us if us < 100.0 => format!("{us:.1}"),
        us => format!("{us:.0}"),
    }
}

struct Bench {
    budget: f64,
    slow: HashSet<String>,
}

impl Bench {
    /// One row; `f` returns the answer.
    fn row(&mut self, family: &str, size: &str, construction: &str, f: impl FnMut() -> String) {
        let key = format!("{family}/{construction}");
        if self.slow.contains(&key) {
            println!("| {family} | {size} | {construction} | skipped | — |");
            return;
        }
        let (answer, seconds) = measure(f);
        println!(
            "| {family} | {size} | {construction} | {answer} | {} |",
            micros(seconds)
        );
        if seconds > self.budget {
            self.slow.insert(key);
        }
    }

    /// Builds a category and its `FiniteCategory`, each timed as a row.
    fn build(&mut self, family: &str, f: impl FnMut() -> ValidatedFinCat) -> FiniteCategory {
        let (c, seconds) = measure(f);
        let c = Arc::new(c);
        let size = format!("{} / {}", c.object_count(), c.morphism_count());
        println!(
            "| {family} | {size} | ValidatedFinCat | — | {} |",
            micros(seconds)
        );
        let (finite, seconds) = measure(|| FiniteCategory::new(Arc::clone(&c)));
        println!(
            "| {family} | {size} | FiniteCategory::new | — | {} |",
            micros(seconds)
        );
        finite
    }

    /// The limits and colimits of `c` for the given inputs.
    fn constructions(&mut self, family: &str, c: &FiniteCategory, inputs: &Inputs) {
        let size = format!(
            "{} / {}",
            c.category().object_count(),
            c.category().morphism_count()
        );
        let object = |r: caylex_cap::Result<u32>| match r {
            Ok(v) => v.to_string(),
            Err(caylex_cap::Error::DoesNotExist(_)) => "none".to_string(),
            Err(e) => format!("error: {e}"),
        };
        let vertex =
            |r: caylex_cap::Result<caylex_cap::Cone<u32, u32>>| object(r.map(|c| c.vertex));
        self.row(family, &size, "terminal", || object(c.terminal_object()));
        self.row(family, &size, "initial", || object(c.initial_object()));
        for factors in &inputs.factors {
            let name = format!("product {factors:?}");
            self.row(family, &size, &name, || vertex(c.direct_product(factors)));
            let name = format!("coproduct {factors:?}");
            self.row(family, &size, &name, || vertex(c.coproduct(factors)));
        }
        for (i, pair) in inputs.parallel.iter().enumerate() {
            let name = format!("equalizer #{i}");
            self.row(family, &size, &name, || vertex(c.equalizer(pair)));
            let name = format!("coequalizer #{i}");
            self.row(family, &size, &name, || vertex(c.coequalizer(pair)));
        }
        for (i, cospan) in inputs.cospans.iter().enumerate() {
            let name = format!("fiber product #{i}");
            self.row(family, &size, &name, || vertex(c.fiber_product(cospan)));
        }
        for (i, span) in inputs.spans.iter().enumerate() {
            let name = format!("pushout #{i}");
            self.row(family, &size, &name, || vertex(c.pushout(span)));
        }
    }
}

#[derive(Default)]
struct Inputs {
    factors: Vec<Vec<u32>>,
    parallel: Vec<[u32; 2]>,
    cospans: Vec<[u32; 2]>,
    spans: Vec<[u32; 2]>,
}

fn finite(c: ValidatedFinCat) -> FiniteCategory {
    FiniteCategory::new(Arc::new(c))
}

/// The first morphism `a → b`.
fn arrow(c: &FiniteCategory, a: u32, b: u32) -> u32 {
    c.morphisms(&a, &b, usize::MAX).unwrap()[0]
}

/// Inputs in a preorder: the product of `a` and `b`, the fiber product of
/// `a → top ← b`, the pushout of `a ← bottom → b`, an equalizer `(f, f)`.
fn poset_inputs(c: &FiniteCategory, a: u32, b: u32, bottom: u32, top: u32) -> Inputs {
    Inputs {
        factors: vec![vec![a, b]],
        parallel: vec![[arrow(c, a, top); 2]],
        cospans: vec![[arrow(c, a, top), arrow(c, b, top)]],
        spans: vec![[arrow(c, bottom, a), arrow(c, bottom, b)]],
    }
}

/// Inputs in a one-object category: the product `* × *`, equalizers of
/// `(f, f)` and `(f, g)`, the fiber product and pushout of `(f, g)`.
fn monoid_inputs(f: u32, g: u32) -> Inputs {
    Inputs {
        factors: vec![vec![0, 0]],
        parallel: vec![[f, f], [f, g]],
        cospans: vec![[f, g]],
        spans: vec![[f, g]],
    }
}

fn table_of<T: Clone + Eq + Hash>(elements: &[T], product: impl Fn(&T, &T) -> T) -> Vec<Vec<u32>> {
    let index: HashMap<&T, u32> = elements.iter().zip(0..).collect();
    elements
        .iter()
        .map(|a| elements.iter().map(|b| index[&product(a, b)]).collect())
        .collect()
}

/// All maps `0..n → 0..n` in lexicographic order of their images, so the
/// identity is not the first element; `f ; g` is `f` then `g`.
fn maps(n: u32, points: u32) -> Vec<Vec<u32>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|prefix: Vec<u32>| {
                (0..points).map(move |x| {
                    let mut v = prefix.clone();
                    v.push(x);
                    v
                })
            })
            .collect();
    }
    out
}

fn transformation_monoid(n: u32) -> (ValidatedFinCat, u32, u32) {
    let elements = maps(n, n);
    let table = table_of(&elements, |a, b| a.iter().map(|&x| b[x as usize]).collect());
    let identity: Vec<u32> = (0..n).collect();
    let unit = elements.iter().position(|e| *e == identity).unwrap() as u32;
    // f: a constant map, g: a transposition (when n ≥ 2).
    let mut swap = identity.clone();
    swap.swap(0, (n - 1) as usize);
    let g = elements.iter().position(|e| *e == swap).unwrap() as u32;
    (ValidatedFinCat::monoid(&table, unit).unwrap(), 0, g)
}

fn symmetric_group(n: u32) -> ValidatedFinCat {
    let elements: Vec<Vec<u32>> = maps(n, n)
        .into_iter()
        .filter(|p| {
            let mut seen = vec![false; n as usize];
            p.iter()
                .all(|&x| !std::mem::replace(&mut seen[x as usize], true))
        })
        .collect();
    let table = table_of(&elements, |a, b| a.iter().map(|&x| b[x as usize]).collect());
    let identity: Vec<u32> = (0..n).collect();
    let unit = elements.iter().position(|e| *e == identity).unwrap() as u32;
    ValidatedFinCat::monoid(&table, unit).unwrap()
}

fn cyclic(n: u32) -> ValidatedFinCat {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    ValidatedFinCat::monoid(&table, 0).unwrap()
}

/// The sets `0..a` for `a ≤ s` and all maps between them. A map `a → b` is
/// numbered `offset(a, b)` plus its images read in base `b`.
fn finite_sets_up_to(s: u32) -> ValidatedFinCat {
    let o = s + 1;
    let mut offset = vec![0u32; (o * o) as usize];
    let (mut dom, mut cod) = (Vec::new(), Vec::new());
    for a in 0..o {
        for b in 0..o {
            offset[(a * o + b) as usize] = dom.len() as u32;
            let count = b.pow(a);
            dom.extend(std::iter::repeat_n(a, count as usize));
            cod.extend(std::iter::repeat_n(b, count as usize));
        }
    }
    let images = |f: u32, a: u32, b: u32| -> Vec<u32> {
        let mut code = f - offset[(a * o + b) as usize];
        let mut out = vec![0; a as usize];
        for x in (0..a as usize).rev() {
            out[x] = code % b;
            code /= b;
        }
        out
    };
    let identity = (0..o)
        .map(|a| offset[(a * o + a) as usize] + (0..a).fold(0, |code, x| code * a + x))
        .collect();
    let (d, c) = (dom.clone(), cod.clone());
    ValidatedFinCat::from_fn(o as usize, dom, cod, identity, |f, g| {
        let (a, b, e) = (d[f as usize], c[f as usize], c[g as usize]);
        let (first, second) = (images(f, a, b), images(g, b, e));
        let code = first
            .iter()
            .fold(0, |code, &x| code * e + second[x as usize]);
        Some(offset[(a * o + e) as usize] + code)
    })
    .unwrap()
}

/// The map `a → b` with the given images, in `finite_sets_up_to(s)`.
fn set_map(c: &FiniteCategory, a: u32, b: u32, images: &[u32]) -> u32 {
    let code = images.iter().fold(0, |code, &x| code * b + x);
    c.morphisms(&a, &b, usize::MAX).unwrap()[code as usize]
}

fn main() {
    let budget: f64 = std::env::args()
        .nth(1)
        .map_or(2.0, |s| s.parse().expect("the budget in seconds"));
    let mut bench = Bench {
        budget,
        slow: HashSet::new(),
    };
    println!("| family | objects / morphisms | construction | answer | µs |");
    println!("|---|---|---|---|---|");

    for k in 3..=10u32 {
        let n = 1u32 << k;
        let c = bench.build("subsets 2^k", || {
            ValidatedFinCat::preorder(n as usize, |a, b| a & b == a).unwrap()
        });
        let mask = n - 1;
        let (a, b) = (0x5555_5555 & mask, 0x3333_3333 & mask);
        bench.constructions("subsets 2^k", &c, &poset_inputs(&c, a, b, 0, mask));
    }
    for n in [25u32, 50, 100, 200, 400] {
        let c = bench.build("chain", || {
            ValidatedFinCat::preorder(n as usize, |a, b| a <= b).unwrap()
        });
        bench.constructions("chain", &c, &poset_inputs(&c, n / 3, 2 * n / 3, 0, n - 1));
    }
    for n in [4u32, 8, 12, 16] {
        let c = bench.build("grid n × n", || {
            ValidatedFinCat::preorder((n * n) as usize, |a, b| a / n <= b / n && a % n <= b % n)
                .unwrap()
        });
        let (a, b) = (n + (n - 2), (n - 2) * n + 1);
        bench.constructions("grid n × n", &c, &poset_inputs(&c, a, b, 0, n * n - 1));
    }
    // k minimal elements below k maximal ones: no meets of maximal
    // elements, no joins of minimal ones.
    for k in [8u32, 32, 128] {
        let c = finite(
            ValidatedFinCat::preorder((2 * k) as usize, |a, b| a == b || (a < k && b >= k))
                .unwrap(),
        );
        let inputs = Inputs {
            factors: vec![vec![k, k + 1], vec![0, 1]],
            parallel: vec![],
            cospans: vec![[arrow(&c, 0, k), arrow(&c, 1, k)]],
            spans: vec![[arrow(&c, 0, k), arrow(&c, 0, k + 1)]],
        };
        bench.constructions("crown k + k", &c, &inputs);
    }
    for n in [16usize, 64, 256] {
        let c = finite(ValidatedFinCat::preorder(n, |a, b| a == b).unwrap());
        let inputs = Inputs {
            factors: vec![vec![0, 1]],
            ..Inputs::default()
        };
        bench.constructions("discrete", &c, &inputs);
    }
    for n in [16u32, 64, 256, 1024, 4096] {
        bench.constructions("BZ/n", &finite(cyclic(n)), &monoid_inputs(1, 2));
    }
    for n in [3u32, 4, 5, 6] {
        bench.constructions("BS_n", &finite(symmetric_group(n)), &monoid_inputs(1, 2));
    }
    for n in [2u32, 3, 4, 5] {
        let (m, f, g) = transformation_monoid(n);
        bench.constructions("BT_n (all maps)", &finite(m), &monoid_inputs(f, g));
    }
    for s in [2u32, 3, 4, 5] {
        let c = bench.build("sets ≤ s", || finite_sets_up_to(s));
        let f = set_map(&c, 2, 2, &[0, 1]);
        let g = set_map(&c, 2, 2, &[1, 1]);
        let inputs = Inputs {
            factors: vec![vec![2, 2], vec![1, 2]],
            parallel: vec![[f, g]],
            cospans: vec![[f, g]],
            spans: vec![[f, g]],
        };
        bench.constructions("sets ≤ s", &c, &inputs);
    }

    // The checks, by definition.
    for (a, b, t) in [
        (2usize, 2usize, 2usize),
        (2, 2, 3),
        (3, 3, 3),
        (3, 3, 4),
        (4, 4, 4),
    ] {
        let name = format!("FinSets {a} × {b}, test {t}");
        bench.row("check product", "—", &name, || {
            check::direct_product(&FinSets, &[a, b], &[t], 1 << 24)
                .map_or_else(|e| e.to_string(), |()| "ok".to_string())
        });
    }
    for k in [3u32, 4, 5] {
        let c = finite(ValidatedFinCat::preorder(1 << k, |a, b| a & b == a).unwrap());
        let objects: Vec<u32> = (0..1 << k).collect();
        bench.row(
            "check axioms",
            &format!("subsets 2^{k}"),
            "category axioms",
            || {
                check::category_axioms(&c, &objects, 1 << 24)
                    .map_or_else(|e| e.to_string(), |()| "ok".to_string())
            },
        );
    }
    for s in [3u32, 4] {
        let c = finite(finite_sets_up_to(s));
        let objects: Vec<u32> = (0..=s).collect();
        bench.row(
            "check axioms",
            &format!("sets ≤ {s}"),
            "category axioms",
            || {
                check::category_axioms(&c, &objects, 1 << 24)
                    .map_or_else(|e| e.to_string(), |()| "ok".to_string())
            },
        );
        bench.row(
            "check product",
            &format!("sets ≤ {s}"),
            "2 × 2, all tests",
            || {
                check::direct_product(&c, &[2, 2], &objects, 1 << 24)
                    .map_or_else(|e| e.to_string(), |()| "ok".to_string())
            },
        );
    }
    // Keep the trait in use for the old and new builds alike.
    let _ = FinSets.identity_morphism(&0);
}
