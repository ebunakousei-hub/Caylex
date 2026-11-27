//! Timing of `ValidatedFinCat` construction and `analyze` on growing
//! categories, with the peak resident memory of the process.
//! `cargo run --release -p caylex-fincat --example scale -- <name>` runs the
//! cases whose name equals `<name>` (all cases without an argument); run one
//! case per process to read its memory.
use caylex_cset::Budget;
use caylex_fincat::ValidatedFinCat;
use std::time::Instant;

fn closure(generators: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n = generators[0].len();
    let id: Vec<u32> = (0..n as u32).collect();
    let mut seen = std::collections::HashSet::new();
    let mut out = vec![id.clone()];
    seen.insert(id);
    let mut i = 0;
    while i < out.len() {
        for g in generators {
            let p: Vec<u32> = (0..n).map(|x| g[out[i][x] as usize]).collect();
            if seen.insert(p.clone()) {
                out.push(p);
            }
        }
        i += 1;
    }
    out
}
fn table(elements: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let index: std::collections::HashMap<&Vec<u32>, u32> = elements
        .iter()
        .enumerate()
        .map(|(i, e)| (e, i as u32))
        .collect();
    elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| {
                    let p: Vec<u32> = (0..a.len()).map(|x| b[a[x] as usize]).collect();
                    index[&p]
                })
                .collect()
        })
        .collect()
}
/// Peak resident memory of this process, in MiB (Linux).
fn peak_mib() -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1)?.parse::<f64>().ok())
        })
        .map_or(f64::NAN, |kib| kib / 1024.0)
}
fn run(name: &str, build_s: f64, c: ValidatedFinCat) {
    let t = Instant::now();
    let a = c.analyze(&Budget::default());
    let dt = t.elapsed().as_secs_f64();
    let order = match a {
        Ok(a) => {
            let order = a.automorphisms.order().to_string();
            if order.len() > 12 {
                format!("~10^{}", order.len() - 1)
            } else {
                order
            }
        }
        Err(e) => format!("error: {e}"),
    };
    println!(
        "| {name} | {} | {} | {order} | {build_s:.3} | {dt:.3} | {:.0} |",
        c.object_count(),
        c.morphism_count(),
        peak_mib()
    );
}
fn main() {
    let filter = std::env::args().nth(1).unwrap_or_default();
    let mut cases: Vec<(String, Box<dyn Fn() -> ValidatedFinCat>)> = vec![];
    for n in [64usize, 128, 256, 512, 1024] {
        cases.push((
            format!("BC{n}"),
            Box::new(move || {
                let t: Vec<Vec<u32>> = (0..n as u32)
                    .map(|a| (0..n as u32).map(|b| (a + b) % n as u32).collect())
                    .collect();
                ValidatedFinCat::monoid(&t, 0).unwrap()
            }),
        ));
    }
    for k in [4usize, 5, 6, 7, 8] {
        cases.push((
            format!("B(C2^{k})"),
            Box::new(move || {
                let n = 1u32 << k;
                let t: Vec<Vec<u32>> = (0..n).map(|a| (0..n).map(|b| a ^ b).collect()).collect();
                ValidatedFinCat::monoid(&t, 0).unwrap()
            }),
        ));
    }
    for n in [4usize, 5, 6] {
        cases.push((
            format!("B(S{n})"),
            Box::new(move || {
                let mut cyc: Vec<u32> = (1..n as u32).collect();
                cyc.push(0);
                let mut tr: Vec<u32> = (0..n as u32).collect();
                tr.swap(0, 1);
                let e = closure(&[cyc, tr]);
                ValidatedFinCat::monoid(&table(&e), 0).unwrap()
            }),
        ));
    }
    for n in [10usize, 20, 40, 60] {
        cases.push((
            format!("chain{n}"),
            Box::new(move || ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap()),
        ));
        cases.push((
            format!("codiscrete{n}"),
            Box::new(move || ValidatedFinCat::preorder(n, |_, _| true).unwrap()),
        ));
        cases.push((
            format!("subsets{n}"),
            Box::new(move || ValidatedFinCat::preorder(n, |a, b| a & b == a).unwrap()),
        ));
    }
    for (name, make) in cases {
        if filter.is_empty() || name == filter {
            let t = Instant::now();
            let c = make();
            run(&name, t.elapsed().as_secs_f64(), c);
        }
    }
}
