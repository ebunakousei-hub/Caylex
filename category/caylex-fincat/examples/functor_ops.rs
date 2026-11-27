//! Timing of functor properties and basic constructions on large finite
//! categories. `cargo run --release -p caylex-fincat --example functor_ops
//! -- <prefix>` runs the cases whose name starts with `<prefix>`.
use caylex_fincat::{Copresheaf, FinFunctor, FinTransformation, ValidatedFinCat};
use std::sync::Arc;
use std::time::Instant;

fn time<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64())
}

/// `k` disjoint copies of the walking arrow `0 → 1`: `2k` objects, `3k`
/// morphisms (built without the `n²` index of `preorder`).
fn arrows(k: usize) -> ValidatedFinCat {
    let (mut dom, mut cod, mut identity) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..k as u32 {
        let (a, b) = (2 * i, 2 * i + 1);
        identity.push(dom.len() as u32);
        dom.push(a);
        cod.push(a);
        identity.push(dom.len() as u32);
        dom.push(b);
        cod.push(b);
        dom.push(a);
        cod.push(b);
    }
    let (d, c) = (dom.clone(), cod.clone());
    ValidatedFinCat::from_fn(2 * k, dom, cod, identity, |f, g| {
        // Composable pairs only; one factor is an identity, so the
        // composite is the other factor.
        (c[f as usize] == d[g as usize]).then_some(if d[f as usize] == c[f as usize] {
            g
        } else {
            f
        })
    })
    .unwrap()
}

fn symmetric_table(n: usize) -> Vec<Vec<u32>> {
    let mut elements: Vec<Vec<u32>> = vec![(0..n as u32).collect()];
    let mut seen = std::collections::HashSet::new();
    seen.insert(elements[0].clone());
    let mut cycle: Vec<u32> = (1..n as u32).collect();
    cycle.push(0);
    let mut swap: Vec<u32> = (0..n as u32).collect();
    swap.swap(0, 1);
    let mut i = 0;
    while i < elements.len() {
        for g in [&cycle, &swap] {
            let p: Vec<u32> = (0..n).map(|x| g[elements[i][x] as usize]).collect();
            if seen.insert(p.clone()) {
                elements.push(p);
            }
        }
        i += 1;
    }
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
                .map(|b| index[&(0..n).map(|x| b[a[x] as usize]).collect::<Vec<u32>>()])
                .collect()
        })
        .collect()
}

fn properties(name: &str, f: &FinFunctor) {
    let (faithful, t1) = time(|| f.is_faithful());
    let (full, t2) = time(|| f.is_full());
    let (ess, t3) = time(|| f.is_essentially_surjective().unwrap());
    let (eq, t4) = time(|| f.is_equivalence().unwrap());
    let (iso, t5) = time(|| f.is_isomorphism());
    println!(
        "| {name} | {}/{} → {}/{} | faithful {faithful} {t1:.4} | full {full} {t2:.4} | ess {ess} {t3:.4} | equiv {eq} {t4:.4} | iso {iso} {t5:.5} |",
        f.source().object_count(),
        f.source().morphism_count(),
        f.target().object_count(),
        f.target().morphism_count(),
    );
}

fn main() {
    let filter = std::env::args().nth(1).unwrap_or_default();
    let run = |name: &str| name.starts_with(&filter);
    println!("times in seconds; objects/morphisms of source → target");
    for n in [200usize, 400] {
        let name = format!("chain{n}");
        if run(&name) {
            let (c, tb) = time(|| Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap()));
            let id = FinFunctor::identity(Arc::clone(&c));
            let (_, tn) = time(|| {
                FinFunctor::new(
                    Arc::clone(&c),
                    Arc::clone(&c),
                    id.object_map().to_vec(),
                    id.morphism_map().to_vec(),
                )
                .unwrap()
            });
            let (_, ts) = time(|| c.skeleton().unwrap());
            println!("| {name} build {tb:.4} | new {tn:.4} | skeleton {ts:.4} |");
            properties(&name, &id);
        }
    }
    for n in [60usize, 120] {
        let name = format!("codiscrete{n}");
        if run(&name) {
            let (c, tb) = time(|| Arc::new(ValidatedFinCat::preorder(n, |_, _| true).unwrap()));
            let point = Arc::new(ValidatedFinCat::preorder(1, |_, _| true).unwrap());
            // The inclusion of a point: an equivalence, not an isomorphism.
            let inclusion = FinFunctor::new(
                Arc::clone(&point),
                Arc::clone(&c),
                vec![0],
                vec![c.identity(0)],
            )
            .unwrap();
            let (_, ts) = time(|| c.skeleton().unwrap());
            println!("| {name} build {tb:.4} | skeleton {ts:.4} |");
            properties(&format!("point → {name}"), &inclusion);
            properties(&format!("id {name}"), &FinFunctor::identity(Arc::clone(&c)));
            let x = Copresheaf::representable(Arc::clone(&c), 0);
            let (homs, th) = time(|| x.homomorphisms(&x, 1 << 20).unwrap().len());
            let (el, te) = time(|| x.elements().unwrap().objects.len());
            let (col, tc) = time(|| x.colimit().size);
            let (lim, tl) = time(|| x.limit(1 << 20).unwrap().len());
            let ((pi, _), tp) = time(|| {
                x.pullback(&inclusion)
                    .unwrap()
                    .right_kan(&inclusion, 1 << 20)
                    .unwrap()
            });
            println!(
                "| {name} C(0,-): homs {homs} {th:.4} | elements {el} {te:.4} | colimit {col} {tc:.4} | limit {lim} {tl:.4} | Π along point {} {tp:.4} |",
                pi.sizes().iter().sum::<usize>()
            );
        }
    }
    if run("BS6") {
        let table = symmetric_table(6);
        let (c, tb) = time(|| Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap()));
        // The sign homomorphism S6 → C2 (parity of the permutation word).
        let c2 = Arc::new(ValidatedFinCat::monoid(&[vec![0, 1], vec![1, 0]], 0).unwrap());
        let generators = c.generating_set().to_vec();
        // The sign: the first nontrivial assignment of the generators to
        // C2 that extends to a functor (S6 has exactly one onto C2).
        let mut best = None;
        for bits in 0..(1u32 << generators.len()) {
            let images: Vec<u32> = (0..generators.len()).map(|i| (bits >> i) & 1).collect();
            if let Ok(f) = FinFunctor::extend(
                Arc::clone(&c),
                Arc::clone(&c2),
                vec![0],
                &generators,
                &images,
            ) {
                if images.contains(&1) {
                    best = Some(f);
                    break;
                }
            }
        }
        let (sign, te) = time(|| best.unwrap());
        println!("| BS6 build {tb:.4} | extend search {te:.4} |");
        properties("sign BS6 → BC2", &sign);
        properties("id BS6", &FinFunctor::identity(Arc::clone(&c)));
        let id = FinFunctor::identity(Arc::clone(&c));
        let (alpha, tt) =
            time(|| FinTransformation::new(id.clone(), id.clone(), vec![c.identity(0)]).unwrap());
        let (_, th) = time(|| alpha.horizontal(&alpha).unwrap());
        println!("| BS6 transformation new {tt:.5} | horizontal {th:.5} |");
    }
    for k in [10_000usize, 50_000] {
        let name = format!("arrows{k}");
        if run(&name) {
            let (c, tb) = time(|| Arc::new(arrows(k)));
            let (_, ts) = time(|| c.skeleton().unwrap());
            println!("| {name} build {tb:.4} | skeleton {ts:.4} |");
            properties(&name, &FinFunctor::identity(Arc::clone(&c)));
        }
    }
}
