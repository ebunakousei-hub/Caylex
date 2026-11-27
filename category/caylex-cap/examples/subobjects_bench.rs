//! Timing of the subobjects of `caylex_cap::subobjects` (the subobject
//! classifier of `C`-sets by cosieves: `Ω`, `true`, classifying morphisms
//! and the subobjects of morphisms to `Ω`; meets, joins and implications of
//! sub-`C`-sets) and of the checks of round 3 in `caylex_cap::check`
//! (homomorphism structures, monoidal, braided and closed axioms,
//! subobject classifiers and lattices, limits and colimits of diagrams).
//!
//! `cargo run --release -p caylex-cap --example subobjects_bench [-- SECONDS]`
//!
//! Each row is an operation, its answer (a size, `ok`, or the error) and
//! its time in microseconds: the mean of enough runs to fill `SECONDS`
//! (default 0.2) when one run is shorter. The inputs are fixed, so two
//! builds can be compared row for row, and their answers must agree.
use caylex_cap::{
    ByListing, CSet, CartesianMonoidal, Category, CocartesianMonoidal, Copresheaves, Diagram,
    FinMap, FinSets, FiniteCategory, FiniteHomSets, HasSubobjectClassifier, HasSubobjectLattice,
    MatrixCategory, NaturalMap, Result, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

const LIMIT: usize = 1 << 16;

/// The mean time of one run of `f`, over enough runs to fill `fill`
/// seconds when one run is shorter.
fn measure<T>(fill: f64, mut f: impl FnMut() -> T) -> (T, f64) {
    let start = Instant::now();
    let mut out = black_box(f());
    let once = start.elapsed().as_secs_f64();
    if once >= fill {
        return (out, once);
    }
    let runs = ((fill / once.max(1e-9)) as usize).clamp(1, 1_000_000);
    let start = Instant::now();
    for _ in 0..runs {
        out = black_box(f());
    }
    (out, start.elapsed().as_secs_f64() / runs as f64)
}

/// Microseconds, to three significant digits.
fn micros(seconds: f64) -> String {
    match seconds * 1e6 {
        us if us < 10.0 => format!("{us:.2}"),
        us if us < 100.0 => format!("{us:.1}"),
        us => format!("{us:.0}"),
    }
}

struct Bench {
    fill: f64,
}

impl Bench {
    fn row(&self, group: &str, case: &str, f: impl FnMut() -> String) {
        let (answer, seconds) = measure(self.fill, f);
        println!("| {group} | {case} | {answer} | {} |", micros(seconds));
    }
}

fn unit(r: Result<()>) -> String {
    r.map_or_else(|e| format!("error: {e}"), |()| "ok".to_string())
}

fn sizes(r: Result<CSet>) -> String {
    r.map_or_else(|e| format!("error: {e}"), |x| format!("{:?}", x.sizes()))
}

fn source_sizes(csets: &Copresheaves, r: Result<NaturalMap>) -> String {
    r.map_or_else(
        |e| format!("error: {e}"),
        |m| format!("{:?}", csets.source(&m).sizes()),
    )
}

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

fn representable(category: &Arc<ValidatedFinCat>, c: u32) -> CSet {
    Arc::new(Copresheaf::representable(Arc::clone(category), c))
}

fn representables(category: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    (0..category.object_count() as u32)
        .map(|c| representable(category, c))
        .collect()
}

/// The Boolean lattice of the subsets of `0..k`, `a ≤ b` iff `a ⊆ b`.
fn boolean(k: u32) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(1 << k, |a, b| a & b == a).unwrap())
}

/// The full transformation monoid of `{0, 1, 2}`.
fn transformations() -> Arc<ValidatedFinCat> {
    let mut maps: Vec<[u32; 3]> = (0..27).map(|n| [n / 9, (n / 3) % 3, n % 3]).collect();
    let id = maps.iter().position(|m| *m == [0, 1, 2]).unwrap();
    maps.swap(0, id);
    let index = |m: [u32; 3]| maps.iter().position(|x| *x == m).unwrap() as u32;
    let table: Vec<Vec<u32>> = (0..27)
        .map(|f| {
            (0..27)
                .map(|g| index([0, 1, 2].map(|x| maps[g][maps[f][x as usize] as usize])))
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// Every subobject of `x`, as the subobjects of its morphisms to `Ω`.
fn all_subobjects(csets: &Copresheaves, x: &CSet) -> Vec<NaturalMap> {
    let omega = csets.subobject_classifier().unwrap();
    csets
        .morphisms(x, &omega, LIMIT)
        .unwrap()
        .iter()
        .map(|chi| csets.subobject(chi).unwrap())
        .collect()
}

fn main() {
    let fill: f64 = std::env::args()
        .nth(1)
        .map_or(0.2, |s| s.parse().expect("the time to fill, in seconds"));
    let b = Bench { fill };
    println!("| group | case | answer | µs |");
    println!("|---|---|---|---|");

    // `Ω` and `true`.
    let chain = |n: usize| Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap());
    let span = |legs: usize| {
        Arc::new(ValidatedFinCat::preorder(legs + 1, |a, b| a == b || a == 0).unwrap())
    };
    let categories = [
        ("graphs", graphs()),
        ("chain 5", chain(5)),
        ("chain 70", chain(70)),
        ("B_3", boolean(3)),
        ("B_4", boolean(4)),
        ("B_5", boolean(5)),
        ("span 12", span(12)),
        ("span 16", span(16)),
        ("T_3", transformations()),
    ];
    for (name, category) in &categories {
        let csets = Copresheaves::new(Arc::clone(category));
        let omega = csets.subobject_classifier().unwrap();
        let total: usize = omega.sizes().iter().sum();
        let case = format!("{name} ({total} cosieves)");
        b.row("Ω", &case, || {
            let omega = csets.subobject_classifier();
            omega.map_or_else(
                |e| e.to_string(),
                |x| x.sizes().iter().sum::<usize>().to_string(),
            )
        });
        b.row("true", &case, || {
            csets
                .truth_morphism()
                .map_or_else(|e| e.to_string(), |t| t.components().len().to_string())
        });
    }

    // Classifying morphisms and subobjects, one call each.
    let (g, b4, s12) = (graphs(), boolean(4), span(12));
    for (name, category, x) in [
        ("graphs, 2-cycle", &g, graph(&g, 2, vec![0, 1], vec![1, 0])),
        ("B_4, y(∅)", &b4, representable(&b4, 0)),
        ("span 12, y(apex)", &s12, representable(&s12, 0)),
    ] {
        let csets = Copresheaves::new(Arc::clone(category));
        let omega = csets.subobject_classifier().unwrap();
        let chis = csets.morphisms(&x, &omega, LIMIT).unwrap();
        let chi = &chis[chis.len() / 2];
        let m = csets.subobject(chi).unwrap();
        let case = format!("{name} ({} subobjects)", chis.len());
        b.row("classifying morphism", &case, || {
            sizes(csets.classifying_morphism(&m).map(|chi| csets.range(&chi)))
        });
        b.row("subobject of χ", &case, || {
            source_sizes(&csets, csets.subobject(chi))
        });
        let n = csets.subobject(&chis[chis.len() / 3]).unwrap();
        b.row("meet, join, implication", &case, || {
            let meet = csets.intersection_subobject(&m, &n);
            let join = csets.union_subobject(&m, &n);
            let implication = csets.implication_subobject(&m, &n);
            format!(
                "{} {} {}",
                source_sizes(&csets, meet),
                source_sizes(&csets, join),
                source_sizes(&csets, implication)
            )
        });
    }

    // Homomorphism structures.
    b.row("hom structure", "FinSets [0, 1, 2]", || {
        unit(check::homomorphism_structure(&FinSets, &[0, 1, 2], LIMIT))
    });
    for (p, objects) in [(2, vec![1, 2]), (3, vec![0, 1]), (2, vec![0, 1, 2])] {
        let m = MatrixCategory::new(p).unwrap();
        b.row("hom structure", &format!("F_{p} {objects:?}"), || {
            unit(check::homomorphism_structure(&m, &objects, LIMIT))
        });
    }
    let some = vec![
        graph(&g, 1, vec![0], vec![0]),
        graph(&g, 2, vec![0], vec![1]),
        graph(&g, 2, vec![0, 0], vec![1, 1]),
    ];
    let by_listing = ByListing::new(Copresheaves::new(Arc::clone(&g)), LIMIT);
    b.row("hom structure", "graphs by listing (3)", || {
        unit(check::homomorphism_structure(&by_listing, &some, LIMIT))
    });
    let chain3 = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap(),
    ));
    b.row("hom structure", "chain 3 by listing", || {
        unit(check::homomorphism_structure(
            &ByListing::new(chain3.clone(), LIMIT),
            &[0, 1, 2],
            LIMIT,
        ))
    });

    // Monoidal, braided and closed axioms.
    for (p, objects) in [(2, vec![0, 1, 2]), (3, vec![0, 1])] {
        let m = MatrixCategory::new(p).unwrap();
        let case = format!("F_{p} {objects:?}");
        b.row("monoidal", &format!("Kronecker {case}"), || {
            unit(check::monoidal_axioms(&m, &objects, LIMIT))
        });
        b.row("monoidal", &format!("cartesian {case}"), || {
            unit(check::monoidal_axioms(
                &CartesianMonoidal(m),
                &objects,
                LIMIT,
            ))
        });
    }
    b.row("monoidal", "cartesian FinSets [0, 1, 2]", || {
        unit(check::monoidal_axioms(
            &CartesianMonoidal(FinSets),
            &[0, 1, 2],
            LIMIT,
        ))
    });
    b.row("monoidal", "cocartesian FinSets [0, 1, 2]", || {
        unit(check::monoidal_axioms(
            &CocartesianMonoidal(FinSets),
            &[0, 1, 2],
            LIMIT,
        ))
    });
    let csets = Copresheaves::new(Arc::clone(&g));
    let two = vec![
        graph(&g, 1, vec![0], vec![0]),
        graph(&g, 2, vec![0], vec![1]),
    ];
    b.row("monoidal", "cartesian graphs (2)", || {
        unit(check::monoidal_axioms(
            &CartesianMonoidal(csets.clone()),
            &two,
            LIMIT,
        ))
    });
    b.row("monoidal", "cocartesian graphs (2)", || {
        unit(check::monoidal_axioms(
            &CocartesianMonoidal(csets.clone()),
            &two,
            LIMIT,
        ))
    });
    for p in [2, 3] {
        let m = MatrixCategory::new(p).unwrap();
        b.row("braided", &format!("Kronecker F_{p} [0, 1, 2]"), || {
            unit(check::braided_axioms(&m, &[0, 1, 2], true, LIMIT))
        });
        b.row("closed", &format!("Kronecker F_{p} [0, 1, 2]"), || {
            unit(check::closed_monoidal_axioms(&m, &[0, 1, 2], LIMIT))
        });
    }
    b.row("braided", "cartesian FinSets [0, 1, 2]", || {
        unit(check::braided_axioms(
            &CartesianMonoidal(FinSets),
            &[0, 1, 2],
            true,
            LIMIT,
        ))
    });
    b.row("braided", "cartesian graphs (2)", || {
        unit(check::braided_axioms(
            &CartesianMonoidal(csets.clone()),
            &two,
            true,
            LIMIT,
        ))
    });
    b.row("closed", "cartesian FinSets [0, 1, 2]", || {
        unit(check::closed_monoidal_axioms(
            &CartesianMonoidal(FinSets),
            &[0, 1, 2],
            LIMIT,
        ))
    });

    // Subobject classifiers and lattices.
    let objects = vec![
        graph(&g, 1, vec![0], vec![0]),
        graph(&g, 2, vec![0], vec![1]),
        graph(&g, 2, vec![], vec![]),
        graph(&g, 2, vec![0, 1], vec![1, 0]),
    ];
    b.row("classifier", "graphs (4)", || {
        unit(check::subobject_classifier(
            &csets,
            &objects,
            &representables(&g),
            LIMIT,
        ))
    });
    let b3 = boolean(3);
    let b3_sets = Copresheaves::new(Arc::clone(&b3));
    let b3_objects = vec![representable(&b3, 0), representable(&b3, 3)];
    b.row("classifier", "B_3, y(∅) and y({0, 1})", || {
        unit(check::subobject_classifier(
            &b3_sets,
            &b3_objects,
            &representables(&b3),
            LIMIT,
        ))
    });
    for n in [3, 4] {
        let subsets: Vec<FinMap> = FinSets
            .morphisms(&n, &2, LIMIT)
            .unwrap()
            .iter()
            .map(|chi| FinSets.subobject(chi).unwrap())
            .collect();
        b.row("lattice", &format!("subsets of {n}"), || {
            unit(check::subobject_lattice(&FinSets, &subsets, LIMIT))
        });
    }
    for (name, x) in [
        ("subgraphs of an edge", graph(&g, 2, vec![0], vec![1])),
        (
            "subgraphs of a 2-cycle",
            graph(&g, 2, vec![0, 1], vec![1, 0]),
        ),
        ("subgraphs of a path", graph(&g, 3, vec![0, 1], vec![1, 2])),
    ] {
        let subs = all_subobjects(&csets, &x);
        b.row("lattice", &format!("{name} ({})", subs.len()), || {
            unit(check::subobject_lattice(&csets, &subs, LIMIT))
        });
    }

    // Limits and colimits of diagrams (code unchanged: a reference).
    let diagram = Diagram::new(
        &FinSets,
        vec![3, 2, 2],
        vec![
            (0, FinMap::new(3, 2, vec![0, 0, 1]).unwrap(), 1),
            (0, FinMap::new(3, 2, vec![0, 1, 1]).unwrap(), 1),
            (2, FinMap::new(2, 2, vec![1, 0]).unwrap(), 1),
        ],
    )
    .unwrap();
    b.row("diagram", "limit, 3 objects, 3 edges", || {
        unit(check::limit_of_diagram(
            &FinSets,
            &diagram,
            &[0, 1, 2],
            LIMIT,
        ))
    });
    b.row("diagram", "colimit, 3 objects, 3 edges", || {
        unit(check::colimit_of_diagram(
            &FinSets,
            &diagram,
            &[0, 1, 2],
            LIMIT,
        ))
    });
}
