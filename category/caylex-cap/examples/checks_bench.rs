//! Timing of the definition-based checks of `caylex_cap::check`: the
//! category and preadditive axioms of matrices over `F_p` and of finite
//! sets, the functor axioms and naturality of the functors and natural
//! transformations of `caylex_cap::functor::instances`, whether they
//! preserve the eight shapes of limits and colimits, the universal
//! properties of direct sums, kernels, cokernels and the derived limits of
//! matrices; and the derivations of `caylex_cap::additive::derived`
//! (exactness, homology, images) on matrices over `F_3`.
//!
//! `cargo run --release -p caylex-cap --example checks_bench [-- SECONDS]`
//!
//! Each row is a check, its answer (`ok`, `true`, `false` or the error) and
//! its time in microseconds: the mean of enough runs to fill `SECONDS`
//! (default 0.1) when one run is shorter. The inputs are fixed, so two
//! builds can be compared row for row, and their answers must agree.
use caylex_cap::additive::derived;
use caylex_cap::functor::instances::{
    Evaluation, EvaluationAlong, ExponentialWith, Linearization, LinearizationCounit,
    LinearizationUnit, ProductWith, Representable, RepresentableTransformation, Restriction,
    UnderlyingSet,
};
use caylex_cap::{
    CSet, Category, Composite, Copresheaves, FinMap, FinSets, FiniteCategory, FiniteHomSets,
    Functor, HasCoequalizers, HasCokernels, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IdentityFunctor, Matrix,
    MatrixCategory, Opposite, OppositeFunctor, Result, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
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

fn truth(r: Result<bool>) -> String {
    r.map_or_else(|e| format!("error: {e}"), |b| b.to_string())
}

fn mat(p: u32) -> MatrixCategory {
    MatrixCategory::new(p).unwrap()
}

fn map(source: usize, range: usize, images: Vec<u32>) -> FinMap {
    FinMap::new(source, range, images).unwrap()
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

/// A loop, an edge, two parallel edges, a path of length 2, two vertices.
fn some_graphs(category: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    vec![
        graph(category, 1, vec![0], vec![0]),
        graph(category, 2, vec![0], vec![1]),
        graph(category, 2, vec![0, 0], vec![1, 1]),
        graph(category, 3, vec![0, 1], vec![1, 2]),
        graph(category, 2, vec![], vec![]),
    ]
}

/// The functor from the arrow `0 → 1` to graphs picking `s: E → V`.
fn source_map(arrow: &Arc<ValidatedFinCat>, graphs: &Arc<ValidatedFinCat>) -> FinFunctor {
    let morphisms = (0..arrow.morphism_count() as u32)
        .map(|f| {
            if arrow.is_identity(f) {
                arrow.dom(f)
            } else {
                2
            }
        })
        .collect();
    FinFunctor::new(Arc::clone(arrow), Arc::clone(graphs), vec![0, 1], morphisms).unwrap()
}

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

/// Objects, a parallel pair, a cospan and a span.
struct Shapes<C: Category> {
    objects: Vec<C::Object>,
    parallel: Vec<C::Morphism>,
    cospan: Vec<C::Morphism>,
    span: Vec<C::Morphism>,
}

fn set_shapes() -> Shapes<FinSets> {
    Shapes {
        objects: vec![2, 2],
        parallel: vec![map(2, 2, vec![0, 1]), map(2, 2, vec![1, 0])],
        cospan: vec![map(2, 1, vec![0, 0]), map(2, 1, vec![0, 0])],
        span: vec![map(1, 2, vec![0]), map(1, 3, vec![2])],
    }
}

fn matrix_shapes(m: &MatrixCategory) -> Shapes<MatrixCategory> {
    Shapes {
        objects: vec![1, 1],
        parallel: vec![
            m.matrix(1, 2, vec![1, 0]).unwrap(),
            m.matrix(1, 2, vec![0, 1]).unwrap(),
        ],
        cospan: vec![
            m.matrix(2, 1, vec![1, 0]).unwrap(),
            m.matrix(2, 1, vec![0, 1]).unwrap(),
        ],
        span: vec![
            m.matrix(1, 2, vec![1, 0]).unwrap(),
            m.matrix(1, 1, vec![0]).unwrap(),
        ],
    }
}

/// The eight preservation checks of `functor`, one row each.
fn preservation<F: Functor>(
    b: &Bench,
    name: &str,
    functor: &F,
    shapes: &Shapes<F::Source>,
    tests: &[<F::Range as Category>::Object],
) where
    F::Source: HasTerminalObject
        + HasDirectProducts
        + HasEqualizers
        + HasFiberProducts
        + HasInitialObject
        + HasCoproducts
        + HasCoequalizers
        + HasPushouts
        + Clone,
    F::Range: FiniteHomSets + Clone,
{
    let g = "preserves";
    b.row(g, &format!("{name} terminal"), || {
        truth(check::preserves_terminal_object(functor, tests, LIMIT))
    });
    b.row(g, &format!("{name} product"), || {
        truth(check::preserves_direct_product(
            functor,
            &shapes.objects,
            tests,
            LIMIT,
        ))
    });
    b.row(g, &format!("{name} equalizer"), || {
        truth(check::preserves_equalizer(
            functor,
            &shapes.parallel,
            tests,
            LIMIT,
        ))
    });
    b.row(g, &format!("{name} fiber product"), || {
        truth(check::preserves_fiber_product(
            functor,
            &shapes.cospan,
            tests,
            LIMIT,
        ))
    });
    b.row(g, &format!("{name} initial"), || {
        truth(check::preserves_initial_object(functor, tests, LIMIT))
    });
    b.row(g, &format!("{name} coproduct"), || {
        truth(check::preserves_coproduct(
            functor,
            &shapes.objects,
            tests,
            LIMIT,
        ))
    });
    b.row(g, &format!("{name} coequalizer"), || {
        truth(check::preserves_coequalizer(
            functor,
            &shapes.parallel,
            tests,
            LIMIT,
        ))
    });
    b.row(g, &format!("{name} pushout"), || {
        truth(check::preserves_pushout(
            functor,
            &shapes.span,
            tests,
            LIMIT,
        ))
    });
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % u64::from(n.max(1))) as u32
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic();
        let entries = (0..rows * cols).map(|_| self.below(p)).collect();
        c.matrix(rows, cols, entries).unwrap()
    }
    /// A matrix of rank at most `rank`: a product through `F_p^rank`.
    fn low_rank(&mut self, c: &MatrixCategory, rows: usize, cols: usize, rank: usize) -> Matrix {
        let a = self.matrix(c, rows, rank);
        let b = self.matrix(c, rank, cols);
        c.pre_compose(&a, &b).unwrap()
    }
}

fn main() {
    let fill: f64 = std::env::args()
        .nth(1)
        .map_or(0.1, |s| s.parse().expect("the time to fill, in seconds"));
    let b = Bench { fill };
    println!("| group | case | answer | µs |");
    println!("|---|---|---|---|");

    // The category and preadditive axioms.
    for (p, objects) in [(2, vec![0, 1, 2]), (3, vec![0, 1, 2]), (5, vec![0, 1])] {
        let c = mat(p);
        let case = format!("F_{p} {objects:?}");
        b.row("category axioms", &case, || {
            unit(check::category_axioms(&c, &objects, LIMIT))
        });
        b.row("preadditive axioms", &case, || {
            unit(check::preadditive_axioms(&c, &objects, LIMIT))
        });
    }
    b.row("preadditive axioms", "F_2^op [0, 1, 2]", || {
        unit(check::preadditive_axioms(
            &Opposite(mat(2)),
            &[0, 1, 2],
            LIMIT,
        ))
    });
    b.row("category axioms", "FinSets [0, 1, 2, 3]", || {
        unit(check::category_axioms(&FinSets, &[0, 1, 2, 3], LIMIT))
    });
    b.row("category axioms", "FinSets^op [0, 1, 2, 3]", || {
        unit(check::category_axioms(
            &Opposite(FinSets),
            &[0, 1, 2, 3],
            LIMIT,
        ))
    });
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    let x = some_graphs(&g);
    b.row("category axioms", "graphs (5)", || {
        unit(check::category_axioms(&csets, &x, LIMIT))
    });

    // The functor axioms.
    let sets = [0, 1, 2, 3];
    let fa = "functor axioms";
    for at in [0, 1] {
        let ev = Evaluation::new(csets.clone(), at).unwrap();
        b.row(fa, &format!("Evaluation at {at}, graphs"), || {
            unit(check::functor_axioms(&ev, &x, LIMIT))
        });
    }
    let restriction = Restriction::new(source_map(&chain(2), &g));
    b.row(fa, "Restriction, graphs", || {
        unit(check::functor_axioms(&restriction, &x, LIMIT))
    });
    b.row(fa, "Identity FinSets [0..3]", || {
        unit(check::functor_axioms(
            &IdentityFunctor(FinSets),
            &sets,
            LIMIT,
        ))
    });
    for a in [1, 2] {
        let hom = Representable::new(FinSets, a, LIMIT);
        b.row(fa, &format!("Hom({a}, −) FinSets [0..3]"), || {
            unit(check::functor_axioms(&hom, &sets, LIMIT))
        });
    }
    b.row(fa, "− × 2 FinSets [0..3]", || {
        unit(check::functor_axioms(
            &ProductWith::new(FinSets, 2),
            &sets,
            LIMIT,
        ))
    });
    b.row(fa, "(−)^2 FinSets [0, 1, 2]", || {
        unit(check::functor_axioms(
            &ExponentialWith::new(FinSets, 2),
            &[0, 1, 2],
            LIMIT,
        ))
    });
    for p in [2, 3] {
        let m = mat(p);
        b.row(fa, &format!("L F_{p} [0..3]"), || {
            unit(check::functor_axioms(&Linearization::new(m), &sets, LIMIT))
        });
        b.row(fa, &format!("U F_{p} [0, 1, 2]"), || {
            unit(check::functor_axioms(
                &UnderlyingSet::new(m),
                &[0, 1, 2],
                LIMIT,
            ))
        });
        b.row(fa, &format!("Hom(1, −) F_{p} [0, 1, 2]"), || {
            unit(check::functor_axioms(
                &Representable::new(m, 1, LIMIT),
                &[0, 1, 2],
                LIMIT,
            ))
        });
        let free_set = Composite::new(Linearization::new(m), UnderlyingSet::new(m)).unwrap();
        b.row(fa, &format!("L ; U F_{p} [0, 1, 2]"), || {
            unit(check::functor_axioms(&free_set, &[0, 1, 2], LIMIT))
        });
        let op = OppositeFunctor::new(Linearization::new(m));
        b.row(fa, &format!("L^op F_{p} [0..3]"), || {
            unit(check::functor_axioms(&op, &sets, LIMIT))
        });
    }
    let finite = FiniteCategory::new(chain(3));
    let objects: Vec<u32> = (0..3).collect();
    b.row(fa, "Hom(0, −) chain 3", || {
        unit(check::functor_axioms(
            &Representable::new(finite.clone(), 0, LIMIT),
            &objects,
            LIMIT,
        ))
    });

    // Naturality.
    let na = "naturality";
    for f in [2, 3] {
        let along = EvaluationAlong::new(csets.clone(), f).unwrap();
        b.row(na, &format!("X({f}), graphs"), || {
            unit(check::naturality(&along, &x, LIMIT))
        });
    }
    let h = map(1, 2, vec![1]);
    let yoneda = RepresentableTransformation::new(FinSets, h, LIMIT);
    b.row(na, "Hom(h, −) FinSets [0..3]", || {
        unit(check::naturality(&yoneda, &sets, LIMIT))
    });
    for p in [2, 3] {
        let m = mat(p);
        let unit_eta = LinearizationUnit::new(m);
        b.row(na, &format!("unit F_{p} [0..3]"), || {
            unit(check::naturality(&unit_eta, &sets, LIMIT))
        });
        let counit = LinearizationCounit::new(m);
        b.row(na, &format!("counit F_{p} [0, 1, 2]"), || {
            unit(check::naturality(&counit, &[0, 1, 2], LIMIT))
        });
    }

    // Preservation of limits and colimits.
    let shapes = set_shapes();
    preservation(
        &b,
        "Hom(2, −)",
        &Representable::new(FinSets, 2, LIMIT),
        &shapes,
        &[0, 1, 2],
    );
    preservation(
        &b,
        "− × 2",
        &ProductWith::new(FinSets, 2),
        &shapes,
        &[0, 1, 2],
    );
    preservation(
        &b,
        "(−)^2",
        &ExponentialWith::new(FinSets, 2),
        &shapes,
        &[0, 1, 2],
    );
    for p in [2, 3] {
        let m = mat(p);
        preservation(
            &b,
            &format!("L F_{p}"),
            &Linearization::new(m),
            &shapes,
            &[0, 1],
        );
        preservation(
            &b,
            &format!("U F_{p}"),
            &UnderlyingSet::new(m),
            &matrix_shapes(&m),
            &[0, 1, 2],
        );
    }
    preservation(
        &b,
        "Hom(1, −) F_2",
        &Representable::new(mat(2), 1, LIMIT),
        &matrix_shapes(&mat(2)),
        &[0, 1, 2],
    );
    let ev = Evaluation::new(csets.clone(), 1).unwrap();
    let graph_shapes = Shapes {
        objects: vec![x[1].clone(), x[2].clone()],
        parallel: csets.morphisms(&x[1], &x[2], LIMIT).unwrap(),
        cospan: csets.morphisms(&x[1], &x[2], LIMIT).unwrap(),
        span: {
            let span = csets.morphisms(&x[4], &x[1], LIMIT).unwrap();
            vec![span[1].clone(), span[2].clone()]
        },
    };
    preservation(&b, "Evaluation at V", &ev, &graph_shapes, &[0, 1, 2]);

    // Universal properties of matrix constructions.
    let mut rng = Rng(7);
    for (p, tests) in [(2, vec![0, 1, 2]), (3, vec![0, 1])] {
        let c = mat(p);
        let u = "universal";
        for summands in [vec![1, 1], vec![2, 1]] {
            b.row(u, &format!("F_{p} direct sum {summands:?}"), || {
                unit(check::direct_sum(&c, &summands, &tests, LIMIT))
            });
            b.row(u, &format!("F_{p} product {summands:?}"), || {
                unit(check::direct_product(&c, &summands, &tests, LIMIT))
            });
        }
        let f = rng.matrix(&c, 2, 2);
        let g = rng.matrix(&c, 2, 2);
        b.row(u, &format!("F_{p} kernel 2 × 2"), || {
            unit(check::kernel(&c, &f, &tests, LIMIT))
        });
        b.row(u, &format!("F_{p} cokernel 2 × 2"), || {
            unit(check::cokernel(&c, &f, &tests, LIMIT))
        });
        let pair = [f.clone(), g.clone()];
        b.row(u, &format!("F_{p} equalizer 2 × 2"), || {
            unit(check::equalizer(&c, &pair, &tests, LIMIT))
        });
        b.row(u, &format!("F_{p} coequalizer 2 × 2"), || {
            unit(check::coequalizer(&c, &pair, &tests, LIMIT))
        });
        let cospan = [f.clone(), rng.matrix(&c, 1, 2)];
        b.row(u, &format!("F_{p} fiber product 2, 1 → 2"), || {
            unit(check::fiber_product(&c, &cospan, &tests, LIMIT))
        });
        let span = [f, rng.matrix(&c, 2, 1)];
        b.row(u, &format!("F_{p} pushout 2 ← 2 → 1"), || {
            unit(check::pushout(&c, &span, &tests, LIMIT))
        });
    }
    let u = "universal";
    b.row(u, "FinSets product [2, 2], tests 0..4", || {
        unit(check::direct_product(
            &FinSets,
            &[2, 2],
            &[0, 1, 2, 3],
            LIMIT,
        ))
    });
    let cospan = [map(3, 2, vec![0, 1, 1]), map(2, 2, vec![1, 1])];
    b.row(u, "FinSets fiber product 3 → 2 ← 2, tests 0..4", || {
        unit(check::fiber_product(
            &FinSets,
            &cospan,
            &[0, 1, 2, 3],
            LIMIT,
        ))
    });
    let span = [map(2, 3, vec![0, 2]), map(2, 2, vec![1, 1])];
    b.row(u, "FinSets pushout 3 ← 2 → 2, tests 0..4", || {
        unit(check::pushout(&FinSets, &span, &[0, 1, 2, 3], LIMIT))
    });
    let pair = [map(3, 3, vec![0, 1, 2]), map(3, 3, vec![0, 2, 1])];
    b.row(u, "FinSets equalizer 3 ⇉ 3, tests 0..4", || {
        unit(check::equalizer(&FinSets, &pair, &[0, 1, 2, 3], LIMIT))
    });
    b.row(u, "FinSets coequalizer 3 ⇉ 3, tests 0..4", || {
        unit(check::coequalizer(&FinSets, &pair, &[0, 1, 2, 3], LIMIT))
    });

    // The derivations of `additive::derived` on matrices over `F_3`: `α:
    // n → n` of rank `n/2`, `β = q ; γ` through its cokernel projection.
    let c = mat(3);
    for n in [8, 120] {
        let alpha = rng.low_rank(&c, n, n, n / 2);
        let q = c.cokernel(&alpha).unwrap();
        let gamma = rng.matrix(&c, q.vertex, n);
        let beta = c.pre_compose(&q.legs[0], &gamma).unwrap();
        let d = "derived";
        b.row(d, &format!("F_3 is_exact {n} × {n}"), || {
            truth(derived::is_exact(&c, &alpha, &beta))
        });
        b.row(d, &format!("F_3 homology {n} × {n}"), || {
            derived::homology(&c, &alpha, &beta)
                .map_or_else(|e| e.to_string(), |h| h.cokernel.vertex.to_string())
        });
        b.row(d, &format!("F_3 image {n} × {n}"), || {
            derived::image(&c, &alpha).map_or_else(|e| e.to_string(), |i| i.image.to_string())
        });
    }
}
