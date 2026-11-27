//! Timing of the monoidal structures and the category constructors: the
//! cartesian and cocartesian associators, unitors and braidings (of finite
//! sets, matrices and graphs), the Kronecker braiding, evaluation and both
//! directions of its tensor–hom adjunction, the cartesian adjunction of
//! finite sets, the monoidal and closed axioms as checked, and the slice
//! and product categories (hom-sets, products, equalizers, fiber products
//! and coproducts with their universal morphisms, the category axioms).
//!
//! `cargo run --release -p caylex-cap --example structures_bench [-- REPS]`
//!
//! Each row is the median of `REPS` runs (default 7), in microseconds, of a
//! batch of calls on fixed inputs (so two builds can be compared row for
//! row; the example uses only the public API of 334e07c, so it builds
//! against that version too).
use caylex_cap::{
    BraidedMonoidalCategory, CSet, CartesianMonoidal, Category, ClosedMonoidalCategory,
    CocartesianMonoidal, Copresheaves, FinMap, FinSets, FiniteHomSets, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiberProducts, Matrix, MatrixCategory, MonoidalCategory,
    ProductCategory, SliceCategory, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::hint::black_box;
use std::sync::Arc;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % u64::from(n.max(1))) as u32
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range as u32)).collect(),
        )
        .unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic();
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
}

struct Bench {
    reps: usize,
}
impl Bench {
    /// The median time of `batch` calls of `f`, in microseconds.
    fn run<T>(&self, name: &str, batch: usize, mut f: impl FnMut() -> T) {
        let mut times = Vec::with_capacity(self.reps);
        for _ in 0..self.reps {
            let start = Instant::now();
            for _ in 0..batch {
                black_box(f());
            }
            times.push(start.elapsed().as_secs_f64() * 1e6);
        }
        times.sort_by(f64::total_cmp);
        println!("| {name} | {batch} | {:.1} |", times[times.len() / 2]);
    }
}

/// The category of graphs (`E ⇉ V`).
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

fn graph(category: &Arc<ValidatedFinCat>, rng: &mut Rng, v: usize, e: usize) -> CSet {
    let s = (0..e).map(|_| rng.below(v as u32)).collect();
    let t = (0..e).map(|_| rng.below(v as u32)).collect();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

fn main() {
    let reps = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(7);
    let bench = Bench { reps };
    let mut rng = Rng(0x5eed);
    println!("| row | calls | µs |");
    println!("|---|---|---|");

    // Cartesian and cocartesian structures.
    let sets = CartesianMonoidal(FinSets);
    bench.run("cartesian α, FinSets 24 × 24 × 24", 20, || {
        sets.associator_left_to_right(&24, &24, &24).unwrap()
    });
    bench.run("cartesian α⁻¹, FinSets 24 × 24 × 24", 20, || {
        sets.associator_right_to_left(&24, &24, &24).unwrap()
    });
    bench.run("cartesian σ, FinSets 300 × 300", 20, || {
        sets.braiding(&300, &300).unwrap()
    });
    bench.run("cartesian σ, FinSets 300 × 299", 20, || {
        sets.braiding(&300, &299).unwrap()
    });
    bench.run("cartesian λ⁻¹ and ρ⁻¹, FinSets 10^5", 20, || {
        (
            sets.left_unitor_inverse(&100_000).unwrap(),
            sets.right_unitor_inverse(&100_000).unwrap(),
        )
    });
    bench.run("cartesian λ and ρ, FinSets 10^5", 20, || {
        (
            sets.left_unitor(&100_000).unwrap(),
            sets.right_unitor(&100_000).unwrap(),
        )
    });
    let sums = CocartesianMonoidal(FinSets);
    bench.run("cocartesian λ⁻¹ and ρ⁻¹, FinSets 10^5", 20, || {
        (
            sums.left_unitor_inverse(&100_000).unwrap(),
            sums.right_unitor_inverse(&100_000).unwrap(),
        )
    });
    bench.run("cocartesian α and α⁻¹, FinSets 10^5 each", 20, || {
        (
            sums.associator_left_to_right(&100_000, &100_000, &100_000)
                .unwrap(),
            sums.associator_right_to_left(&100_000, &100_000, &100_000)
                .unwrap(),
        )
    });
    let m3 = MatrixCategory::new(3).unwrap();
    let biproducts = CartesianMonoidal(m3);
    bench.run("cartesian α, Mat_3 60 + 60 + 60", 20, || {
        biproducts.associator_left_to_right(&60, &60, &60).unwrap()
    });
    let g = graphs();
    let csets = CartesianMonoidal(Copresheaves::new(Arc::clone(&g)));
    let (x, y, z) = (
        graph(&g, &mut rng, 6, 9),
        graph(&g, &mut rng, 5, 8),
        graph(&g, &mut rng, 4, 7),
    );
    bench.run("cartesian α, graphs (6, 9) × (5, 8) × (4, 7)", 5, || {
        csets.associator_left_to_right(&x, &y, &z).unwrap()
    });

    // The Kronecker structure.
    for p in [2, 3] {
        let m = MatrixCategory::new(p).unwrap();
        bench.run(&format!("Kronecker σ, F_{p}, 32 ⊗ 32"), 5, || {
            m.braiding(&32, &32).unwrap()
        });
        bench.run(&format!("Kronecker σ, F_{p}, 1 ⊗ 1024"), 5, || {
            m.braiding(&1, &1024).unwrap()
        });
        bench.run(&format!("Kronecker ev, F_{p}, [32, 32] ⊗ 32"), 5, || {
            m.closed_monoidal_evaluation(&32, &32).unwrap()
        });
        let f = rng.matrix(&m, 64 * 32, 32);
        bench.run(
            &format!("Kronecker λ, F_{p}, 64 ⊗ 32 → 32"),
            20,
            || {
                m.tensor_product_to_internal_hom_adjunction(&64, &32, &32, &f)
                    .unwrap()
            },
        );
        let g = rng.matrix(&m, 16, 16 * 16);
        bench.run(
            &format!("Kronecker λ⁻¹, F_{p}, 16 → [16, 16]"),
            5,
            || {
                m.internal_hom_to_tensor_product_adjunction(&16, &16, &g)
                    .unwrap()
            },
        );
    }
    let code = rng.map(100, 20usize.pow(4));
    bench.run("cartesian λ⁻¹, FinSets 100 → 20^4", 20, || {
        sets.internal_hom_to_tensor_product_adjunction(&4, &20, &code)
            .unwrap()
    });
    bench.run("monoidal axioms, FinSets × on 0..=2", 1, || {
        check::monoidal_axioms(&sets, &[0, 1, 2], 1 << 16).unwrap()
    });
    bench.run("braided axioms, FinSets + on 0..=3", 1, || {
        check::braided_axioms(&sums, &[0, 1, 2, 3], true, 1 << 16).unwrap()
    });
    bench.run("closed axioms, Kronecker F_3 on 0..=2", 1, || {
        check::closed_monoidal_axioms(&m3, &[0, 1, 2], 1 << 16).unwrap()
    });
    bench.run("closed axioms, FinSets × on 0..=2", 1, || {
        check::closed_monoidal_axioms(&sets, &[0, 1, 2], 1 << 16).unwrap()
    });

    // Slices.
    let slice = SliceCategory::new(FinSets, 2);
    let (a, b) = (rng.map(6, 2), rng.map(6, 2));
    let (one_a, one_b) = (
        FinMap::new(6, 2, vec![0; 6]).unwrap(),
        FinMap::new(6, 2, vec![0; 6]).unwrap(),
    );
    bench.run("slice hom-set, FinSets/2, 6 → 6, fibres mixed", 5, || {
        slice.morphisms(&a, &b, 1 << 20).unwrap()
    });
    bench.run("slice hom-set, FinSets/2, 6 → 6, one fibre", 5, || {
        slice.morphisms(&one_a, &one_b, 1 << 20).unwrap()
    });
    let over_four = SliceCategory::new(FinSets, 4);
    let factors = [rng.map(60, 4), rng.map(60, 4), rng.map(60, 4)];
    let product = over_four.direct_product(&factors).unwrap();
    let test = rng.map(50, 4);
    let tau: Vec<_> = factors
        .iter()
        .map(|f| {
            let m = FinMap::new(
                50,
                60,
                test.images()
                    .iter()
                    .map(|&y| f.images().iter().position(|&z| z == y).unwrap() as u32)
                    .collect(),
            )
            .unwrap();
            over_four.morphism(&test, &m, f).unwrap()
        })
        .collect();
    bench.run("slice product, FinSets/4, 60^3", 20, || {
        over_four.direct_product(&factors).unwrap()
    });
    bench.run(
        "slice product universal, FinSets/4, 50 → 60^3",
        200,
        || {
            over_four
                .universal_morphism_into_direct_product(&product, &test, &tau)
                .unwrap()
        },
    );
    let cospan = [tau[0].clone(), product.legs[0].clone()];
    bench.run(
        "slice fiber product, FinSets/4, 50 → 60 ← 60^3",
        20,
        || over_four.fiber_product(&cospan).unwrap(),
    );
    let pair = slice.morphisms(&a, &b, 1 << 20).unwrap();
    bench.run("slice equalizer, FinSets/2, 6 → 6", 200, || {
        slice.equalizer(&pair[..2]).unwrap()
    });
    let equalizer = slice.equalizer(&pair[..2]).unwrap();
    let into = slice.identity_morphism(&equalizer.vertex);
    let e = equalizer.legs[0].clone();
    let through = slice.pre_compose(&into, &e).unwrap();
    bench.run("slice equalizer universal, FinSets/2", 200, || {
        slice
            .universal_morphism_into_equalizer(&pair[..2], &equalizer, &through)
            .unwrap()
    });
    bench.run("slice coproduct, FinSets/4, 60 + 60 + 60", 200, || {
        over_four.coproduct(&factors).unwrap()
    });
    let small: Vec<FinMap> = (0..3)
        .flat_map(|n| FinSets.morphisms(&n, &2, 1 << 16).unwrap())
        .collect();
    bench.run("category axioms, FinSets/2 on 7 objects", 1, || {
        check::category_axioms(&slice, &small, 1 << 16).unwrap()
    });
    bench.run("product, FinSets/2 checked on 7 objects", 1, || {
        check::direct_product(&slice, &small[3..5], &small, 1 << 16).unwrap()
    });

    // The product category.
    let m2 = MatrixCategory::new(2).unwrap();
    let pc = ProductCategory(FinSets, m2);
    bench.run("product category hom-set, (6, 2) → (3, 2)", 5, || {
        pc.morphisms(&(6, 2), &(3, 2), 1 << 20).unwrap()
    });
    bench.run("category axioms, FinSets × Mat_2 on 4 objects", 1, || {
        check::category_axioms(&pc, &[(0, 0), (1, 1), (2, 1), (1, 2)], 1 << 16).unwrap()
    });
}
