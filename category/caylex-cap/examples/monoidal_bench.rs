//! Times of the round-4 monoidal layer (fusion categories, cyclotomic
//! fields, `FinRel`), for comparing two versions of the crate: the program
//! uses the public API only, so the same file builds against an older
//! checkout. Each row prints the median of five runs (release):
//! `cargo run --release -p caylex-cap --example monoidal_bench [filter]`,
//! where the optional `filter` keeps the rows whose label contains it.
use caylex_cap::fusion::examples;
use caylex_cap::{
    Category, Cyclotomic, CyclotomicNumber, DenseMatrix, Field, FinRel, FiniteHomSets,
    FusionCategory, FusionMorphism, MonoidalCategory, PrimeField, RigidMonoidalCategory, check,
    duality,
};
use std::hint::black_box;
use std::time::Instant;

struct Bench {
    filter: Option<String>,
}

impl Bench {
    fn row<T>(&self, label: &str, mut f: impl FnMut() -> T) {
        if let Some(filter) = &self.filter
            && !label.contains(filter.as_str())
        {
            return;
        }
        let mut times = Vec::new();
        for _ in 0..5 {
            let start = Instant::now();
            black_box(f());
            times.push(start.elapsed().as_secs_f64());
        }
        times.sort_by(f64::total_cmp);
        println!("{label:<64}\t{:.4}", times[2] * 1e3);
    }
}

/// A deterministic sequence of small integers.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self, m: i64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % (2 * m as u64 + 1)) as i64 - m
    }
}

fn random(k: &Cyclotomic, rng: &mut Lcg, size: i64) -> CyclotomicNumber {
    let coefficients: Vec<i64> = (0..k.order()).map(|_| rng.next(size)).collect();
    let den = rng.next(4).unsigned_abs() as i64 + 1;
    k.from_powers(&coefficients, den).unwrap()
}

/// An endomorphism of `x` with small random entries (a quarter of them
/// nonzero).
fn random_endomorphism(
    c: &FusionCategory<Cyclotomic>,
    x: &[usize],
    rng: &mut Lcg,
) -> FusionMorphism<CyclotomicNumber> {
    let k = c.field();
    let blocks = x
        .iter()
        .map(|&m| {
            let entries = (0..m * m)
                .map(|_| {
                    if rng.next(3) == 0 {
                        random(k, rng, 2)
                    } else {
                        k.zero()
                    }
                })
                .collect();
            DenseMatrix::new(m, m, entries).unwrap()
        })
        .collect();
    c.morphism(x, x, blocks).unwrap()
}

fn main() {
    let bench = Bench {
        filter: std::env::args().nth(1),
    };
    let b = &bench;
    let fib = examples::fibonacci().unwrap();
    let ising = examples::ising().unwrap();
    let ff = fib.deligne_product(&fib).unwrap();
    let ii = ising.deligne_product(&ising).unwrap();

    // Constructors (pentagon, hexagons, pivotal structure).
    b.row("fusion: Fibonacci construct", || {
        examples::fibonacci().unwrap()
    });
    b.row("fusion: Ising construct", || examples::ising().unwrap());
    b.row("fusion: Z_5^(2) construct", || {
        examples::cyclic_anyons(5, 2).unwrap()
    });
    b.row("fusion: Vec_Z/8^ω construct (pointed, rank 8)", || {
        examples::pointed(8, 1).unwrap()
    });
    b.row("fusion: Fib ⊠ Fib construct (rank 4)", || {
        fib.deligne_product(&fib).unwrap()
    });
    b.row("fusion: Ising ⊠ Ising construct (rank 9)", || {
        ising.deligne_product(&ising).unwrap()
    });
    b.row("fusion: Fibonacci reduce mod 11", || {
        fib.reduce(11, 3).unwrap()
    });

    // Modular data.
    b.row("modular: Ising modular data", || {
        ising.modular_data().unwrap()
    });
    b.row("modular: Ising modular relations", || {
        ising.check_modular_relations().unwrap()
    });
    b.row("modular: Fib ⊠ Fib modular relations", || {
        ff.check_modular_relations().unwrap()
    });
    b.row("modular: Ising ⊠ Ising S-matrix (by traces)", || {
        ii.s_matrix().unwrap()
    });
    b.row("modular: Ising ⊠ Ising modular relations", || {
        ii.check_modular_relations().unwrap()
    });

    // Structure morphisms on general objects, and the generic checks.
    let x = vec![1, 1];
    let xx = fib.tensor_product_on_objects(&x, &x).unwrap();
    b.row("morphisms: Fibonacci α on (1+τ)^⊗2 ×3", || {
        fib.associator_left_to_right(&xx, &xx, &xx).unwrap()
    });
    let xxx = fib.tensor_product_on_objects(&xx, &xx).unwrap();
    b.row("morphisms: Fibonacci σ on (2·1+3τ)^⊗2 ×2", || {
        use caylex_cap::BraidedMonoidalCategory;
        fib.braiding(&xxx, &xxx).unwrap()
    });
    let mut rng = Lcg(3);
    let f = random_endomorphism(&fib, &xxx, &mut rng);
    let g = random_endomorphism(&fib, &xx, &mut rng);
    b.row(
        "morphisms: Fibonacci f ⊗ g, f on (2·1+3τ)^⊗2, g on 2·1+3τ",
        || fib.tensor_product_on_morphisms(&f, &g).unwrap(),
    );
    b.row("morphisms: Fibonacci f ; f, f on (2·1+3τ)^⊗2", || {
        fib.pre_compose(&f, &f).unwrap()
    });
    b.row(
        "morphisms: Fibonacci g* (dual on morphisms), g on 2·1+3τ",
        || fib.dual_on_morphisms(&g).unwrap(),
    );
    b.row(
        "morphisms: Fibonacci left trace of f on (2·1+3τ)^⊗2",
        || duality::left_trace(&fib, &f).unwrap(),
    );
    b.row("coherence: Fibonacci monoidal on {1+τ, 2·1+3τ}", || {
        check::monoidal_coherence(&fib, &[x.clone(), xx.clone()]).unwrap()
    });
    b.row("coherence: Fibonacci braided on {1+τ, 2·1+3τ}", || {
        check::braided_coherence(&fib, &[x.clone(), xx.clone()], false).unwrap()
    });
    b.row("coherence: Fibonacci rigid on {1+τ, 2·1+3τ}", || {
        check::rigid_coherence(&fib, &[x.clone(), xx.clone()]).unwrap()
    });
    let small = [x.clone(), vec![0, 1]];
    b.row("coherence: Fibonacci pivotal on {1+τ, τ}", || {
        check::pivotal_coherence(&fib, &small).unwrap()
    });
    b.row("coherence: Fibonacci ribbon on {1+τ, τ}", || {
        check::ribbon_coherence(&fib, &small).unwrap()
    });
    let objects = [vec![1, 1, 1], vec![0, 1, 0]];
    b.row("coherence: Ising monoidal on {1+σ+ψ, σ}", || {
        check::monoidal_coherence(&ising, &objects).unwrap()
    });
    b.row("coherence: Ising braided on {1+σ+ψ, σ}", || {
        check::braided_coherence(&ising, &objects, false).unwrap()
    });
    b.row("coherence: Ising pivotal on {1+σ+ψ, σ}", || {
        check::pivotal_coherence(&ising, &objects).unwrap()
    });
    b.row("coherence: Ising ⊠ Ising pivotal on simples", || {
        check::pivotal_coherence(&ii, &ii.simples()).unwrap()
    });

    // The full axioms over finite fields, listing every morphism.
    let toric = examples::toric_code().unwrap().reduce(3, 1).unwrap();
    let objects = [vec![1, 0, 0, 0], vec![0, 1, 0, 0], vec![1, 1, 0, 0]];
    b.row("listing: toric code / F_3 monoidal axioms", || {
        check::monoidal_axioms(&toric, &objects, 1 << 16).unwrap()
    });
    let fib11 = fib.reduce(11, 3).unwrap();
    let objects = [vec![1, 0], vec![0, 1], vec![1, 1]];
    b.row(
        "listing: Fibonacci / F_11 pivotal and ribbon axioms",
        || {
            check::pivotal_axioms(&fib11, &objects, 1 << 16).unwrap();
            check::ribbon_axioms(&fib11, &objects, 1 << 16).unwrap()
        },
    );
    b.row("listing: Fibonacci / F_11 category axioms", || {
        check::category_axioms(&fib11, &objects, 1 << 16).unwrap()
    });
    let semion = examples::semion().unwrap().reduce(5, 2).unwrap();
    b.row("listing: semion / F_5 monoidal axioms", || {
        check::monoidal_axioms(&semion, &objects, 1 << 16).unwrap()
    });
    b.row(
        "listing: Fibonacci / F_11 hom-set 1+τ → 2·1+3τ (11^5)",
        || fib11.morphisms(&vec![1, 1], &vec![2, 3], 1 << 20).unwrap(),
    );

    // FinRel.
    let r = FinRel
        .relation_from_fn(400, 400, |x, y| (x * 7 + y * 3) % 11 == 0)
        .unwrap();
    b.row("FinRel: composite of two relations 400 → 400", || {
        FinRel.pre_compose(&r, &r).unwrap()
    });
    let dense = FinRel
        .relation_from_fn(400, 400, |x, y| (x * 7 + y * 3) % 3 == 0)
        .unwrap();
    b.row(
        "FinRel: composite of two dense relations 400 → 400",
        || FinRel.pre_compose(&dense, &dense).unwrap(),
    );
    let s = FinRel
        .relation_from_fn(40, 40, |x, y| (x + y) % 5 == 0)
        .unwrap();
    b.row("FinRel: tensor of two relations 40 → 40", || {
        FinRel.tensor_product_on_morphisms(&s, &s).unwrap()
    });
    b.row("FinRel: dagger of a relation 400 → 400", || {
        use caylex_cap::DaggerCategory;
        FinRel.dagger(&dense).unwrap()
    });
    b.row("FinRel: list the relations 4 → 4", || {
        FinRel.morphisms(&4, &4, 1 << 16).unwrap()
    });
    b.row("FinRel: list the relations 2 → 9", || {
        FinRel.morphisms(&2, &9, 1 << 18).unwrap()
    });
    b.row("FinRel: category axioms on 0..=2", || {
        check::category_axioms(&FinRel, &[0, 1, 2], 1 << 16).unwrap()
    });
    b.row("FinRel: monoidal axioms on 0..=2", || {
        check::monoidal_axioms(&FinRel, &[0, 1, 2], 1 << 16).unwrap()
    });

    // Cyclotomic arithmetic.
    let k = Cyclotomic::new(16).unwrap();
    let a = k.from_powers(&[1, 2, 0, -1, 3, 0, 1, 1], 3).unwrap();
    b.row("Q(ζ_16): 1000 inverses", || {
        (0..1000).map(|_| k.invert(&a).unwrap()).collect::<Vec<_>>()
    });
    let mut rng = Lcg(5);
    for n in [5u32, 16, 20, 80] {
        let k = Cyclotomic::new(n).unwrap();
        let values: Vec<_> = (0..1000).map(|_| random(&k, &mut rng, 3)).collect();
        b.row(&format!("Q(ζ_{n}): 1000 products"), || {
            values
                .windows(2)
                .map(|w| k.times(&w[0], &w[1]).unwrap())
                .collect::<Vec<_>>()
        });
        b.row(&format!("Q(ζ_{n}): 1000 sums"), || {
            values
                .windows(2)
                .map(|w| k.plus(&w[0], &w[1]).unwrap())
                .collect::<Vec<_>>()
        });
        let few = if n == 80 { 50 } else { 1000 };
        b.row(
            &format!("Q(ζ_{n}): {few} inverses of random elements"),
            || values[..few].iter().filter(|x| k.invert(x).is_ok()).count(),
        );
    }
    let k = Cyclotomic::new(16).unwrap();
    let mut rng = Lcg(9);
    let m = DenseMatrix::new(6, 6, (0..36).map(|_| random(&k, &mut rng, 2)).collect()).unwrap();
    b.row("Q(ζ_16): inverse of a 6 × 6 matrix", || {
        m.inverse(&k).ok()
    });
    b.row("Q(ζ_n): construct the fields n = 1..=300", || {
        (1..=300)
            .map(|n| Cyclotomic::new(n).unwrap())
            .collect::<Vec<_>>()
    });
    let f = PrimeField::new(17).unwrap();
    let red = k.reduction(f, 3).unwrap();
    let values: Vec<_> = (0..1000).map(|_| random(&k, &mut rng, 3)).collect();
    b.row("Q(ζ_16): 1000 reductions mod 17", || {
        values
            .iter()
            .map(|x| red.apply(x).unwrap())
            .collect::<Vec<_>>()
    });
}
