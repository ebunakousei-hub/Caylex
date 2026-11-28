//! The modular data of the example fusion categories, exactly, and the time
//! of the main operations of the monoidal layer (release; median of five
//! runs of each row): `cargo run --release -p caylex-cap --example modular`.
use caylex_cap::fusion::examples;
use caylex_cap::{
    Category, Cyclotomic, CyclotomicNumber, Field, FinRel, FusionCategory, MonoidalCategory, check,
};
use std::time::Instant;

fn show(k: &Cyclotomic, x: &CyclotomicNumber) -> String {
    match k.as_root_of_unity(x) {
        Some((0, 1)) => "1".into(),
        Some((a, b)) => format!("e^(2πi·{a}/{b})"),
        None => {
            let (re, im) = k.to_complex(x);
            if im.abs() < 1e-12 {
                format!("{re:.4}")
            } else {
                format!("{re:.4}{im:+.4}i")
            }
        }
    }
}

fn time<T>(label: &str, mut f: impl FnMut() -> T) -> T {
    let mut times = Vec::new();
    let mut out = None;
    for _ in 0..5 {
        let start = Instant::now();
        out = Some(f());
        times.push(start.elapsed().as_secs_f64());
    }
    times.sort_by(f64::total_cmp);
    println!("  {label:<52} {:>10.3} ms", times[2] * 1e3);
    out.unwrap()
}

fn report(name: &str, c: &FusionCategory<Cyclotomic>) {
    let k = c.field();
    let list =
        |v: Vec<CyclotomicNumber>| v.iter().map(|x| show(k, x)).collect::<Vec<_>>().join(", ");
    println!("{name} (rank {}, over Q(ζ_{}))", c.rank(), k.order());
    println!("  dimensions   {}", list(c.dimensions().unwrap()));
    println!("  twists       {}", list(c.twists().unwrap()));
    println!("  dim C        {}", show(k, &c.global_dimension().unwrap()));
    println!("  modular      {}", c.is_modular().unwrap());
    if let Ok((n, d)) = c.central_charge_mod_4() {
        println!("  c mod 4      {n}/{d}");
    }
}

fn main() {
    let fib = examples::fibonacci().unwrap();
    let ising = examples::ising().unwrap();
    for (name, c) in [
        ("Fibonacci", &fib),
        ("Ising", &ising),
        ("semion", &examples::semion().unwrap()),
        ("toric code", &examples::toric_code().unwrap()),
        ("Z_5^(2)", &examples::cyclic_anyons(5, 2).unwrap()),
    ] {
        report(name, c);
    }
    println!("times:");
    time("Fibonacci: construct (pentagon, hexagons, pivotal)", || {
        examples::fibonacci().unwrap()
    });
    time("Ising: construct", || examples::ising().unwrap());
    let ff = time("Fib ⊠ Fib: construct (rank 4)", || {
        fib.deligne_product(&fib).unwrap()
    });
    let ii = time("Ising ⊠ Ising: construct (rank 9)", || {
        ising.deligne_product(&ising).unwrap()
    });
    time("Ising: modular data", || ising.modular_data().unwrap());
    time("Ising: modular relations", || {
        ising.check_modular_relations().unwrap()
    });
    time("Fib ⊠ Fib: modular relations", || {
        ff.check_modular_relations().unwrap()
    });
    time("Ising ⊠ Ising: S-matrix (by traces)", || {
        ii.s_matrix().unwrap()
    });
    let x = vec![1, 1];
    let xx = fib.tensor_product_on_objects(&x, &x).unwrap();
    time(
        "Fibonacci: α on (1+τ)^⊗2, (1+τ)^⊗2, (1+τ)^⊗2",
        || fib.associator_left_to_right(&xx, &xx, &xx).unwrap(),
    );
    time("Fibonacci: monoidal coherence on {1+τ, 2·1+3τ}", || {
        check::monoidal_coherence(&fib, &[x.clone(), xx.clone()]).unwrap()
    });
    let toric = examples::toric_code().unwrap().reduce(3, 1).unwrap();
    let objects = [vec![1, 0, 0, 0], vec![0, 1, 0, 0], vec![1, 1, 0, 0]];
    time("toric code / F_3: monoidal axioms by listing", || {
        check::monoidal_axioms(&toric, &objects, 1 << 16).unwrap()
    });
    let r = FinRel
        .relation_from_fn(400, 400, |x, y| (x * 7 + y * 3) % 11 == 0)
        .unwrap();
    time("FinRel: composite of two relations 400 → 400", || {
        FinRel.pre_compose(&r, &r).unwrap()
    });
    let s = FinRel
        .relation_from_fn(40, 40, |x, y| (x + y) % 5 == 0)
        .unwrap();
    time("FinRel: tensor of two relations 40 → 40", || {
        FinRel.tensor_product_on_morphisms(&s, &s).unwrap()
    });
    let k = Cyclotomic::new(16).unwrap();
    let a = k.from_powers(&[1, 2, 0, -1, 3, 0, 1, 1], 3).unwrap();
    time("Q(ζ_16): 1000 inverses", || {
        for _ in 0..1000 {
            std::hint::black_box(k.invert(&a).unwrap());
        }
    });
}
