//! Timing of the category of finite `G`-sets (`caylex_cap::gsets`): the
//! check of an action, coset spaces, stabilizers and orbits, the finite
//! limits and colimits, exponentials, hom-sets, lifts, the action of an
//! element, fixed points, the orbit map, isomorphism, Burnside's count, and
//! restriction and induction, on symmetric groups acting on the `k`-subsets
//! of their points and on products of these.
//!
//! `cargo run --release -p caylex-cap --example gsets_bench [-- SECONDS]`
//!
//! Each row is an operation, its answer (a size, a count, or the error) and
//! its time in microseconds: the mean of enough runs to fill `SECONDS`
//! (default 0.2) when one run is shorter. The inputs are fixed, so two
//! builds can be compared row for row, and their answers must agree.
use caylex_bsgs::PermutationGroup;
use caylex_cap::gsets::{Induction, InductionCounit, Restriction};
use caylex_cap::{
    CartesianClosed, Category, FiniteHomSets, Functor, GSet, GSets, HasCoequalizers, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiberProducts, HasImages, HasLifts, HasPushouts,
    NaturalTransformation, Result,
};
use caylex_permutation::Permutation;
use std::hint::black_box;
use std::time::Instant;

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

fn shown<T>(r: Result<T>, f: impl FnOnce(T) -> String) -> String {
    r.map_or_else(|e| format!("error: {e}"), f)
}

fn cycle(n: usize, c: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[c]).unwrap()
}

/// `⟨(0 1), (0 1 … n-1)⟩ = S_n`.
fn symmetric(n: usize) -> Vec<Permutation> {
    let all: Vec<u32> = (0..n as u32).collect();
    vec![cycle(n, &[0, 1]), cycle(n, &all)]
}

/// The stabilizer `S_k × S_{n-k}` of the set `{0, …, k-1}` in `S_n`
/// (`1 ≤ k`, `2 ≤ n - k`).
fn subset_stabilizer(n: usize, k: usize) -> PermutationGroup {
    let low: Vec<u32> = (0..k as u32).collect();
    let high: Vec<u32> = (k as u32..n as u32).collect();
    let mut generators = vec![cycle(n, &[k as u32, k as u32 + 1]), cycle(n, &high)];
    if k >= 2 {
        generators.extend([cycle(n, &[0, 1]), cycle(n, &low)]);
    }
    PermutationGroup::new(n, generators).unwrap()
}

fn size(r: Result<GSet>) -> String {
    shown(r, |x| x.size().to_string())
}

fn main() {
    let fill: f64 = std::env::args()
        .nth(1)
        .map_or(0.2, |s| s.parse().expect("the time to fill, in seconds"));
    let b = Bench { fill };
    println!("| group | case | answer | µs |");
    println!("|---|---|---|---|");

    // Coset spaces and the check of an action.
    for (n, k) in [(6, 2), (8, 4), (10, 3), (12, 3)] {
        let g = GSets::new(n, symmetric(n)).unwrap();
        let h = subset_stabilizer(n, k);
        let name = format!("S_{n} on {k}-subsets");
        b.row(&name, "coset_space", || {
            shown(g.coset_space(&h, usize::MAX), |(x, _)| x.size().to_string())
        });
        let (x, _) = g.coset_space(&h, usize::MAX).unwrap();
        let images = x.generator_images().to_vec();
        b.row(&name, "gset (check the action)", || {
            size(g.gset(x.size(), images.clone()))
        });
        b.row(&name, "is_well_defined_object", || {
            g.is_well_defined_object(&x).to_string()
        });
        b.row(&name, "stabilizer of 0", || {
            shown(g.stabilizer(&x, 0), |s| s.order().to_string())
        });
        b.row(&name, "orbit_map of 0", || {
            shown(g.orbit_map(&x, 0, usize::MAX), |m| {
                m.images().len().to_string()
            })
        });
        b.row(&name, "fixed_points of the stabilizer", || {
            shown(g.fixed_points(&x, &h), |f| f.len().to_string())
        });
        let element = Permutation::new((0..n as u32).rev().collect()).unwrap();
        b.row(&name, "act (the reversal)", || {
            shown(g.act(&x, &element), |p| p.images()[0].to_string())
        });
        b.row(&name, "morphisms (End)", || {
            shown(g.morphisms(&x, &x, usize::MAX), |m| m.len().to_string())
        });
        b.row(&name, "isomorphism (to itself)", || {
            shown(g.isomorphism(&x, &x), |m| m.is_some().to_string())
        });
    }
    for n in [6, 7] {
        let g = GSets::new(n, symmetric(n)).unwrap();
        let trivial = PermutationGroup::new(n, vec![]).unwrap();
        let name = format!("S_{n} regular");
        b.row(&name, "coset_space", || {
            shown(g.coset_space(&trivial, usize::MAX), |(x, _)| {
                x.size().to_string()
            })
        });
        let all: Vec<u32> = (0..n as u32).collect();
        let cyclic = PermutationGroup::new(n, vec![cycle(n, &all)]).unwrap();
        let name = format!("S_{n} on C_{n}");
        b.row(&name, "coset_space", || {
            shown(g.coset_space(&cyclic, usize::MAX), |(x, _)| {
                x.size().to_string()
            })
        });
    }

    // Limits, colimits, images, exponentials and lifts.
    for (n, k) in [(6, 2), (8, 4)] {
        let g = GSets::new(n, symmetric(n)).unwrap();
        let (x, _) = g.coset_space(&subset_stabilizer(n, k), usize::MAX).unwrap();
        let name = format!("S_{n}, X = {k}-subsets ({})", x.size());
        b.row(&name, "direct_product X × X", || {
            size(g.direct_product(&[x.clone(), x.clone()]).map(|c| c.vertex))
        });
        let product = g.direct_product(&[x.clone(), x.clone()]).unwrap();
        let pairs = product.vertex.clone();
        b.row(&name, "orbits of X × X", || {
            shown(g.orbits(&pairs), |o| o.len().to_string())
        });
        b.row(&name, "orbit_decomposition of X × X", || {
            shown(g.orbit_decomposition(&pairs), |o| o.len().to_string())
        });
        b.row(&name, "coproduct X ⊔ X × X", || {
            size(g.coproduct(&[x.clone(), pairs.clone()]).map(|c| c.vertex))
        });
        b.row(&name, "equalizer of the projections", || {
            size(g.equalizer(&product.legs).map(|c| c.vertex))
        });
        b.row(&name, "coequalizer of the projections", || {
            size(g.coequalizer(&product.legs).map(|c| c.vertex))
        });
        b.row(&name, "fiber_product of the projections", || {
            size(
                g.fiber_product(&[product.legs[0].clone(), product.legs[0].clone()])
                    .map(|c| c.vertex),
            )
        });
        b.row(&name, "pushout of the projections", || {
            size(g.pushout(&product.legs).map(|c| c.vertex))
        });
        b.row(&name, "image of the first projection", || {
            shown(g.image_factorization(&product.legs[0]), |i| {
                i.image.size().to_string()
            })
        });
        b.row(&name, "morphisms X × X → X", || {
            shown(g.morphisms(&pairs, &x, usize::MAX), |m| m.len().to_string())
        });
        b.row(&name, "lift of π_1 along id_X", || {
            shown(g.lift(&product.legs[0], &g.identity_morphism(&x)), |l| {
                l.is_some().to_string()
            })
        });
        b.row(&name, "colift of π_1 along π_1", || {
            shown(g.colift(&product.legs[0], &product.legs[0]), |l| {
                l.is_some().to_string()
            })
        });
    }
    for n in [4, 5] {
        let g = GSets::new(n, symmetric(n)).unwrap();
        let natural = g.natural();
        let name = format!("S_{n} natural");
        b.row(&name, "exponential natural^natural", || {
            size(g.exponential(&natural, &natural))
        });
        b.row(&name, "evaluation", || {
            shown(g.evaluation(&natural, &natural), |e| {
                e.images().len().to_string()
            })
        });
    }
    // A lift through a hom-set of 2^16 maps.
    {
        let g = GSets::new(4, symmetric(4)).unwrap();
        let (a, two, point) = (
            g.trivial(16).unwrap(),
            g.trivial(2).unwrap(),
            g.trivial(1).unwrap(),
        );
        let alpha = g.morphisms(&a, &point, 1).unwrap().remove(0);
        let beta = g.morphisms(&two, &point, 1).unwrap().remove(0);
        b.row("S_4, 2^16 maps", "lift 16 → 1 along 2 → 1", || {
            shown(g.lift(&alpha, &beta), |l| l.is_some().to_string())
        });
    }

    // Burnside's count, restriction and induction.
    {
        let g = GSets::new(6, symmetric(6)).unwrap();
        let (x, _) = g.coset_space(&subset_stabilizer(6, 2), usize::MAX).unwrap();
        let pairs = g.direct_product(&[x.clone(), x.clone()]).unwrap().vertex;
        b.row("S_6, X × X (225)", "burnside_orbit_count", || {
            shown(g.burnside_orbit_count(&pairs, usize::MAX), |c| {
                c.to_string()
            })
        });
    }
    for (n, k) in [(6, 2), (8, 4)] {
        let g = GSets::new(n, symmetric(n)).unwrap();
        let h = subset_stabilizer(n, k);
        let generators: Vec<Permutation> = h.generators().cloned().collect();
        let kk = GSets::new(n, generators).unwrap();
        let name = format!("S_{} × S_{} ≤ S_{n}", k, n - k);
        b.row(&name, "Induction::new", || {
            shown(Induction::new(&kk, &g, usize::MAX), |i| {
                i.representatives().len().to_string()
            })
        });
        b.row(&name, "Restriction::new", || {
            shown(Restriction::new(&g, &kk), |_| "ok".to_string())
        });
        let ind = Induction::new(&kk, &g, usize::MAX).unwrap();
        let res = Restriction::new(&g, &kk).unwrap();
        let natural = kk.natural();
        b.row(&name, "Ind of the natural K-set", || {
            size(ind.apply_object(&natural))
        });
        let y = g
            .direct_product(&[g.natural(), g.natural()])
            .unwrap()
            .vertex;
        b.row(&name, "Res of natural × natural", || {
            size(res.apply_object(&y))
        });
        let counit = InductionCounit::new(res.clone(), ind.clone()).unwrap();
        b.row(&name, "counit at natural × natural", || {
            shown(counit.component(&y), |c| c.images().len().to_string())
        });
    }
}
