//! A canonical text dump of the representations, resolutions, derived
//! functors and `Ext` on many pseudo-random inputs, for differential tests
//! between two versions of the crate: build this example at both commits,
//! run each with the same arguments (`derived_dump [seed] [rounds]`), and
//! compare the outputs (they must be identical, byte for byte). Every
//! representation is printed with the matrix of every morphism, every map
//! with its components, every error with its `Debug` form.
use caylex_bsgs::PermutationGroup;
use caylex_cap::representations::{RepMap, Representation, Representations};
use caylex_cap::resolutions::{
    self, HasEnoughInjectives, HasEnoughProjectives, LeftDerived, RightDerived,
};
use caylex_cap::{
    Category, FiniteHomSets, Functor, HasCokernels, HasDirectSums, HasHomomorphismStructure,
    HasKernels, HasLifts, Matrix, PreAdditive,
};
use caylex_fincat::ValidatedFinCat;
use caylex_permutation::Permutation;
use std::fmt::Write;
use std::sync::Arc;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn group(degree: usize, generators: &[&[u32]]) -> PermutationGroup {
    PermutationGroup::new(
        degree,
        generators
            .iter()
            .map(|g| Permutation::new(g.to_vec()).unwrap())
            .collect(),
    )
    .unwrap()
}

fn categories() -> Vec<(&'static str, Arc<ValidatedFinCat>)> {
    let monoid = |t: &[Vec<u32>]| Arc::new(ValidatedFinCat::monoid(t, 0).unwrap());
    let poset =
        |n: usize, leq: fn(u32, u32) -> bool| Arc::new(ValidatedFinCat::preorder(n, leq).unwrap());
    let of_group =
        |g: PermutationGroup| Arc::clone(Representations::of_group(&g, 2, 100).unwrap().category());
    vec![
        ("idempotent", monoid(&[vec![0, 1], vec![1, 1]])),
        (
            "nilpotent",
            monoid(&[vec![0, 1, 2], vec![1, 2, 2], vec![2, 2, 2]]),
        ),
        (
            "left zeros",
            monoid(&[vec![0, 1, 2], vec![1, 1, 1], vec![2, 2, 2]]),
        ),
        (
            "two objects",
            Arc::new(
                ValidatedFinCat::from_fn(
                    2,
                    vec![0, 1, 0, 0, 1],
                    vec![0, 1, 1, 1, 1],
                    vec![0, 1],
                    |f, g| match (f, g) {
                        (0 | 1, g) => Some(g),
                        (f, 0 | 1) => Some(f),
                        (2, 4) | (3, 4) => Some(3),
                        (4, 4) => Some(4),
                        _ => None,
                    },
                )
                .unwrap(),
            ),
        ),
        ("chain 3", poset(3, |a, b| a <= b)),
        (
            "square",
            poset(4, |a, b| a == b || a == 0 || (b == 3 && a != 3)),
        ),
        ("vee", poset(3, |a, b| a == b || a == 0)),
        ("Z/4", of_group(group(4, &[&[1, 2, 3, 0]]))),
        ("Klein", of_group(group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]]))),
        ("S_3", of_group(group(3, &[&[1, 0, 2], &[1, 2, 0]]))),
        ("A_4", of_group(group(4, &[&[1, 2, 0, 3], &[1, 0, 3, 2]]))),
    ]
}

fn matrix(m: &Matrix) -> String {
    format!("{}x{}{:?}", m.rows(), m.cols(), m.entries())
}

fn rep(reps: &Representations, m: &Representation) -> String {
    let mut s = format!("dims{:?}", m.dims());
    for f in 0..reps.category().morphism_count() as u32 {
        write!(s, " {}", matrix(m.map(f))).unwrap();
    }
    s
}

fn map(reps: &Representations, f: &RepMap) -> String {
    let mut s = format!("[{} -> {}]", rep(reps, f.source()), rep(reps, f.range()));
    for c in f.components() {
        write!(s, " {}", matrix(c)).unwrap();
    }
    s
}

fn result<T>(r: caylex_cap::Result<T>, show: impl Fn(&T) -> String) -> String {
    match r {
        Ok(x) => show(&x),
        Err(e) => format!("error {e:?}"),
    }
}

fn random_morphism(
    reps: &Representations,
    a: &Representation,
    b: &Representation,
    rng: &mut Rng,
) -> RepMap {
    let h = reps.hom_structure_on_objects(a, b).unwrap();
    let p = reps.field().field().characteristic() as usize;
    let x = (0..h).map(|_| rng.below(p) as u32).collect();
    let x = reps.field().matrix(1, h, x).unwrap();
    reps.interpret_as_morphism(a, b, &x).unwrap()
}

fn random_representation(reps: &Representations, rng: &mut Rng) -> Representation {
    let objects = reps.category().object_count();
    let pick = |rng: &mut Rng, k: usize| -> Representation {
        let parts: Vec<Representation> = (0..k)
            .map(|_| reps.representable(rng.below(objects) as u32).unwrap())
            .collect();
        reps.direct_sum(&parts).unwrap().vertex
    };
    match rng.below(4) {
        0 => reps.trivial(),
        1 => reps
            .corepresentable_dual(rng.below(objects) as u32)
            .unwrap(),
        _ => {
            let top = 1 + rng.below(2);
            let relations = rng.below(3);
            let (q, r) = (pick(rng, top), pick(rng, relations));
            let phi = random_morphism(reps, &r, &q, rng);
            if rng.below(2) == 0 {
                reps.cokernel(&phi).unwrap().vertex
            } else {
                reps.kernel(&phi).unwrap().vertex
            }
        }
    }
}

fn main() {
    let seed: u64 = std::env::args().nth(1).map_or(1, |s| s.parse().unwrap());
    let rounds: usize = std::env::args().nth(2).map_or(3, |s| s.parse().unwrap());
    let mut rng = Rng(seed);
    let mut out = String::new();
    for (name, cat) in categories() {
        for p in [2, 3] {
            if name == "A_4" && p == 3 && rounds > 2 {
                continue;
            }
            let reps = Representations::new(Arc::clone(&cat), p).unwrap();
            writeln!(out, "== {name} at {p}").unwrap();
            for round in 0..rounds {
                let a = random_representation(&reps, &mut rng);
                let b = random_representation(&reps, &mut rng);
                writeln!(
                    out,
                    "-- round {round}\na {}\nb {}",
                    rep(&reps, &a),
                    rep(&reps, &b)
                )
                .unwrap();
                let eps = reps.epimorphism_from_projective(&a).unwrap();
                writeln!(out, "eps {}", map(&reps, &eps)).unwrap();
                let eta = reps.monomorphism_into_injective(&a).unwrap();
                writeln!(out, "eta {}", map(&reps, &eta)).unwrap();
                let pr = resolutions::projective_resolution(&reps, &a, 4).unwrap();
                for (k, d) in pr.complex().differentials().iter().enumerate() {
                    writeln!(out, "P d{} {}", k + 1, map(&reps, d)).unwrap();
                }
                let ir = resolutions::injective_resolution(&reps, &a, 4).unwrap();
                for (k, d) in ir.complex().differentials().iter().enumerate() {
                    writeln!(out, "I d{k} {}", map(&reps, d)).unwrap();
                }
                writeln!(
                    out,
                    "ext {:?} {:?}",
                    resolutions::ext_dimensions(&reps, &a, &b, 3),
                    resolutions::ext_dimensions(&reps, &b, &a, 3)
                )
                .unwrap();
                let h = reps.hom_structure_on_objects(&a, &b).unwrap();
                writeln!(out, "H(a, b) = {h}").unwrap();
                let phi = random_morphism(&reps, &a, &b, &mut rng);
                writeln!(out, "phi {}", map(&reps, &phi)).unwrap();
                writeln!(out, "nu {}", result(reps.interpret_morphism(&phi), matrix)).unwrap();
                let c = random_representation(&reps, &mut rng);
                let d = random_representation(&reps, &mut rng);
                let alpha = random_morphism(&reps, &c, &a, &mut rng);
                let beta = random_morphism(&reps, &b, &d, &mut rng);
                writeln!(
                    out,
                    "H(alpha, beta) {}",
                    result(reps.hom_structure_on_morphisms(&alpha, &beta), matrix)
                )
                .unwrap();
                if h <= 6 {
                    let listed = reps.morphisms(&a, &b, 1 << 12).unwrap();
                    for (i, m) in listed.iter().enumerate().take(8) {
                        writeln!(out, "listed {i} {}", map(&reps, m)).unwrap();
                    }
                }
                // Lifts: along `ε` (always), and along random maps.
                let to = random_morphism(&reps, &reps.source(&eps), &a, &mut rng);
                writeln!(
                    out,
                    "lift {}",
                    result(reps.lift(&to, &eps), |l| l
                        .as_ref()
                        .map_or("none".into(), |l| map(&reps, l)))
                )
                .unwrap();
                let target = reps.pre_compose(&phi, &beta).unwrap();
                writeln!(
                    out,
                    "lift2 {}",
                    result(reps.lift(&target, &beta), |l| l
                        .as_ref()
                        .map_or("none".into(), |l| map(&reps, l)))
                )
                .unwrap();
                let from = random_morphism(&reps, &a, &reps.range(&eta), &mut rng);
                writeln!(
                    out,
                    "colift {}",
                    result(reps.colift(&from, &eta), |l| l
                        .as_ref()
                        .map_or("none".into(), |l| map(&reps, l)))
                )
                .unwrap();
                let target = reps.pre_compose(&alpha, &phi).unwrap();
                writeln!(
                    out,
                    "colift2 {}",
                    result(reps.colift(&target, &alpha), |l| l
                        .as_ref()
                        .map_or("none".into(), |l| map(&reps, l)))
                )
                .unwrap();
                // Kernels, cokernels and their universal morphisms.
                let k = reps.kernel(&phi).unwrap();
                let q = reps.cokernel(&phi).unwrap();
                writeln!(
                    out,
                    "ker {} / coker {}",
                    map(&reps, &k.legs[0]),
                    map(&reps, &q.legs[0])
                )
                .unwrap();
                let into = random_morphism(&reps, &c, &k.vertex, &mut rng);
                let tau = reps.pre_compose(&into, &k.legs[0]).unwrap();
                writeln!(
                    out,
                    "kernel lift {}",
                    result(reps.kernel_lift(&phi, &k, &tau), |l| map(&reps, l))
                )
                .unwrap();
                // Comparison maps and derived functors on morphisms.
                let pb = resolutions::projective_resolution(&reps, &b, 4).unwrap();
                let lifted = pr.lift(&phi, &pb).unwrap();
                for (i, m) in lifted.components().iter().enumerate() {
                    writeln!(out, "P lift {i} {}", map(&reps, m)).unwrap();
                }
                let ib = resolutions::injective_resolution(&reps, &b, 4).unwrap();
                let lifted = ir.lift(&phi, &ib).unwrap();
                for (i, m) in lifted.components().iter().enumerate() {
                    writeln!(out, "I lift {i} {}", map(&reps, m)).unwrap();
                }
                for n in 0..3 {
                    let l = LeftDerived::new(reps.colimit_functor(), n);
                    let r = RightDerived::new(reps.limit_functor(), n);
                    writeln!(
                        out,
                        "L{n} {} {}  R{n} {} {}",
                        result(l.apply_object(&a), |x| x.to_string()),
                        result(l.apply_morphism(&phi), matrix),
                        result(r.apply_object(&a), |x| x.to_string()),
                        result(r.apply_morphism(&phi), matrix)
                    )
                    .unwrap();
                }
                writeln!(
                    out,
                    "lim {} colim {}",
                    result(reps.limit_functor().apply_morphism(&phi), matrix),
                    result(reps.colimit_functor().apply_morphism(&phi), matrix)
                )
                .unwrap();
                let sum = reps.addition_for_morphisms(&phi, &phi).unwrap();
                writeln!(out, "2 phi {}", map(&reps, &sum)).unwrap();
            }
        }
    }
    print!("{out}");
}
