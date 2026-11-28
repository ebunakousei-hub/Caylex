//! Timings of the round-6 features (release; the median of 5 runs, in
//! milliseconds): the homomorphism search with and without the symmetry
//! reduction, the rewriting semantics, and Ext over group algebras; with the
//! argument `derived`, only the representations, resolutions, derived
//! functors and `Ext` (more groups and coefficients, posets, derived
//! functors on morphisms, the covers, the hom structure).
use caylex_bsgs::PermutationGroup;
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::representations::{Representation, Representations};
use caylex_cap::resolutions::{self, HasEnoughInjectives, HasEnoughProjectives};
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Copresheaves, NaturalMap};
use caylex_cap::{Category, FiniteHomSets, Functor, HasDirectSums, HasHomomorphismStructure};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use caylex_permutation::Permutation;
use std::sync::Arc;
use std::time::Instant;

fn median_ms(mut run: impl FnMut() -> usize) -> (f64, usize) {
    let mut times = Vec::new();
    let mut out = 0;
    for _ in 0..5 {
        let start = Instant::now();
        out = run();
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    (times[2], out)
}

fn schema() -> Arc<ValidatedFinCat> {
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

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    let e = edges.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(c), vec![e, v], maps).unwrap())
}

fn complete(c: &Arc<ValidatedFinCat>, n: u32) -> CSet {
    let mut edges = Vec::new();
    for a in 0..n {
        for b in 0..n {
            if a != b {
                edges.push((a, b));
            }
        }
    }
    graph(c, n as usize, &edges)
}

fn main() {
    println!("case\tms\tcount");
    if std::env::args().any(|a| a == "derived") {
        ext_over_group_algebras();
        derived();
        return;
    }
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let budget = Budget::default();
    let limit = 1 << 22;
    for (name, x, y) in [
        (
            "path5 -> K6",
            graph(&c, 5, &[(0, 1), (1, 2), (2, 3), (3, 4)]),
            complete(&c, 6),
        ),
        ("K3 -> K5", complete(&c, 3), complete(&c, 5)),
        (
            "C4 -> K4",
            graph(&c, 4, &[(0, 1), (1, 2), (2, 3), (3, 0)]),
            complete(&c, 4),
        ),
    ] {
        let o = SearchOptions::default();
        let (t, n) = median_ms(|| {
            homsearch::homomorphisms(&graphs, &x, &y, &o, limit)
                .unwrap()
                .len()
        });
        println!("{name} all\t{t:.3}\t{n}");
        for s in [Symmetry::Range, Symmetry::Domain, Symmetry::Both] {
            let (t, n) = median_ms(|| {
                homsearch::homomorphisms_up_to(&graphs, &x, &y, &o, s, &budget, limit)
                    .unwrap()
                    .len()
            });
            println!("{name} {s:?}\t{t:.3}\t{n}");
        }
    }
    // Delete a vertex, in a graph of 12 vertices on a cycle with chords.
    let point = graph(&c, 1, &[]);
    let empty = graph(&c, 0, &[]);
    let rule = Rule::new(
        &graphs,
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&point), vec![vec![], vec![]]).unwrap(),
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&empty), vec![vec![], vec![]]).unwrap(),
    )
    .unwrap();
    let mut edges: Vec<(u32, u32)> = (0..12).map(|i| (i, (i + 1) % 12)).collect();
    edges.extend((0..12).step_by(3).map(|i| (i, (i + 6) % 12)));
    let g = graph(&c, 13, &edges);
    for semantics in [Semantics::Dpo, Semantics::Sqpo, Semantics::Spo] {
        let options = MatchOptions::new(semantics, false);
        let (t, n) = median_ms(|| {
            let found = rewriting::matches_with(&graphs, &rule, &g, &options, limit).unwrap();
            for m in &found {
                if semantics != Semantics::Dpo || found.len() < 2 {
                    rewriting::rewrite_match_with(&graphs, &rule, m, semantics).unwrap();
                }
            }
            found.len()
        });
        println!("delete a vertex {semantics:?}\t{t:.3}\t{n}");
    }
    ext_over_group_algebras();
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

fn ext_over_group_algebras() {
    for (name, g, p, up_to) in [
        ("Z/2 at 2", group(2, &[&[1, 0]]), 2, 10),
        (
            "Klein four at 2",
            group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]]),
            2,
            6,
        ),
        ("S_3 at 3", group(3, &[&[1, 0, 2], &[1, 2, 0]]), 3, 8),
    ] {
        let reps = Representations::of_group(&g, p, 1000).unwrap();
        let k = reps.trivial();
        let (t, n) = median_ms(|| {
            resolutions::ext_dimensions(&reps, &k, &k, up_to)
                .unwrap()
                .iter()
                .sum()
        });
        println!("Ext^0..{up_to}(k, k), {name}\t{t:.3}\t{n}");
    }
}

/// The natural permutation module of a permutation group, from the matrices
/// of its elements (in the order of `PermutationGroup::elements`, as
/// `Representations::of_group` numbers the morphisms).
fn natural(reps: &Representations, g: &PermutationGroup) -> Representation {
    let elements = g.elements(1000).unwrap().unwrap();
    let n = elements[0].degree();
    let maps = elements
        .iter()
        .map(|e| {
            let mut entries = vec![0u32; n * n];
            for (x, &y) in e.images().iter().enumerate() {
                entries[x * n + y as usize] = 1;
            }
            reps.field().matrix(n, n, entries).unwrap()
        })
        .collect();
    reps.representation(vec![n], maps).unwrap()
}

/// The simple representation at `c` of a category whose composites of
/// non-identities are never identities.
fn simple(reps: &Representations, c: usize) -> Representation {
    let cat = reps.category();
    let dims: Vec<usize> = (0..cat.object_count())
        .map(|d| usize::from(d == c))
        .collect();
    let f = reps.field();
    let maps = (0..cat.morphism_count() as u32)
        .map(|g| {
            let (a, b) = (dims[cat.dom(g) as usize], dims[cat.cod(g) as usize]);
            if cat.is_identity(g) {
                f.identity_morphism(&a)
            } else {
                f.matrix(a, b, vec![0; a * b]).unwrap()
            }
        })
        .collect();
    reps.representation(dims, maps).unwrap()
}

fn sum_of_ext(
    reps: &Representations,
    a: &Representation,
    b: &Representation,
    up_to: usize,
) -> usize {
    resolutions::ext_dimensions(reps, a, b, up_to)
        .unwrap()
        .iter()
        .sum()
}

fn derived() {
    let s3 = group(3, &[&[1, 0, 2], &[1, 2, 0]]);
    let a4 = group(4, &[&[1, 2, 0, 3], &[1, 0, 3, 2]]);
    let d8 = group(4, &[&[1, 2, 3, 0], &[3, 2, 1, 0]]);
    let q8 = group(8, &[&[2, 3, 1, 0, 7, 6, 4, 5], &[4, 5, 6, 7, 1, 0, 3, 2]]);
    let s4 = group(4, &[&[1, 0, 2, 3], &[1, 2, 3, 0]]);
    let v4 = group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]]);
    // `Ext(k, k)` of more groups.
    for (name, g, p, up_to) in [
        ("D_8 at 2", &d8, 2, 6),
        ("Q_8 at 2", &q8, 2, 8),
        ("A_4 at 2", &a4, 2, 6),
        ("A_4 at 3", &a4, 3, 6),
        ("S_4 at 2", &s4, 2, 4),
        ("S_4 at 3", &s4, 3, 4),
    ] {
        let reps = Representations::of_group(g, p, 1000).unwrap();
        let k = reps.trivial();
        let (t, n) = median_ms(|| sum_of_ext(&reps, &k, &k, up_to));
        println!("Ext^0..{up_to}(k, k), {name}\t{t:.3}\t{n}");
    }
    // Other coefficients.
    let reps = Representations::of_group(&s3, 3, 100).unwrap();
    let k = reps.trivial();
    let regular = reps.representable(0).unwrap();
    let (t, n) = median_ms(|| sum_of_ext(&reps, &k, &regular, 4));
    println!("Ext^0..4(k, F[G]), S_3 at 3\t{t:.3}\t{n}");
    let reps = Representations::of_group(&s3, 2, 100).unwrap();
    let v = natural(&reps, &s3);
    let (t, n) = median_ms(|| sum_of_ext(&reps, &v, &v, 4));
    println!("Ext^0..4(V, V), V natural, S_3 at 2\t{t:.3}\t{n}");
    let reps = Representations::of_group(&a4, 2, 100).unwrap();
    let v = natural(&reps, &a4);
    let k = reps.trivial();
    let (t, n) = median_ms(|| sum_of_ext(&reps, &k, &v, 4));
    println!("Ext^0..4(k, V), V natural, A_4 at 2\t{t:.3}\t{n}");
    // Posets: the commutative square at 2 and the chain of 6 at 3, `Ext`
    // between all simples.
    for (name, cat, p) in [
        (
            "square at 2",
            ValidatedFinCat::preorder(4, |a, b| a == b || a == 0 || (b == 3 && a != 3)).unwrap(),
            2,
        ),
        (
            "chain of 6 at 3",
            ValidatedFinCat::preorder(6, |a, b| a <= b).unwrap(),
            3,
        ),
    ] {
        let reps = Representations::new(Arc::new(cat), p).unwrap();
        let objects = reps.category().object_count();
        let simples: Vec<Representation> = (0..objects).map(|c| simple(&reps, c)).collect();
        let (t, n) = median_ms(|| {
            let mut total = 0;
            for s in &simples {
                for u in &simples {
                    total += sum_of_ext(&reps, s, u, 3);
                }
            }
            total
        });
        println!("Ext^0..3 between simples, {name}\t{t:.3}\t{n}");
    }
    // Derived functors on a morphism: `ε: F[G] → k` of `S_3` at 3 and of
    // the Klein four group at 2.
    for (name, g, p) in [("S_3 at 3", &s3, 3), ("Klein four at 2", &v4, 2)] {
        let reps = Representations::of_group(g, p, 100).unwrap();
        let k = reps.trivial();
        let epsilon = reps.epimorphism_from_projective(&k).unwrap();
        let (t, n) = median_ms(|| {
            let r = resolutions::RightDerived::new(reps.limit_functor(), 3);
            r.apply_morphism(&epsilon).unwrap().rows()
        });
        println!("R^3 lim on ε, {name}\t{t:.3}\t{n}");
        let (t, n) = median_ms(|| {
            let l = resolutions::LeftDerived::new(reps.colimit_functor(), 3);
            l.apply_morphism(&epsilon).unwrap().rows()
        });
        println!("L_3 colim on ε, {name}\t{t:.3}\t{n}");
    }
    // Covers and hulls of a syzygy (the kernel of `d_4` of the resolution
    // of `k`, neither projective nor injective).
    for (name, g, p) in [("A_4 at 2", &a4, 2), ("S_4 at 3", &s4, 3)] {
        let reps = Representations::of_group(g, p, 100).unwrap();
        let r = resolutions::projective_resolution(&reps, &reps.trivial(), 5).unwrap();
        let syzygy = caylex_cap::HasKernels::kernel(&reps, &r.complex().differentials()[3])
            .unwrap()
            .vertex;
        let (t, n) = median_ms(|| {
            let eta = reps.monomorphism_into_injective(&syzygy).unwrap();
            reps.range(&eta).dimension()
        });
        println!(
            "η of Ω^4 k (dim {}), {name}\t{t:.3}\t{n}",
            syzygy.dimension()
        );
        let (t, n) = median_ms(|| {
            let e = reps.epimorphism_from_projective(&syzygy).unwrap();
            reps.source(&e).dimension()
        });
        println!("ε of Ω^4 k, {name}\t{t:.3}\t{n}");
    }
    // The hom structure: the listing of `Hom(P ⊕ k, P ⊕ k)` and `H(id, ε)`.
    let reps = Representations::of_group(&v4, 2, 100).unwrap();
    let k = reps.trivial();
    let p = reps.representable(0).unwrap();
    let both = reps.direct_sum(&[p, k]).unwrap().vertex;
    let (t, n) = median_ms(|| reps.morphisms(&both, &both, 1 << 20).unwrap().len());
    println!("Hom(P ⊕ k, P ⊕ k) listed, Klein four at 2\t{t:.3}\t{n}");
    let reps = Representations::of_group(&s3, 3, 100).unwrap();
    let k = reps.trivial();
    let epsilon = reps.epimorphism_from_projective(&k).unwrap();
    let r = resolutions::projective_resolution(&reps, &k, 6).unwrap();
    let top = r.complex().objects()[5].clone();
    let (t, n) = median_ms(|| {
        reps.hom_structure_on_morphisms(&reps.identity_morphism(&top), &epsilon)
            .unwrap()
            .rows()
    });
    println!("H(id_P5, ε), S_3 at 3\t{t:.3}\t{n}");
}
