//! Representations of finite categories, resolutions and derived functors
//! against known answers and against each other:
//!
//! - group cohomology `H^n(G, F_p)` of small groups (cyclic, Klein four,
//!   `S_3` at both primes, a group of order prime to `p`), three ways: `Ext`
//!   from a projective resolution, the right derived functors of the
//!   invariants from an injective resolution, and (over a field, of equal
//!   dimension) the left derived functors of the coinvariants;
//! - global dimensions of path categories: the linear quiver `A_3`
//!   (hereditary: `Ext^2 = 0`, one `Ext^1` per arrow) and the commutative
//!   square (one `Ext^2`);
//! - projectives and injectives (`Ext^{≥1}` vanishes against them), the
//!   laws of the homomorphism structure by brute force, and the functor
//!   laws of the derived functors;
//! - complexes of representations: the long exact sequence of homology.
use caylex_bsgs::PermutationGroup;
use caylex_cap::complexes::ChainComplexes;
use caylex_cap::representations::{Representation, Representations};
use caylex_cap::resolutions::{
    self, HasEnoughInjectives, HasEnoughProjectives, LeftDerived, RightDerived,
};
use caylex_cap::{
    Category, FiniteHomSets, Functor, HasKernels, HasZeroObject, IsomorphismTests, MatrixCategory,
    PreAdditive, check,
};
use caylex_fincat::ValidatedFinCat;
use caylex_permutation::Permutation;
use std::sync::Arc;

fn group(degree: usize, generators: &[&[u32]]) -> PermutationGroup {
    let generators = generators
        .iter()
        .map(|g| Permutation::new(g.to_vec()).unwrap())
        .collect();
    PermutationGroup::new(degree, generators).unwrap()
}

fn cohomology_three_ways(reps: &Representations, up_to: usize) -> Vec<usize> {
    let k = reps.trivial();
    let ext = resolutions::ext_dimensions(reps, &k, &k, up_to).unwrap();
    for (n, &e) in ext.iter().enumerate() {
        let invariants = RightDerived::new(reps.limit_functor(), n);
        assert_eq!(invariants.apply_object(&k).unwrap(), e, "R^{n} lim");
        let coinvariants = LeftDerived::new(reps.colimit_functor(), n);
        assert_eq!(coinvariants.apply_object(&k).unwrap(), e, "L_{n} colim");
    }
    ext
}

#[test]
fn group_cohomology_of_small_groups() {
    let cases: Vec<(&str, PermutationGroup, u32, Vec<usize>)> = vec![
        ("Z/2 at 2", group(2, &[&[1, 0]]), 2, vec![1; 7]),
        ("Z/3 at 3", group(3, &[&[1, 2, 0]]), 3, vec![1; 7]),
        (
            "Z/3 at 2",
            group(3, &[&[1, 2, 0]]),
            2,
            vec![1, 0, 0, 0, 0, 0, 0],
        ),
        ("Z/4 at 2", group(4, &[&[1, 2, 3, 0]]), 2, vec![1; 7]),
        (
            "Klein four at 2",
            group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]]),
            2,
            vec![1, 2, 3, 4, 5, 6, 7],
        ),
        (
            "S_3 at 2",
            group(3, &[&[1, 0, 2], &[1, 2, 0]]),
            2,
            vec![1; 7],
        ),
        (
            "S_3 at 3",
            group(3, &[&[1, 0, 2], &[1, 2, 0]]),
            3,
            vec![1, 0, 0, 1, 1, 0, 0],
        ),
    ];
    for (name, g, p, expected) in cases {
        let reps = Representations::of_group(&g, p, 1000).unwrap();
        assert_eq!(cohomology_three_ways(&reps, 6), expected, "{name}");
    }
}

/// The path category of a quiver with no oriented cycle: objects, the
/// arrows `(from, to)`, and the commutativity of the square when asked.
fn path_category(objects: usize, arrows: &[(u32, u32)], commutative: bool) -> ValidatedFinCat {
    // The morphisms: identities, then the paths, listed by brute force up
    // to length `objects`; a path is a list of arrows.
    let mut paths: Vec<Vec<usize>> = (0..objects).map(|_| Vec::new()).collect();
    let mut frontier: Vec<Vec<usize>> = (0..arrows.len()).map(|a| vec![a]).collect();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for path in frontier {
            let end = arrows[*path.last().unwrap()].1;
            for (a, &(from, _)) in arrows.iter().enumerate() {
                if from == end {
                    let mut longer = path.clone();
                    longer.push(a);
                    next.push(longer);
                }
            }
            paths.push(path);
        }
        frontier = next;
    }
    let ends = |i: usize| -> (u32, u32) {
        if i < objects {
            (i as u32, i as u32)
        } else {
            let path = &paths[i];
            (arrows[path[0]].0, arrows[*path.last().unwrap()].1)
        }
    };
    // With commutativity, paths with the same ends are one morphism: keep
    // the first.
    let class: Vec<usize> = (0..paths.len())
        .map(|i| {
            if commutative && i >= objects {
                (objects..paths.len())
                    .find(|&j| ends(j) == ends(i))
                    .unwrap()
            } else {
                i
            }
        })
        .collect();
    let kept: Vec<usize> = (0..paths.len()).filter(|&i| class[i] == i).collect();
    let index = |i: usize| kept.iter().position(|&j| j == class[i]).unwrap() as u32;
    let find =
        |path: &[usize]| -> usize { (objects..paths.len()).find(|&j| paths[j] == path).unwrap() };
    let dom = kept.iter().map(|&i| ends(i).0).collect();
    let cod = kept.iter().map(|&i| ends(i).1).collect();
    let identity = (0..objects as u32).collect();
    ValidatedFinCat::from_fn(objects, dom, cod, identity, |f, g| {
        let (f, g) = (kept[f as usize], kept[g as usize]);
        if f < objects {
            return Some(index(g));
        }
        if g < objects {
            return Some(index(f));
        }
        let mut path = paths[f].clone();
        path.extend(&paths[g]);
        Some(index(find(&path)))
    })
    .unwrap()
}

/// The simple representation at `c`.
fn simple(reps: &Representations, c: usize) -> Representation {
    let cat = reps.category();
    let f = reps.field();
    let dims: Vec<usize> = (0..cat.object_count())
        .map(|d| usize::from(d == c))
        .collect();
    let maps = (0..cat.morphism_count() as u32)
        .map(|g| {
            let (a, b) = (cat.dom(g) as usize, cat.cod(g) as usize);
            if cat.is_identity(g) {
                f.identity_morphism(&dims[a])
            } else {
                f.zero_morphism(&dims[a], &dims[b]).unwrap()
            }
        })
        .collect();
    reps.representation(dims, maps).unwrap()
}

#[test]
fn global_dimensions_of_path_categories() {
    // `A_3`: 0 → 1 → 2, hereditary.
    let a3 = Representations::new(Arc::new(path_category(3, &[(0, 1), (1, 2)], false)), 3).unwrap();
    let simples: Vec<Representation> = (0..3).map(|c| simple(&a3, c)).collect();
    let mut ext1 = 0;
    for s in &simples {
        for t in &simples {
            let e = resolutions::ext_dimensions(&a3, s, t, 3).unwrap();
            assert_eq!(e[2..], [0, 0]);
            ext1 += e[1];
        }
    }
    assert_eq!(ext1, 2, "one extension per arrow");
    // The commutative square 0 → 1 → 3, 0 → 2 → 3: global dimension 2.
    let square = Representations::new(
        Arc::new(path_category(4, &[(0, 1), (0, 2), (1, 3), (2, 3)], true)),
        2,
    )
    .unwrap();
    assert_eq!(square.category().morphism_count(), 9);
    let simples: Vec<Representation> = (0..4).map(|c| simple(&square, c)).collect();
    let (mut ext1, mut ext2) = (0, 0);
    for s in &simples {
        for t in &simples {
            let e = resolutions::ext_dimensions(&square, s, t, 3).unwrap();
            assert_eq!(e[3], 0);
            ext1 += e[1];
            ext2 += e[2];
        }
    }
    assert_eq!((ext1, ext2), (4, 1));
}

#[test]
fn projectives_and_injectives() {
    let s3 = Representations::of_group(&group(3, &[&[1, 0, 2], &[1, 2, 0]]), 3, 100).unwrap();
    let k = s3.trivial();
    let p = s3.representable(0).unwrap();
    let i = s3.corepresentable_dual(0).unwrap();
    assert_eq!((p.dimension(), i.dimension()), (6, 6));
    for m in [&k, &p, &i] {
        let against_injective = resolutions::ext_dimensions(&s3, m, &i, 3).unwrap();
        assert_eq!(against_injective[1..], [0, 0, 0]);
        let from_projective = resolutions::ext_dimensions(&s3, &p, m, 3).unwrap();
        assert_eq!(from_projective[1..], [0, 0, 0]);
        // The covering maps are an epimorphism and a monomorphism.
        assert!(
            s3.is_epimorphism(&s3.epimorphism_from_projective(m).unwrap())
                .unwrap()
        );
        assert!(
            s3.is_monomorphism(&s3.monomorphism_into_injective(m).unwrap())
                .unwrap()
        );
    }
    // `Hom(P(c), M) ≅ M(c)` and `Hom(M, I(c)) ≅ M(c)^*` (dimensions).
    use caylex_cap::hom_structure::HasHomomorphismStructure;
    for m in [&k, &p, &i] {
        assert_eq!(s3.hom_structure_on_objects(&p, m).unwrap(), m.dims()[0]);
        assert_eq!(s3.hom_structure_on_objects(m, &i).unwrap(), m.dims()[0]);
    }
    // The minimal projective cover of the trivial module of `Z/2` at 2 is
    // the regular module.
    let z2 = Representations::of_group(&group(2, &[&[1, 0]]), 2, 10).unwrap();
    let cover = z2.epimorphism_from_projective(&z2.trivial()).unwrap();
    assert_eq!(z2.source(&cover).dimension(), 2);
}

#[test]
fn the_homomorphism_structure_satisfies_its_laws() {
    let z2 = Representations::of_group(&group(2, &[&[1, 0]]), 2, 10).unwrap();
    let objects = vec![
        z2.trivial(),
        z2.representable(0).unwrap(),
        z2.zero_object().unwrap(),
    ];
    check::homomorphism_structure(&z2, &objects, 1 << 12).unwrap();
    let a3 = Representations::new(Arc::new(path_category(3, &[(0, 1), (1, 2)], false)), 2).unwrap();
    let objects = vec![simple(&a3, 0), simple(&a3, 2), a3.representable(0).unwrap()];
    check::homomorphism_structure(&a3, &objects, 1 << 12).unwrap();
    // The listing has `p^{H(a, b)}` morphisms, each natural.
    for a in &objects {
        for b in &objects {
            for m in a3.morphisms(a, b, 1 << 12).unwrap() {
                assert!(a3.is_well_defined_morphism(&m));
            }
        }
    }
}

#[test]
fn derived_functors_are_functors() {
    let z2 = Representations::of_group(&group(2, &[&[1, 0]]), 2, 10).unwrap();
    let k = z2.trivial();
    let p = z2.representable(0).unwrap();
    // `ε: P → k`, its kernel `k → P`, and their composites.
    let epsilon = z2.epimorphism_from_projective(&k).unwrap();
    let regular = z2.source(&epsilon);
    assert_eq!(regular, p);
    let kernel = z2.kernel(&epsilon).unwrap();
    let iota = kernel.legs[0].clone();
    let m = MatrixCategory::new(2).unwrap();
    for n in 0..4 {
        let homology = LeftDerived::new(z2.colimit_functor(), n);
        let cohomology = RightDerived::new(z2.limit_functor(), n);
        for f in [&epsilon, &iota] {
            let id = z2.identity_morphism(&z2.source(f));
            assert_eq!(
                homology.apply_morphism(&id).unwrap(),
                m.identity_morphism(&homology.apply_object(&z2.source(f)).unwrap())
            );
            assert_eq!(
                cohomology.apply_morphism(&id).unwrap(),
                m.identity_morphism(&cohomology.apply_object(&z2.source(f)).unwrap())
            );
        }
        // `ι ; ε = 0`, so its image is zero; and the composite rule.
        let composite = z2.pre_compose(&iota, &epsilon).unwrap();
        let whole = homology.apply_morphism(&composite).unwrap();
        let parts = m
            .pre_compose(
                &homology.apply_morphism(&iota).unwrap(),
                &homology.apply_morphism(&epsilon).unwrap(),
            )
            .unwrap();
        assert_eq!(whole, parts);
        let whole = cohomology.apply_morphism(&composite).unwrap();
        let parts = m
            .pre_compose(
                &cohomology.apply_morphism(&iota).unwrap(),
                &cohomology.apply_morphism(&epsilon).unwrap(),
            )
            .unwrap();
        assert_eq!(whole, parts);
        // Projectives are acyclic for left derived functors, injectives for
        // right derived ones.
        if n > 0 {
            assert_eq!(homology.apply_object(&p).unwrap(), 0);
            let i = z2.corepresentable_dual(0).unwrap();
            assert_eq!(cohomology.apply_object(&i).unwrap(), 0);
        }
    }
    // `L_0 colim = colim` and `R^0 lim = lim` (right and left exact).
    for a in [&k, &p] {
        assert_eq!(
            LeftDerived::new(z2.colimit_functor(), 0)
                .apply_object(a)
                .unwrap(),
            z2.colimit_functor().apply_object(a).unwrap()
        );
        assert_eq!(
            RightDerived::new(z2.limit_functor(), 0)
                .apply_object(a)
                .unwrap(),
            z2.limit_functor().apply_object(a).unwrap()
        );
    }
}

#[test]
fn complexes_of_representations() {
    // The resolution of the trivial module of `Z/3` at 3 is periodic: its
    // homology is the trivial module at 0 and the cycles at the top, and
    // the short exact sequence `0 → k → P → P/k → 0` has an exact long
    // sequence.
    let z3 = Representations::of_group(&group(3, &[&[1, 2, 0]]), 3, 10).unwrap();
    let k = z3.trivial();
    let r = resolutions::projective_resolution(&z3, &k, 4).unwrap();
    let ch = r.complexes();
    assert_eq!(
        r.complex()
            .objects()
            .iter()
            .map(|o| o.dimension())
            .collect::<Vec<_>>(),
        vec![3, 3, 3, 3]
    );
    let h0 = ch.homology_object(r.complex(), 0).unwrap();
    assert_eq!(h0.dimension(), 1);
    for n in 1..3 {
        assert_eq!(ch.homology_object(r.complex(), n).unwrap().dimension(), 0);
    }
    // A short exact sequence of complexes concentrated in degree 0.
    let p = z3.representable(0).unwrap();
    let inj = z3.monomorphism_into_injective(&k).unwrap();
    let i = z3.range(&inj);
    let cokernel = caylex_cap::HasCokernels::cokernel(&z3, &inj).unwrap();
    let q = cokernel.legs[0].clone();
    let one = ChainComplexes::new(z3.clone(), 0, 1).unwrap();
    let (a, b, c) = (
        one.complex(vec![k.clone()], vec![]).unwrap(),
        one.complex(vec![i.clone()], vec![]).unwrap(),
        one.complex(vec![cokernel.vertex.clone()], vec![]).unwrap(),
    );
    let f = one.chain_map(&a, &b, vec![inj]).unwrap();
    let g = one.chain_map(&b, &c, vec![q]).unwrap();
    one.check_long_exact_sequence(&f, &g).unwrap();
    assert_eq!(p.dimension(), 3);
}
