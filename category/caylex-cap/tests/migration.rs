//! Data migration `Σ_F ⊣ Δ_F ⊣ Π_F` as functors between categories of
//! `C`-sets, by definition (functor axioms, naturality of the units and
//! counits, the triangle identities, the hom-set bijections by counting)
//! and on known values: along the inclusion `V: 1 → (E ⇉ V)`, `Σ_V S` is the
//! discrete graph on `S` and `Π_V S` the complete graph with loops (`S²`
//! edges); along `!: (E ⇉ V) → 1`, `Σ_! X` is the set of connected
//! components and `Π_! X` the set of loops.
use caylex_cap::functor::instances::Restriction;
use caylex_cap::migration::{
    LeftPushforward, PiCounit, PiUnit, RightPushforward, SigmaCounit, SigmaUnit,
};
use caylex_cap::{
    CSet, Category, Copresheaves, FiniteHomSets, Functor, NaturalTransformation, check,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

fn graphs_schema() -> Arc<ValidatedFinCat> {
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

fn point() -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::from_fn(1, vec![0], vec![0], vec![0], |_, _| Some(0)).unwrap())
}

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    let e = edges.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(c), vec![e, v], maps).unwrap())
}

fn set(c: &Arc<ValidatedFinCat>, n: usize) -> CSet {
    Arc::new(Copresheaf::new(Arc::clone(c), vec![n], vec![(0..n as u32).collect()]).unwrap())
}

/// Functor axioms, naturality, triangle identities and the hom-set
/// bijections of `Σ_F ⊣ Δ_F ⊣ Π_F`, on `C`-sets `xs` and `D`-sets `ys`.
fn adjunctions(along: &FinFunctor, xs: &[CSet], ys: &[CSet]) {
    let (sigma, pi, delta) = (
        LeftPushforward::new(along.clone()),
        RightPushforward::new(along.clone(), LIMIT),
        Restriction::new(along.clone()),
    );
    check::functor_axioms(&sigma, xs, LIMIT).unwrap();
    check::functor_axioms(&pi, xs, LIMIT).unwrap();
    let (cs, ds) = (
        sigma.source_category().clone(),
        sigma.range_category().clone(),
    );
    for x in xs {
        for y in ys {
            let left = ds
                .morphisms(&sigma.apply_object(x).unwrap(), y, LIMIT)
                .unwrap()
                .len();
            let middle = cs
                .morphisms(x, &delta.apply_object(y).unwrap(), LIMIT)
                .unwrap()
                .len();
            assert_eq!(left, middle, "Σ ⊣ Δ");
            let back = cs
                .morphisms(&delta.apply_object(y).unwrap(), x, LIMIT)
                .unwrap()
                .len();
            let right = ds
                .morphisms(y, &pi.apply_object(x).unwrap(), LIMIT)
                .unwrap()
                .len();
            assert_eq!(back, right, "Δ ⊣ Π");
        }
    }
    let (su, sc) = (
        SigmaUnit::new(along.clone()).unwrap(),
        SigmaCounit::new(along.clone()).unwrap(),
    );
    let (pu, pc) = (
        PiUnit::new(along.clone(), LIMIT).unwrap(),
        PiCounit::new(along.clone(), LIMIT).unwrap(),
    );
    check::naturality(&su, xs, LIMIT).unwrap();
    check::naturality(&sc, ys, LIMIT).unwrap();
    check::naturality(&pu, ys, LIMIT).unwrap();
    check::naturality(&pc, xs, LIMIT).unwrap();
    // Triangles: `Σ η ; ε Σ = id`, `η Δ ; Δ ε = id`, and for `Δ ⊣ Π`: `Δ η'
    // ; ε' Δ = id`, `η' Π ; Π ε' = id`.
    for x in xs {
        let sx = sigma.apply_object(x).unwrap();
        let t = ds
            .pre_compose(
                &sigma.apply_morphism(&su.component(x).unwrap()).unwrap(),
                &sc.component(&sx).unwrap(),
            )
            .unwrap();
        assert_eq!(t, ds.identity_morphism(&sx));
        let px = pi.apply_object(x).unwrap();
        let t = ds
            .pre_compose(
                &pu.component(&px).unwrap(),
                &pi.apply_morphism(&pc.component(x).unwrap()).unwrap(),
            )
            .unwrap();
        assert_eq!(t, ds.identity_morphism(&px));
    }
    for y in ys {
        let dy = delta.apply_object(y).unwrap();
        let t = cs
            .pre_compose(
                &su.component(&dy).unwrap(),
                &delta.apply_morphism(&sc.component(y).unwrap()).unwrap(),
            )
            .unwrap();
        assert_eq!(t, cs.identity_morphism(&dy));
        let t = cs
            .pre_compose(
                &delta.apply_morphism(&pu.component(y).unwrap()).unwrap(),
                &pc.component(&dy).unwrap(),
            )
            .unwrap();
        assert_eq!(t, cs.identity_morphism(&dy));
    }
}

#[test]
fn along_the_vertices() {
    let (g, one) = (graphs_schema(), point());
    let v = FinFunctor::new(Arc::clone(&one), Arc::clone(&g), vec![1], vec![1]).unwrap();
    let sets = [set(&one, 0), set(&one, 1), set(&one, 2)];
    let graphs = [
        graph(&g, 1, &[(0, 0)]),
        graph(&g, 2, &[(0, 1)]),
        graph(&g, 2, &[]),
    ];
    adjunctions(&v, &sets, &graphs);
    let (sigma, pi) = (
        LeftPushforward::new(v.clone()),
        RightPushforward::new(v, LIMIT),
    );
    let s3 = set(&one, 3);
    let discrete = sigma.apply_object(&s3).unwrap();
    assert_eq!((discrete.size(0), discrete.size(1)), (0, 3));
    let complete = pi.apply_object(&s3).unwrap();
    assert_eq!((complete.size(0), complete.size(1)), (9, 3));
}

#[test]
fn to_the_point() {
    let (g, one) = (graphs_schema(), point());
    let bang = FinFunctor::new(
        Arc::clone(&g),
        Arc::clone(&one),
        vec![0, 0],
        vec![0, 0, 0, 0],
    )
    .unwrap();
    let graphs = [
        graph(&g, 1, &[(0, 0)]),
        graph(&g, 2, &[(0, 1)]),
        graph(&g, 3, &[(0, 1), (2, 2)]),
    ];
    let sets = [set(&one, 0), set(&one, 1), set(&one, 2)];
    adjunctions(&bang, &graphs, &sets);
    let (sigma, pi) = (
        LeftPushforward::new(bang.clone()),
        RightPushforward::new(bang, LIMIT),
    );
    // Two components and one loop; then four components, two loops.
    let x = graph(&g, 3, &[(0, 1), (2, 2)]);
    assert_eq!(sigma.apply_object(&x).unwrap().size(0), 2);
    assert_eq!(pi.apply_object(&x).unwrap().size(0), 1);
    let y = graph(&g, 5, &[(0, 0), (1, 2), (3, 3)]);
    assert_eq!(sigma.apply_object(&y).unwrap().size(0), 4);
    assert_eq!(pi.apply_object(&y).unwrap().size(0), 2);
    let _ = Copresheaves::new(g);
}
