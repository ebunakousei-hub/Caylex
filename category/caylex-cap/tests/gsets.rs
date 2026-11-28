//! The category of finite `G`-sets of a permutation group, by definition:
//! the category axioms; every finite limit and colimit against test objects
//! that detect isomorphisms (the regular `G`-set for limits, `Ω^G` for
//! colimits); the topos structure (exponentials by the tensor–hom
//! adjunction, the subobject classifier, the Boolean algebra of
//! subobjects); and the group theory (orbits and stabilizers against the
//! orbit–stabilizer theorem, coset spaces, `|Hom(H\G, X)| = |X^H|`,
//! Burnside's lemma, isomorphism, restriction and induction with Frobenius
//! reciprocity and the triangle identities).
use caylex_bsgs::PermutationGroup;
use caylex_cap::gsets::{Induction, InductionCounit, InductionUnit, Restriction};
use caylex_cap::{
    CartesianClosed, CartesianMonoidal, Category, Error, FiniteHomSets, Functor, GSet, GSets,
    HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasSubobjectClassifier,
    IsomorphismTests, NaturalTransformation, check,
};
use caylex_permutation::Permutation;

const LIMIT: usize = 1 << 16;

fn cycle(n: usize, c: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[c]).unwrap()
}

/// `S_3 = ⟨(0 1), (0 1 2)⟩`.
fn s3() -> GSets {
    GSets::new(3, vec![cycle(3, &[0, 1]), cycle(3, &[0, 1, 2])]).unwrap()
}

fn trivial_subgroup(n: usize) -> PermutationGroup {
    PermutationGroup::new(n, vec![]).unwrap()
}

/// The regular `G`-set (the cosets of the trivial subgroup), which detects
/// isomorphisms for limits (`Hom(G, X) ≅ X`), and `Ω^G`, which detects
/// them for colimits (`Hom(X, Ω^G) ≅ Hom(X × G, Ω)`, the subsets of `X`).
fn tests(g: &GSets) -> (Vec<GSet>, Vec<GSet>) {
    let (regular, _) = g
        .coset_space(&trivial_subgroup(g.group().degree()), LIMIT)
        .unwrap();
    let omega = g.subobject_classifier().unwrap();
    let power = g.exponential(&regular, &omega).unwrap();
    (vec![regular], vec![power])
}

#[test]
fn actions_are_checked() {
    let g = s3();
    // `(0 1) ↦ id`, `(0 1 2) ↦ (0 1)`: not a homomorphism (`(0 1 2)` has
    // order 3).
    let bad = g.gset(
        2,
        vec![Permutation::identity(2).unwrap(), cycle(2, &[0, 1])],
    );
    assert!(matches!(bad, Err(Error::FinCat(_))));
    // The sign action on 2 points is one.
    let sign = g
        .gset(
            2,
            vec![cycle(2, &[0, 1]), Permutation::identity(2).unwrap()],
        )
        .unwrap();
    // A map that is not equivariant.
    let natural = g.natural();
    assert!(matches!(
        g.equivariant(&natural, &sign, vec![0, 0, 1]),
        Err(Error::NotWellDefined(_))
    ));
    // The sign `G`-set has no fixed point, so there is no map from the
    // point.
    let point = g.trivial(1).unwrap();
    assert_eq!(g.morphisms(&point, &sign, LIMIT).unwrap().len(), 0);
}

#[test]
fn limits_and_colimits_by_definition() {
    let g = s3();
    let (for_limits, for_colimits) = tests(&g);
    let natural = g.natural();
    let sign = g
        .gset(
            2,
            vec![cycle(2, &[0, 1]), Permutation::identity(2).unwrap()],
        )
        .unwrap();
    let point = g.trivial(1).unwrap();
    let objects = [point.clone(), sign.clone(), natural.clone()];
    check::category_axioms(&g, &objects, LIMIT).unwrap();
    check::terminal_object(&g, &for_limits, LIMIT).unwrap();
    check::initial_object(&g, &for_colimits, LIMIT).unwrap();
    for factors in [
        vec![],
        vec![natural.clone()],
        vec![natural.clone(), sign.clone()],
    ] {
        check::direct_product(&g, &factors, &for_limits, LIMIT).unwrap();
        check::coproduct(&g, &factors, &for_colimits, LIMIT).unwrap();
    }
    // The two maps `natural × natural → natural`: the projections.
    let product = g
        .direct_product(&[natural.clone(), natural.clone()])
        .unwrap();
    let projections = product.legs.clone();
    check::equalizer(&g, &projections, &for_limits, LIMIT).unwrap();
    check::coequalizer(&g, &projections, &for_colimits, LIMIT).unwrap();
    // The equalizer is the diagonal (3 points), the coequalizer one point.
    assert_eq!(g.equalizer(&projections).unwrap().vertex.size(), 3);
    assert_eq!(g.coequalizer(&projections).unwrap().vertex.size(), 1);
    // The fiber product of `natural → point ← sign` (the product), and the
    // pushout of the two projections of `natural × natural`.
    let to_point = |a: &GSet| g.morphisms(a, &point, LIMIT).unwrap().remove(0);
    let cospan = [to_point(&natural), to_point(&sign)];
    check::fiber_product(&g, &cospan, &for_limits, LIMIT).unwrap();
    let span = projections.clone();
    check::pushout(&g, &span, &for_colimits, LIMIT).unwrap();
    // Images and isomorphism tests.
    let first = &projections[0];
    assert!(g.is_epimorphism(first).unwrap());
    assert!(!g.is_monomorphism(first).unwrap());
    let swap = g.morphisms(&sign, &sign, LIMIT).unwrap();
    assert_eq!(swap.len(), 2);
    for f in &swap {
        assert!(g.is_isomorphism(f).unwrap());
        let inv = g.inverse(f).unwrap();
        assert_eq!(g.pre_compose(f, &inv).unwrap(), g.identity_morphism(&sign));
    }
    let _ = g.coproduct(&[sign]).unwrap();
}

#[test]
fn a_topos() {
    let g = s3();
    let (for_limits, _) = tests(&g);
    let natural = g.natural();
    let sign = g
        .gset(
            2,
            vec![cycle(2, &[0, 1]), Permutation::identity(2).unwrap()],
        )
        .unwrap();
    let point = g.trivial(1).unwrap();
    let objects = [point, sign.clone(), natural.clone()];
    // The exponential by the tensor–hom adjunction of the cartesian
    // structure.
    check::closed_monoidal_axioms(&CartesianMonoidal(g.clone()), &objects[..2], LIMIT).unwrap();
    check::closed_monoidal_axioms(
        &CartesianMonoidal(g.clone()),
        &[sign.clone(), natural.clone()],
        LIMIT,
    )
    .unwrap();
    // `natural^natural` has 27 maps, on which `S_3` acts by conjugation.
    // Its points fixed by `S_3` (the maps from the point) are the
    // equivariant self-maps of `natural`: `x ↦ f(x)` with `Stab(x) ⊆
    // Stab(f(x))`, so `f(x) = x`, the identity alone.
    let exp = g.exponential(&natural, &natural).unwrap();
    assert_eq!(exp.size(), 27);
    let point = g.trivial(1).unwrap();
    assert_eq!(g.morphisms(&point, &exp, LIMIT).unwrap().len(), 1);
    check::subobject_classifier(&g, &objects, &for_limits, LIMIT).unwrap();
    // The subobjects of `natural ⊔ sign`: unions of orbits, 4 of them.
    let sum = g.coproduct(&[natural, sign]).unwrap().vertex;
    let omega = g.subobject_classifier().unwrap();
    let chis = g.morphisms(&sum, &omega, LIMIT).unwrap();
    assert_eq!(chis.len(), 4);
    let subobjects: Vec<_> = chis.iter().map(|chi| g.subobject(chi).unwrap()).collect();
    check::subobject_lattice(&g, &subobjects, LIMIT).unwrap();
}

#[test]
fn orbits_stabilizers_and_cosets() {
    let g = s3();
    let natural = g.natural();
    assert!(g.is_transitive(&natural).unwrap());
    let stab = g.stabilizer(&natural, 2).unwrap();
    // Orbit–stabilizer: |G| = |orbit| · |Stab|.
    assert_eq!(stab.order().to_string(), "2");
    let (cosets, reps) = g.coset_space(&stab, LIMIT).unwrap();
    assert_eq!(cosets.size(), 3);
    assert!(reps[0].is_identity());
    let iso = g
        .isomorphism(&cosets, &natural)
        .unwrap()
        .expect("Stab(2)\\S_3 ≅ the natural action");
    assert!(g.is_isomorphism(&iso).unwrap());
    let map = g.orbit_map(&natural, 2, LIMIT).unwrap();
    assert!(g.is_isomorphism(&map).unwrap());
    // `natural × natural`: two orbits (the diagonal and its complement).
    let pairs = g
        .direct_product(&[natural.clone(), natural.clone()])
        .unwrap()
        .vertex;
    let orbits = g.orbit_decomposition(&pairs).unwrap();
    assert_eq!(orbits.len(), 2);
    let sizes: Vec<usize> = orbits.iter().map(|o| o.points.len()).collect();
    assert_eq!(sizes, vec![3, 6]);
    for o in &orbits {
        // |orbit| · |Stab| = 6.
        let stab: u128 = o.stabilizer.order().to_u128().unwrap();
        assert_eq!(o.points.len() as u128 * stab, 6);
    }
    assert_eq!(g.burnside_orbit_count(&pairs, LIMIT).unwrap(), 2);
    let triples = g
        .direct_product(&[natural.clone(), natural.clone(), natural.clone()])
        .unwrap()
        .vertex;
    assert_eq!(
        g.burnside_orbit_count(&triples, LIMIT).unwrap(),
        g.orbits(&triples).unwrap().len()
    );
    // `|Hom(H\G, X)| = |X^H|` (an equivariant map from `H\G` is the image
    // of the coset `H`, a point fixed by `H`).
    let subgroups = [trivial_subgroup(3), stab.clone(), g.group().group().clone()];
    for h in &subgroups {
        let (space, _) = g.coset_space(h, LIMIT).unwrap();
        for x in [&natural, &pairs, &triples] {
            assert_eq!(
                g.morphisms(&space, x, LIMIT).unwrap().len(),
                g.fixed_points(x, h).unwrap().len()
            );
        }
    }
    assert_eq!(g.marks(&natural, &subgroups).unwrap(), vec![3, 1, 0]);
    // The natural action and three fixed points are not isomorphic.
    assert!(
        g.isomorphism(&natural, &g.trivial(3).unwrap())
            .unwrap()
            .is_none()
    );
    // `H` not a subgroup of `G`.
    let not_in = PermutationGroup::new(3, vec![cycle(3, &[0, 1])]).unwrap();
    let c3 = GSets::new(3, vec![cycle(3, &[0, 1, 2])]).unwrap();
    assert!(matches!(
        c3.coset_space(&not_in, LIMIT),
        Err(Error::NotWellDefined(_))
    ));
}

/// Induction and restriction along `C_2 = ⟨(0 1)⟩ ≤ S_3`: functors,
/// Frobenius reciprocity `Hom_G(Ind X, Y) ≅ Hom_K(X, Res Y)` (counted), the
/// unit and counit natural, and the triangle identities.
#[test]
fn induction_and_restriction() {
    let g = s3();
    let k = GSets::new(3, vec![cycle(3, &[0, 1])]).unwrap();
    let res = Restriction::new(&g, &k).unwrap();
    let ind = Induction::new(&k, &g, LIMIT).unwrap();
    assert_eq!(ind.representatives().len(), 3);
    let k_objects = [
        k.trivial(1).unwrap(),
        k.gset(2, vec![cycle(2, &[0, 1])]).unwrap(),
        k.natural(),
    ];
    let sign = g
        .gset(
            2,
            vec![cycle(2, &[0, 1]), Permutation::identity(2).unwrap()],
        )
        .unwrap();
    let g_objects = [g.trivial(1).unwrap(), sign, g.natural()];
    check::functor_axioms(&res, &g_objects, LIMIT).unwrap();
    check::functor_axioms(&ind, &k_objects, LIMIT).unwrap();
    for x in &k_objects {
        for y in &g_objects {
            let left = g
                .morphisms(&ind.apply_object(x).unwrap(), y, LIMIT)
                .unwrap()
                .len();
            let right = k
                .morphisms(x, &res.apply_object(y).unwrap(), LIMIT)
                .unwrap()
                .len();
            assert_eq!(left, right);
        }
    }
    // `Ind` of the point is `K\G`, the natural action of `S_3`.
    let ind_point = ind.apply_object(&k.trivial(1).unwrap()).unwrap();
    assert!(g.isomorphism(&ind_point, &g.natural()).unwrap().is_some());
    let unit = InductionUnit::new(ind.clone(), res.clone()).unwrap();
    let counit = InductionCounit::new(res.clone(), ind.clone()).unwrap();
    check::naturality(&unit, &k_objects, LIMIT).unwrap();
    check::naturality(&counit, &g_objects, LIMIT).unwrap();
    // Triangle identities: `Ind η ; ε Ind = id` and `η Res ; Res ε = id`.
    for x in &k_objects {
        let left = g
            .pre_compose(
                &ind.apply_morphism(&unit.component(x).unwrap()).unwrap(),
                &counit.component(&ind.apply_object(x).unwrap()).unwrap(),
            )
            .unwrap();
        assert_eq!(left, g.identity_morphism(&ind.apply_object(x).unwrap()));
    }
    for y in &g_objects {
        let right = k
            .pre_compose(
                &unit.component(&res.apply_object(y).unwrap()).unwrap(),
                &res.apply_morphism(&counit.component(y).unwrap()).unwrap(),
            )
            .unwrap();
        assert_eq!(right, k.identity_morphism(&res.apply_object(y).unwrap()));
    }
}

/// A larger group, never listed: `S_6` acting on the 2-subsets of 6 points
/// (15 of them), with the stabilizer of a 2-subset of order 48.
#[test]
fn a_larger_group_without_listing() {
    let g = GSets::new(6, vec![cycle(6, &[0, 1]), cycle(6, &[0, 1, 2, 3, 4, 5])]).unwrap();
    // The stabilizer of the set {0, 1}: `⟨(0 1), (2 3), (2 3 4 5)⟩`.
    let h = PermutationGroup::new(
        6,
        vec![
            cycle(6, &[0, 1]),
            cycle(6, &[2, 3]),
            cycle(6, &[2, 3, 4, 5]),
        ],
    )
    .unwrap();
    let (space, _) = g.coset_space(&h, LIMIT).unwrap();
    assert_eq!(space.size(), 15);
    assert_eq!(g.stabilizer(&space, 0).unwrap().order().to_string(), "48");
    // The action on pairs of 2-subsets has 3 orbits (equal, meeting in a
    // point, disjoint).
    let pairs = g
        .direct_product(&[space.clone(), space.clone()])
        .unwrap()
        .vertex;
    assert_eq!(g.orbits(&pairs).unwrap().len(), 3);
    // `End(H\G) ≅ (H\G)^H`: the 2-subsets fixed by the stabilizer of
    // `{0, 1}` are `{0, 1}` alone, so the identity is the only one.
    let end = g.morphisms(&space, &space, LIMIT).unwrap();
    assert_eq!(end.len(), 1);
}
