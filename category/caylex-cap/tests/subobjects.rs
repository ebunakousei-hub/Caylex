//! Subobjects: the subobject classifier of `C`-sets by definition (graphs,
//! the arrow `0 → 1`, a cyclic group and an idempotent monoid), the shape of
//! `Ω` for graphs (2 vertices, 5 edges), and the Heyting algebra of
//! subobjects of finite sets (Boolean) and of graphs (not Boolean: `¬¬m ≠
//! m`) against every subobject.
use caylex_cap::{
    CSet, Category, Copresheaves, FinMap, FinSets, FiniteHomSets, HasSubobjectClassifier,
    HasSubobjectLattice, NaturalMap, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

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

fn representables(category: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    (0..category.object_count() as u32)
        .map(|a| Arc::new(Copresheaf::representable(Arc::clone(category), a)))
        .collect()
}

/// Every subobject of `x`, as the subobjects of its morphisms to `Ω`.
fn all_subobjects(csets: &Copresheaves, x: &CSet) -> Vec<NaturalMap> {
    let omega = csets.subobject_classifier().unwrap();
    csets
        .morphisms(x, &omega, LIMIT)
        .unwrap()
        .iter()
        .map(|chi| csets.subobject(chi).unwrap())
        .collect()
}

#[test]
fn omega_of_graphs() {
    let csets = Copresheaves::new(graphs());
    let omega = csets.subobject_classifier().unwrap();
    // Edges: the cosieves on `E`, `∅, {s}, {t}, {s, t}, {id, s, t}`;
    // vertices: `∅` and `{id}`.
    assert_eq!(omega.sizes(), &[5, 2]);
    let truth = csets.truth_morphism().unwrap();
    assert_eq!(csets.range(&truth), omega);
}

#[test]
fn classifiers_by_definition() {
    let g = graphs();
    let objects = vec![
        graph(&g, 1, vec![0], vec![0]),
        graph(&g, 2, vec![0], vec![1]),
        graph(&g, 2, vec![], vec![]),
        graph(&g, 2, vec![0, 1], vec![1, 0]),
    ];
    let csets = Copresheaves::new(Arc::clone(&g));
    check::subobject_classifier(&csets, &objects, &representables(&g), LIMIT).unwrap();

    let arrow = Arc::new(ValidatedFinCat::preorder(2, |a, b| a <= b).unwrap());
    let csets = Copresheaves::new(Arc::clone(&arrow));
    let objects = representables(&arrow);
    check::subobject_classifier(&csets, &objects, &objects, LIMIT).unwrap();

    // A group: every cosieve is empty or everything, so `Ω = 2` with the
    // trivial action. An idempotent `e`: the cosieves on the object are `∅`,
    // `{e}` and `{1, e}`.
    let cyclic = ValidatedFinCat::monoid(
        &(0..3)
            .map(|a| (0..3).map(|b| (a + b) % 3).collect())
            .collect::<Vec<_>>(),
        0,
    )
    .unwrap();
    let idempotent = ValidatedFinCat::monoid(&[vec![0, 0], vec![0, 1]], 1).unwrap();
    for (monoid, size) in [(cyclic, 2), (idempotent, 3)] {
        let monoid = Arc::new(monoid);
        let csets = Copresheaves::new(Arc::clone(&monoid));
        assert_eq!(csets.subobject_classifier().unwrap().sizes(), &[size]);
        let objects = representables(&monoid);
        check::subobject_classifier(&csets, &objects, &objects, LIMIT).unwrap();
    }
}

/// The subsets of `0..4`, all of them: a Boolean algebra.
#[test]
fn subsets_are_boolean() {
    let n = 4;
    let subsets: Vec<FinMap> = FinSets
        .morphisms(&n, &2, LIMIT)
        .unwrap()
        .iter()
        .map(|chi| FinSets.subobject(chi).unwrap())
        .collect();
    assert_eq!(subsets.len(), 16);
    check::subobject_lattice(&FinSets, &subsets, LIMIT).unwrap();
    for m in &subsets {
        let twice = FinSets
            .pseudo_complement_subobject(&FinSets.pseudo_complement_subobject(m).unwrap())
            .unwrap();
        assert_eq!(&twice, m);
    }
}

/// The subgraphs of an edge, of a loop with a second vertex, and of a
/// 2-cycle: Heyting algebras; for the two vertices of an edge, `¬m` is
/// empty, so `¬¬m` is the whole edge.
#[test]
fn subgraphs_form_a_heyting_algebra() {
    let g = graphs();
    let csets = Copresheaves::new(Arc::clone(&g));
    for x in [
        graph(&g, 2, vec![0], vec![1]),
        graph(&g, 2, vec![0], vec![0]),
        graph(&g, 2, vec![0, 1], vec![1, 0]),
    ] {
        let subs = all_subobjects(&csets, &x);
        check::subobject_lattice(&csets, &subs, LIMIT).unwrap();
    }
    let edge = graph(&g, 2, vec![0], vec![1]);
    let subs = all_subobjects(&csets, &edge);
    // The subgraph with both vertices and no edge.
    let vertices = subs
        .iter()
        .find(|m| csets.source(m).sizes() == [0, 2])
        .unwrap()
        .clone();
    let not = csets.pseudo_complement_subobject(&vertices).unwrap();
    assert_eq!(csets.source(&not).sizes(), &[0, 0]);
    let not_not = csets.pseudo_complement_subobject(&not).unwrap();
    assert_eq!(csets.source(&not_not).sizes(), &[1, 2]);
    assert!(!csets.is_subobject_contained(&not_not, &vertices).unwrap());
    // Not a monomorphism.
    let to_point = csets
        .morphisms(&edge, &graph(&g, 1, vec![0], vec![0]), LIMIT)
        .unwrap();
    assert!(csets.classifying_morphism(&to_point[0]).is_err());
}
