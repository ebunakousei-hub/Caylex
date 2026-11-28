//! The Catlab-style features on graphs (`C`-sets over `E ⇉ V`): the
//! constrained homomorphism search against independent answers (the
//! unconstrained listing filtered by each constraint, the chromatic
//! polynomial, paths into cycles); double-pushout rewriting (the gluing
//! conditions, the pushout complement square being a pushout, deletion,
//! addition and merging); and the exponentials of `C`-sets by the
//! tensor–hom adjunction.
use caylex_cap::homsearch::{self, SearchOptions};
use caylex_cap::rewriting::{self, Rule};
use caylex_cap::{
    CSet, CartesianClosed, CartesianMonoidal, Category, Copresheaves, Error, FiniteHomSets,
    HasCoproducts, HasDirectProducts, HasPushouts, HasTerminalObject, IsomorphismTests, NaturalMap,
    check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

/// `E ⇉ V`: objects `0 = E`, `1 = V`; morphisms `0 = id_E`, `1 = id_V`, `2
/// = src`, `3 = tgt`.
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

fn map(x: &CSet, y: &CSet, edges: Vec<u32>, vertices: Vec<u32>) -> NaturalMap {
    NaturalMap::new(Arc::clone(x), Arc::clone(y), vec![edges, vertices]).unwrap()
}

/// The symmetric digraph of an undirected graph (both directions).
fn symmetric(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let both: Vec<_> = edges.iter().flat_map(|&(a, b)| [(a, b), (b, a)]).collect();
    graph(c, v, &both)
}

fn injective(images: &[u32]) -> bool {
    let mut seen = std::collections::HashSet::new();
    images.iter().all(|x| seen.insert(*x))
}
fn surjective(images: &[u32], size: usize) -> bool {
    let set: std::collections::HashSet<_> = images.iter().collect();
    set.len() == size
}

#[test]
fn constrained_search_agrees_with_filtered_listing() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let shapes = [
        graph(&c, 2, &[(0, 1)]),
        graph(&c, 3, &[(0, 1), (1, 2)]),
        graph(&c, 3, &[(0, 1), (1, 2), (2, 0)]),
        graph(&c, 2, &[(0, 0), (0, 1), (1, 0)]),
        graph(&c, 3, &[]),
        graph(&c, 1, &[(0, 0)]),
    ];
    for x in &shapes {
        for y in &shapes {
            let all = graphs.morphisms(x, y, LIMIT).unwrap();
            let found =
                homsearch::homomorphisms(&graphs, x, y, &SearchOptions::default(), LIMIT).unwrap();
            assert_eq!(found.len(), all.len());
            for (options, keep) in [
                (
                    SearchOptions::monic(),
                    (|m: &NaturalMap, _y: &CSet| m.components().iter().all(|c| injective(c)))
                        as fn(&NaturalMap, &CSet) -> bool,
                ),
                (SearchOptions::epic(), |m: &NaturalMap, y: &CSet| {
                    m.components()
                        .iter()
                        .enumerate()
                        .all(|(a, c)| surjective(c, y.size(a as u32)))
                }),
                (SearchOptions::iso(), |m: &NaturalMap, y: &CSet| {
                    m.components()
                        .iter()
                        .enumerate()
                        .all(|(a, c)| injective(c) && surjective(c, y.size(a as u32)))
                }),
            ] {
                let expected: Vec<_> = all.iter().filter(|m| keep(m, y)).cloned().collect();
                let got = homsearch::homomorphisms(&graphs, x, y, &options, LIMIT).unwrap();
                assert_eq!(got.len(), expected.len());
                for m in &got {
                    assert!(expected.contains(m));
                }
                assert_eq!(
                    homsearch::is_homomorphic(&graphs, x, y, &options).unwrap(),
                    !expected.is_empty()
                );
            }
            // A prescribed vertex image.
            if x.size(1) > 0 && y.size(1) > 0 {
                let options = SearchOptions::default().with_initial(1, 0, 0);
                let expected = all.iter().filter(|m| m.components()[1][0] == 0).count();
                assert_eq!(
                    homsearch::homomorphisms(&graphs, x, y, &options, LIMIT)
                        .unwrap()
                        .len(),
                    expected
                );
            }
        }
    }
}

#[test]
fn known_counts() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    // 3-colourings of the 5-cycle: P(C_5, 3) = 2^5 − 2 = 30.
    let c5 = symmetric(&c, 5, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]);
    let k3 = symmetric(&c, 3, &[(0, 1), (1, 2), (2, 0)]);
    let found =
        homsearch::homomorphisms(&graphs, &c5, &k3, &SearchOptions::default(), LIMIT).unwrap();
    assert_eq!(found.len(), 30);
    // Not 2-colourable.
    let k2 = symmetric(&c, 2, &[(0, 1)]);
    assert!(!homsearch::is_homomorphic(&graphs, &c5, &k2, &SearchOptions::default()).unwrap());
    // A directed path with 4 edges into the directed 7-cycle: 7 maps, all
    // monic; into the 3-cycle, 3 maps, none monic.
    let path = graph(&c, 5, &[(0, 1), (1, 2), (2, 3), (3, 4)]);
    let cycle = |n: u32| {
        graph(
            &c,
            n as usize,
            &(0..n).map(|i| (i, (i + 1) % n)).collect::<Vec<_>>(),
        )
    };
    let c7 = cycle(7);
    assert_eq!(
        homsearch::homomorphisms(&graphs, &path, &c7, &SearchOptions::monic(), LIMIT)
            .unwrap()
            .len(),
        7
    );
    let c3 = cycle(3);
    assert_eq!(
        homsearch::homomorphisms(&graphs, &path, &c3, &SearchOptions::default(), LIMIT)
            .unwrap()
            .len(),
        3
    );
    assert!(!homsearch::is_homomorphic(&graphs, &path, &c3, &SearchOptions::monic()).unwrap());
    // An isomorphism between relabelled graphs, and none between the
    // directed 6-cycle and two directed 3-cycles.
    let relabelled = graph(&c, 5, &[(4, 2), (2, 0), (0, 3), (3, 1)]);
    assert!(
        homsearch::isomorphism(&graphs, &path, &relabelled)
            .unwrap()
            .is_some()
    );
    let c6 = cycle(6);
    let two = graph(&c, 6, &[(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]);
    assert!(
        homsearch::isomorphism(&graphs, &c6, &two)
            .unwrap()
            .is_none()
    );
    // Too many results.
    assert_eq!(
        homsearch::homomorphisms(&graphs, &c5, &k3, &SearchOptions::default(), 10).unwrap_err(),
        Error::LimitExceeded { limit: 10 }
    );
    // Initial values out of range.
    assert!(matches!(
        homsearch::homomorphism(
            &graphs,
            &c5,
            &k3,
            &SearchOptions::default().with_initial(1, 9, 0)
        ),
        Err(Error::OutOfRange { .. })
    ));
}

/// Whether `K –k→ D –d→ G` and `K –l→ L –m→ G` form a pushout: the
/// comparison from the computed pushout of `D ← K → L` to `G` is an
/// isomorphism.
fn is_pushout(
    c: &Copresheaves,
    l: &NaturalMap,
    m: &NaturalMap,
    k: &NaturalMap,
    d: &NaturalMap,
) -> bool {
    let diagram = [k.clone(), l.clone()];
    let po = c.pushout(&diagram).unwrap();
    let u = c
        .universal_morphism_from_pushout(&diagram, &po, &[d.clone(), m.clone()])
        .unwrap();
    c.is_isomorphism(&u).unwrap()
}

#[test]
fn double_pushout_rewriting() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    // Delete an edge: L = one edge, K = R = its two vertices.
    let edge = graph(&c, 2, &[(0, 1)]);
    let two = graph(&c, 2, &[]);
    let l = map(&two, &edge, vec![], vec![0, 1]);
    let id = graphs.identity_morphism(&two);
    let delete_edge = Rule::new(&graphs, l.clone(), id.clone()).unwrap();
    let triangle = graph(&c, 3, &[(0, 1), (1, 2), (2, 0)]);
    let matches = rewriting::matches(&graphs, &delete_edge, &triangle, LIMIT).unwrap();
    assert_eq!(matches.len(), 3);
    for m in &matches {
        let r = rewriting::rewrite_match(&graphs, &delete_edge, m).unwrap();
        assert_eq!((r.result.size(0), r.result.size(1)), (2, 3));
        assert!(is_pushout(
            &graphs,
            &l,
            m,
            &r.interface_into_context,
            &r.context_into_target
        ));
    }

    // Delete a vertex: L = one vertex, K = R = empty. A vertex with edges
    // dangles; an isolated one is deleted.
    let vertex = graph(&c, 1, &[]);
    let empty = graph(&c, 0, &[]);
    let lv = map(&empty, &vertex, vec![], vec![]);
    let delete_vertex = Rule::new(&graphs, lv.clone(), graphs.identity_morphism(&empty)).unwrap();
    let m = map(&vertex, &triangle, vec![], vec![0]);
    assert_eq!(
        rewriting::gluing_conditions(&graphs, &lv, &m).unwrap(),
        Some("dangling: an element that is kept maps to one the rule deletes")
    );
    assert!(
        rewriting::matches(&graphs, &delete_vertex, &triangle, LIMIT)
            .unwrap()
            .is_empty()
    );
    let with_isolated = graph(&c, 4, &[(0, 1), (1, 2), (2, 0)]);
    let (m, r) = rewriting::rewrite(&graphs, &delete_vertex, &with_isolated, LIMIT)
        .unwrap()
        .unwrap();
    assert_eq!(m.components()[1], vec![3]);
    assert_eq!((r.result.size(0), r.result.size(1)), (3, 3));
    assert!(
        homsearch::isomorphism(&graphs, &r.result, &triangle)
            .unwrap()
            .is_some()
    );

    // Identification: keep vertex 0 of two vertices, delete vertex 1; a
    // match identifying them fails, a monic one does not.
    let one = graph(&c, 1, &[]);
    let keep_first = map(&one, &two, vec![], vec![0]);
    let rule = Rule::new(&graphs, keep_first.clone(), graphs.identity_morphism(&one)).unwrap();
    let points = graph(&c, 2, &[]);
    let identify = map(&two, &points, vec![], vec![0, 0]);
    assert_eq!(
        rewriting::gluing_conditions(&graphs, &keep_first, &identify).unwrap(),
        Some("identification: the match identifies an element the rule deletes")
    );
    assert!(matches!(
        rewriting::pushout_complement(&graphs, &keep_first, &identify),
        Err(Error::NotWellDefined(_))
    ));
    let (_, r) = rewriting::rewrite(&graphs, &rule, &points, LIMIT)
        .unwrap()
        .unwrap();
    assert_eq!(r.result.size(1), 1);

    // Add a loop: L = K = a vertex, R = a vertex with a loop.
    let looped = graph(&c, 1, &[(0, 0)]);
    let add_loop = Rule::new(
        &graphs,
        graphs.identity_morphism(&one),
        map(&one, &looped, vec![], vec![0]),
    )
    .unwrap();
    let (_, r) = rewriting::rewrite(&graphs, &add_loop, &triangle, LIMIT)
        .unwrap()
        .unwrap();
    assert_eq!((r.result.size(0), r.result.size(1)), (4, 3));

    // Merge two vertices: L = K = two vertices, R = one vertex.
    let merge = Rule::new(
        &graphs,
        graphs.identity_morphism(&two),
        map(&two, &one, vec![], vec![0, 0]),
    )
    .unwrap();
    let path = graph(&c, 3, &[(0, 1), (1, 2)]);
    let m = map(&two, &path, vec![], vec![0, 2]);
    let r = rewriting::rewrite_match(&graphs, &merge, &m).unwrap();
    // The path 0 → 1 → 2 with 0 and 2 merged: a 2-cycle on two vertices.
    assert!(
        homsearch::isomorphism(&graphs, &r.result, &graph(&c, 2, &[(0, 1), (1, 0)]))
            .unwrap()
            .is_some()
    );

    // A rule whose left leg is not monic is refused.
    assert_eq!(
        Rule::new(&graphs, map(&two, &one, vec![], vec![0, 0]), id).unwrap_err(),
        Error::NotMonomorphism
    );
}

#[test]
fn exponentials_of_graphs() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let objects = [
        graph(&c, 1, &[]),
        graph(&c, 1, &[(0, 0)]),
        graph(&c, 2, &[(0, 1)]),
    ];
    check::closed_monoidal_axioms(&CartesianMonoidal(graphs.clone()), &objects, LIMIT).unwrap();
    // `B^1 ≅ B` and `B^0 ≅ 1`.
    let one = graphs.terminal_object().unwrap();
    let zero = graphs.coproduct(&[]).unwrap().vertex;
    for b in &objects {
        let exp = graphs.exponential(&one, b).unwrap();
        assert!(homsearch::isomorphism(&graphs, &exp, b).unwrap().is_some());
        let exp0 = graphs.exponential(&zero, b).unwrap();
        assert!(
            homsearch::isomorphism(&graphs, &exp0, &one)
                .unwrap()
                .is_some()
        );
    }
    // `|Hom(X × A, B)| = |Hom(X, B^A)|` on more graphs.
    let more = [
        graph(&c, 2, &[(0, 1), (1, 0)]),
        graph(&c, 3, &[(0, 1), (1, 2)]),
    ];
    for x in &more {
        for a in &more {
            for b in &objects {
                let xa = graphs
                    .direct_product(&[Arc::clone(x), Arc::clone(a)])
                    .unwrap()
                    .vertex;
                let left = graphs.morphisms(&xa, b, LIMIT).unwrap().len();
                let exp = graphs.exponential(a, b).unwrap();
                let right = graphs.morphisms(x, &exp, LIMIT).unwrap().len();
                assert_eq!(left, right);
            }
        }
    }
    // The vertices of `B^A` are the maps `A × y(V) → B`, `y(V)` the point
    // without edges: so the functions from the vertices of `A` to those of
    // `B` (`3^2 = 9` for `A` an edge and `B` the 3-path).
    let path3 = graph(&c, 3, &[(0, 1), (1, 2)]);
    let exp = graphs.exponential(&objects[2], &path3).unwrap();
    assert_eq!(exp.size(1), 9);
}
