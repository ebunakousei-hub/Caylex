use caylex::{realization as r, *};
use r::native::{
    analyse::{AnalyseOpts, analyse},
    copies::Probe,
    graph::Graph as NativeGraph,
};

#[test]
fn graph6_models_agree_on_every_label_of_small_graphs() {
    for n in 0..=5 {
        let possible: Vec<_> = (1..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        for mask in 0..1usize << possible.len() {
            let edges: Vec<_> = possible
                .iter()
                .enumerate()
                .filter_map(|(i, &e)| ((mask >> i) & 1 == 1).then_some(e))
                .collect();
            let native = NativeGraph::from_edges(n, &edges).unwrap();
            let encoded = native.to_graph6();
            let model = r::model::graph::FiniteGraph::from_graph6(&encoded).unwrap();
            let decoded = r::from_graph6(&encoded).unwrap();
            for (a, b) in &possible {
                let u = r::model::graph::VertexId::new(*a, n).unwrap();
                let v = r::model::graph::VertexId::new(*b, n).unwrap();
                assert_eq!(model.is_adjacent(u, v).unwrap(), native.has_edge(*a, *b));
                assert_eq!(
                    decoded.neighbors(*a as u32).unwrap().contains(&(*b as u32)),
                    native.has_edge(*a, *b)
                );
            }
        }
    }
    let large = NativeGraph::from_edges(64, &[(1, 2), (31, 63)]).unwrap();
    assert_eq!(
        r::to_native_graph(&r::from_graph6(&large.to_graph6()).unwrap())
            .unwrap()
            .edges(),
        large.edges()
    );
    for malformed in ["", "C", "CG?", "C!", "A~", "~???x", "~\0??", ">garbage<<CG"] {
        assert!(r::from_graph6(malformed).is_err(), "{malformed:?}");
        assert!(
            NativeGraph::from_graph6(malformed).is_err(),
            "{malformed:?}"
        );
    }
}

#[test]
fn realization_analysis_matches_native_engine_and_independent_subset_scan() {
    for n in 0..=4 {
        let pairs: Vec<_> = (1..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        for mask in 0..1usize << pairs.len() {
            let edges: Vec<_> = pairs
                .iter()
                .enumerate()
                .filter_map(|(i, &e)| ((mask >> i) & 1 == 1).then_some(e))
                .collect();
            let host = NativeGraph::from_edges(n, &edges).unwrap();
            for y in [NativeGraph::complete(2), NativeGraph::path(3)] {
                let probe = Probe::new(&y).unwrap();
                let expected = analyse(&probe, &host, &AnalyseOpts::default());
                let actual = r::analyze(
                    &r::from_native_graph(&y).unwrap(),
                    &r::from_native_graph(&host).unwrap(),
                    SearchConfig::default(),
                )
                .unwrap();
                let got = &actual.result;
                assert_eq!(
                    (got.ncopies, got.c1, got.t, got.aut_size),
                    (expected.ncopies, expected.c1, expected.t, expected.aut_size)
                );
                let key = |ty: &Option<r::native::types::Type>| {
                    ty.as_ref()
                        .map(|t| r::native::types::type_key(&probe, t).unwrap())
                };
                assert_eq!(key(&got.ty), key(&expected.ty));
                if n >= y.n() {
                    let scan = r::model::native_engine::scan_induced_copies(
                        &y.to_graph6(),
                        &host.to_graph6(),
                        1000,
                    )
                    .unwrap();
                    assert!(scan.complete);
                    assert_eq!(scan.induced_copies, got.ncopies);
                    assert_eq!(scan.uncovered_vertices.is_empty(), got.c1);
                }
            }
        }
    }
}

#[test]
fn all_four_realization_classes_and_simultaneous_marking_are_preserved() {
    let host = r::from_native_graph(&NativeGraph::from_edges(3, &[(0, 1)]).unwrap()).unwrap();
    for class in [
        r::RealizationClass::R,
        r::RealizationClass::R1,
        r::RealizationClass::RPlus,
        r::RealizationClass::R1Plus,
    ] {
        let spec = r::TypeSpec {
            realization_class: class,
            probe_graph6: "A_".into(),
            subgroup_generators: vec![vec![1, 0]],
            fusion_partition: class.specifies_fusion().then_some(vec![1234, 1234]),
        };
        let (_, request) = spec.validate().unwrap();
        assert_eq!(
            r::check(&request, &host, SearchConfig::default()).unwrap(),
            !class.requires_coverage()
        );
    }
    let y = NativeGraph::path(3);
    let q = vec![1, 2, 0];
    let mapped = y.relabel(&q);
    let flip = vec![2, 1, 0];
    let spec = r::TypeSpec {
        realization_class: r::RealizationClass::R1Plus,
        probe_graph6: mapped.to_graph6(),
        subgroup_generators: vec![
            r::native::perm::conj(&flip, &q)
                .iter()
                .map(|&v| v as usize)
                .collect(),
        ],
        fusion_partition: Some(vec![0, 0, 1]),
    };
    let (_, request) = spec.validate().unwrap();
    assert!(
        r::check(
            &request,
            &r::from_native_graph(&y).unwrap(),
            SearchConfig::default()
        )
        .unwrap()
    );
    let wrong = r::TypeSpec {
        fusion_partition: Some(vec![0, 0, 0]),
        ..spec
    };
    assert!(
        !r::check(
            &wrong.validate().unwrap().1,
            &r::from_native_graph(&y).unwrap(),
            SearchConfig::default()
        )
        .unwrap()
    );
}

#[test]
fn caylex_groups_feed_orbit_presheaves_and_errors_remain_explicit() {
    let y = NativeGraph::complete(2);
    let b = NativeGraph::cycle(5);
    let cy = r::from_native_graph(&y).unwrap();
    let cb = r::from_native_graph(&b).unwrap();
    let an = r::analyze(&cy, &cb, SearchConfig::default()).unwrap();
    let presheaf = r::orbit_presheaf(&b, &an.automorphisms, 1000).unwrap();
    let realization =
        r::native::category::Realization::from_analysis(&y, &an.result, &presheaf).unwrap();
    let objects = r::native::category::induced_subobjects(&y, 2);
    assert!(realization.check_naturality(&objects).unwrap());
    let levels = r::native::category::profile(&realization, 2).unwrap();
    assert!(levels.iter().all(|level| level.surjective));
    let back = r::from_native_group(&r::to_native_group(&an.automorphisms)).unwrap();
    assert_eq!(back.order(), an.automorphisms.order());
    for g in back.generators() {
        assert!(an.automorphisms.contains(g).unwrap());
    }
    assert!(
        r::analyze(
            &cy,
            &cb,
            SearchConfig {
                node_limit: 0,
                ..SearchConfig::default()
            }
        )
        .is_err()
    );
    let coloured = Graph::new(vec![0, 1], &[(0, 1)]).unwrap();
    assert!(r::analyze(&coloured, &cb, SearchConfig::default()).is_err());
    assert!(
        r::analyze(
            &Graph::new(vec![0; 8], &[]).unwrap(),
            &cb,
            SearchConfig::default()
        )
        .is_err()
    );
    let bad_group =
        PermutationGroup::new(5, vec![Permutation::from_cycles(5, &[&[0, 1]]).unwrap()]).unwrap();
    assert!(r::orbit_presheaf(&b, &bad_group, 100).is_err());
}
