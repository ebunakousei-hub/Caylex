//! Compatibility graph APIs backed solely by Caylex's exact-trace engine.
//! Native canonical keys made by the former hashed-trace engine must be regenerated.
use super::graph::Graph;
use super::perm::{Perm, PermGroup};
use caylex_core::{Error, Result};
use caylex_graph::{ColoredDigraph, Graph as CaylexGraph, SearchConfig};

pub const CANONICAL_BACKEND_VERSION: u32 = 2;

fn compatibility_config() -> SearchConfig {
    SearchConfig {
        node_limit: u64::MAX,
        depth_limit: usize::MAX,
        ..SearchConfig::default()
    }
}
fn convert(g: &Graph, colors: Option<&[u32]>) -> Result<CaylexGraph> {
    let colors = colors.map_or_else(|| vec![0; g.n()], <[u32]>::to_vec);
    if colors.len() != g.n() {
        return Err(Error::InvalidGraph(
            "vertex color count differs from graph order".into(),
        ));
    }
    let edges: Vec<_> = g
        .edges()
        .into_iter()
        .map(|(a, b)| (a as u32, b as u32))
        .collect();
    CaylexGraph::new(colors, &edges)
}
pub fn try_automorphism_group(
    g: &Graph,
    colors: Option<&[u32]>,
    config: SearchConfig,
) -> Result<PermGroup> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    Ok(PermGroup::from_engine(
        convert(g, colors)?.analyze(config)?.automorphisms,
    ))
}
pub fn automorphism_group(g: &Graph, colors: Option<&[u32]>) -> PermGroup {
    try_automorphism_group(g, colors, compatibility_config())
        .expect("Caylex automorphism search failed; use try_automorphism_group for fallible calls")
}
pub fn try_automorphism_group_layers(
    layers: &[Graph],
    colors: Option<&[u32]>,
    config: SearchConfig,
) -> Result<PermGroup> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let n = layers.first().map_or(0, Graph::n);
    if layers.iter().any(|g| g.n() != n) {
        return Err(Error::InvalidGraph("layer orders differ".into()));
    }
    if layers.len() == 1 {
        return try_automorphism_group(&layers[0], colors, config);
    }
    let colors = colors.map_or_else(|| vec![0; n], <[u32]>::to_vec);
    if colors.len() != n {
        return Err(Error::InvalidGraph(
            "vertex color count differs from graph order".into(),
        ));
    }
    let mut arcs = Vec::new();
    for (c, g) in layers.iter().enumerate() {
        let c = u32::try_from(c).map_err(|_| Error::InvalidGraph("too many layers".into()))?;
        for (a, b) in g.edges() {
            arcs.extend([(a as u32, b as u32, c), (b as u32, a as u32, c)]);
        }
    }
    Ok(PermGroup::from_engine(
        ColoredDigraph::new(colors, &arcs)?
            .analyze(config)?
            .automorphisms,
    ))
}
pub fn automorphism_group_layers(layers: &[Graph], colors: Option<&[u32]>) -> PermGroup {
    try_automorphism_group_layers(layers, colors, compatibility_config())
        .expect("Caylex layered automorphism search failed")
}
pub fn try_canonical_form(
    g: &Graph,
    colors: Option<&[u32]>,
    config: SearchConfig,
) -> Result<(Graph, Perm)> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let result = convert(g, colors)?.analyze(config)?;
    let label = result.canonical_label.images().to_vec();
    Ok((g.relabel(&label), label))
}
pub fn canonical_code(g: &Graph) -> (Vec<u64>, Perm) {
    let (canonical, label) = canonical_form(g, None);
    (canonical.code(), label)
}
pub fn canonical_form(g: &Graph, colors: Option<&[u32]>) -> (Graph, Perm) {
    try_canonical_form(g, colors, compatibility_config())
        .expect("Caylex canonical search failed; use try_canonical_form for fallible calls")
}
pub fn canonical_form_with_aut(
    g: &Graph,
    colors: Option<&[u32]>,
    aut: &PermGroup,
) -> (Graph, Perm) {
    let result = convert(g, colors)
        .and_then(|g| g.analyze_with_automorphisms(aut.engine(), compatibility_config()))
        .expect("invalid known automorphism subgroup or failed canonical search");
    let label = result.canonical_label.images().to_vec();
    (g.relabel(&label), label)
}
pub fn isomorphic(a: &Graph, b: &Graph) -> bool {
    a.n() == b.n()
        && a.edge_count() == b.edge_count()
        && canonical_form(a, None).0 == canonical_form(b, None).0
}
pub fn verify_group(g: &Graph, group: &PermGroup) -> bool {
    let Ok(graph) = convert(g, None) else {
        return false;
    };
    group.degree() == g.n()
        && group.generators().iter().all(|p| {
            caylex_permutation::Permutation::new(p.clone())
                .ok()
                .is_some_and(|p| graph.is_automorphism(&p).unwrap_or(false))
        })
}

#[cfg(test)]
mod tests {
    #[test]
    fn edge_coloured_complete_graphs() {
        use super::*;
        // K4 with a perfect matching coloured differently: automorphism group is D4 (order 8)
        let matching = Graph::from_edges(4, &[(0, 1), (2, 3)]).unwrap();
        let rest = Graph::from_edges(4, &[(0, 2), (0, 3), (1, 2), (1, 3)]).unwrap();
        assert_eq!(
            automorphism_group_layers(&[matching.clone(), rest.clone()], None).order(),
            8
        );
        // a single layer equals the plain automorphism group
        assert_eq!(
            automorphism_group_layers(&[Graph::cycle(5)], None).order(),
            10
        );
        // C6 split into two perfect matchings (alternate edges) plus the rest: dihedral stabiliser of the colouring
        let m1 = Graph::from_edges(6, &[(0, 1), (2, 3), (4, 5)]).unwrap();
        let m2 = Graph::from_edges(6, &[(1, 2), (3, 4), (5, 0)]).unwrap();
        let other = Graph::cycle(6).complement();
        assert_eq!(automorphism_group_layers(&[m1, m2, other], None).order(), 6);
    }

    use super::*;

    fn petersen() -> Graph {
        let mut e = Vec::new();
        for i in 0..5 {
            e.push((i, (i + 1) % 5));
            e.push((i, i + 5));
            e.push((i + 5, (i + 2) % 5 + 5));
        }
        Graph::from_edges(10, &e).unwrap()
    }

    #[test]
    fn known_group_orders() {
        assert_eq!(automorphism_group(&Graph::cycle(7), None).order(), 14);
        assert_eq!(automorphism_group(&Graph::complete(6), None).order(), 720);
        assert_eq!(automorphism_group(&Graph::path(5), None).order(), 2);
        assert_eq!(automorphism_group(&Graph::star(5), None).order(), 120);
        assert_eq!(automorphism_group(&petersen(), None).order(), 120);
        assert_eq!(
            automorphism_group(
                &Graph::complete(3).disjoint_union(&Graph::complete(3)),
                None
            )
            .order(),
            72
        );
        let k33 = Graph::from_edges(
            6,
            &[
                (0, 3),
                (0, 4),
                (0, 5),
                (1, 3),
                (1, 4),
                (1, 5),
                (2, 3),
                (2, 4),
                (2, 5),
            ],
        )
        .unwrap();
        assert_eq!(automorphism_group(&k33, None).order(), 72);
        let cube = Graph::from_edges(
            8,
            &(0..8usize)
                .flat_map(|v| {
                    (0..3).filter_map(move |b| (v < (v ^ (1 << b))).then_some((v, v ^ (1 << b))))
                })
                .collect::<Vec<_>>(),
        )
        .unwrap();
        assert_eq!(automorphism_group(&cube, None).order(), 48);
        assert!(verify_group(
            &petersen(),
            &automorphism_group(&petersen(), None)
        ));
    }

    #[test]
    fn order_from_search_matches_schreier_sims() {
        // the product-of-orbits order must equal the Schreier–Sims order of the same generators
        for g in [
            petersen(),
            Graph::cycle(9),
            Graph::complete(5).cone(),
            Graph::star(4).disjoint_union(&Graph::path(3)),
        ] {
            let a = automorphism_group(&g, None);
            let b = PermGroup::new(g.n(), a.generators().to_vec());
            assert_eq!(a.order(), b.order());
        }
    }

    #[test]
    fn canonical_forms_agree_on_relabelings() {
        let g = petersen();
        let p: Perm = vec![3, 7, 1, 9, 0, 5, 2, 8, 4, 6];
        assert_eq!(
            canonical_form(&g, None).0,
            canonical_form(&g.relabel(&p), None).0
        );
        assert!(!isomorphic(
            &Graph::cycle(6),
            &Graph::complete(3).disjoint_union(&Graph::complete(3))
        ));
        assert!(isomorphic(
            &Graph::cycle(6),
            &Graph::cycle(6).relabel(&[2, 4, 0, 5, 1, 3])
        ));
    }

    #[test]
    fn coloured_automorphisms() {
        let g = Graph::path(4);
        assert_eq!(automorphism_group(&g, Some(&[1, 0, 0, 0])).order(), 1);
        assert_eq!(automorphism_group(&g, Some(&[1, 0, 0, 1])).order(), 2);
    }

    #[test]
    fn exhaustive_small_graphs_against_brute_force() {
        // every graph on <= 6 vertices: |Aut| equals the brute-force count
        fn brute(g: &Graph) -> u128 {
            let n = g.n();
            let mut perm: Vec<u32> = (0..n as u32).collect();
            let mut count = 0u128;
            fn rec(g: &Graph, i: usize, perm: &mut Vec<u32>, count: &mut u128) {
                let n = g.n();
                if i == n {
                    *count += 1;
                    return;
                }
                for j in i..n {
                    perm.swap(i, j);
                    if (0..i)
                        .all(|a| g.has_edge(a, i) == g.has_edge(perm[a] as usize, perm[i] as usize))
                    {
                        rec(g, i + 1, perm, count);
                    }
                    perm.swap(i, j);
                }
            }
            rec(g, 0, &mut perm, &mut count);
            count
        }
        for n in 1..=6usize {
            let pairs: Vec<(usize, usize)> =
                (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
            for mask in 0u32..(1 << pairs.len()) {
                let mut g = Graph::empty(n);
                for (k, &(a, b)) in pairs.iter().enumerate() {
                    if mask >> k & 1 == 1 {
                        g.add_edge(a, b);
                    }
                }
                let a = automorphism_group(&g, None);
                assert_eq!(a.order(), brute(&g), "n={n} mask={mask}");
                assert!(verify_group(&g, &a));
            }
        }
    }

    /// The canonical form is a complete invariant: 156 classes on 6 vertices,
    /// and random relabellings of symmetric graphs (with and without vertex
    /// colours) give the same code.
    #[test]
    fn canonical_form_is_a_complete_invariant() {
        let n = 6;
        let pairs: Vec<(usize, usize)> = (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        let mut classes = std::collections::HashSet::new();
        for m in 0u64..(1 << pairs.len()) {
            let e: Vec<(usize, usize)> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| m >> i & 1 == 1)
                .map(|(_, &p)| p)
                .collect();
            classes.insert(
                canonical_form(&Graph::from_edges(n, &e).unwrap(), None)
                    .0
                    .code(),
            );
        }
        assert_eq!(classes.len(), 156);
        let mut seed = 0x1234_5678_9abc_def1u64;
        let mut rnd = |k: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % k as u64) as usize
        };
        let mut graphs = vec![
            petersen(),
            Graph::complete(9),
            Graph::cycle(12),
            Graph::cycle(5).disjoint_union(&Graph::cycle(5)),
            Graph::cycle(6).join(&Graph::empty(3)),
        ];
        graphs.push(petersen().complement());
        for g in graphs {
            let gn = g.n();
            let colors: Vec<u32> = (0..gn).map(|v| (v % 2) as u32).collect();
            let (c0, _) = canonical_form(&g, None);
            let (k0, _) = canonical_form(&g, Some(&colors));
            for _ in 0..20 {
                let mut p: Vec<u32> = (0..gn as u32).collect();
                for i in (1..gn).rev() {
                    p.swap(i, rnd(i + 1));
                }
                let h = g.relabel(&p);
                assert_eq!(canonical_form(&h, None).0.code(), c0.code());
                let mut hc = vec![0u32; gn];
                for v in 0..gn {
                    hc[p[v] as usize] = colors[v];
                }
                assert_eq!(canonical_form(&h, Some(&hc)).0.code(), k0.code());
            }
        }
    }
}
