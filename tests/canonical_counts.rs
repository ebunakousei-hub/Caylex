//! Canonical codes are complete invariants: over all labelled graphs (and
//! digraphs) on a few vertices, the number of distinct codes is the number
//! of isomorphism classes, and relabelling never changes a code. Guards the
//! refinement order (Hopcroft's rule since 7.0.0) under every pruning setting.
use caylex::{ColoredDigraph, Graph, SearchConfig};
use std::collections::HashSet;

fn config(bits: u32) -> SearchConfig {
    SearchConfig {
        orbit_pruning: bits & 1 != 0,
        trace_pruning: bits & 2 != 0,
        coset_pruning: bits & 4 != 0,
        dynamic_constraints: bits & 8 != 0,
        ..SearchConfig::default()
    }
}

/// OEIS A000088 (graphs) for 1..=5 vertices; 6 vertices in release builds.
#[test]
fn graph_codes_count_isomorphism_classes() {
    let classes = [1, 2, 4, 11, 34, 156];
    let largest = if cfg!(debug_assertions) { 5 } else { 6 };
    for n in 1..=largest {
        let pairs: Vec<(u32, u32)> = (0..n as u32)
            .flat_map(|a| (a + 1..n as u32).map(move |b| (a, b)))
            .collect();
        for bits in [0, 3, 15] {
            let mut codes = HashSet::new();
            let mut structural = HashSet::new();
            for mask in 0u32..1 << pairs.len() {
                let edges: Vec<_> = pairs
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask >> i & 1 == 1)
                    .map(|(_, &e)| e)
                    .collect();
                let graph = Graph::new(vec![0; n], &edges).unwrap();
                codes.insert(graph.analyze(config(bits)).unwrap().canonical_code);
                if bits == 15 {
                    structural.insert(
                        graph
                            .analyze_structural(config(bits))
                            .unwrap()
                            .canonical_code,
                    );
                }
            }
            assert_eq!(codes.len(), classes[n - 1], "n = {n}, settings {bits}");
            if bits == 15 {
                assert_eq!(structural.len(), classes[n - 1], "structural, n = {n}");
            }
        }
    }
}

/// OEIS A000273 (loopless digraphs) for 1..=3 vertices; 4 in release builds.
#[test]
fn digraph_codes_count_isomorphism_classes() {
    let classes = [1, 3, 16, 218];
    let largest = if cfg!(debug_assertions) { 3 } else { 4 };
    for n in 1..=largest {
        let arcs: Vec<(u32, u32)> = (0..n as u32)
            .flat_map(|a| (0..n as u32).filter(move |&b| b != a).map(move |b| (a, b)))
            .collect();
        let (mut codes, mut structural) = (HashSet::new(), HashSet::new());
        for mask in 0u32..1 << arcs.len() {
            let chosen: Vec<_> = arcs
                .iter()
                .enumerate()
                .filter(|(i, _)| mask >> i & 1 == 1)
                .map(|(_, &(a, b))| (a, b, 0))
                .collect();
            let digraph = ColoredDigraph::new(vec![0; n], &chosen).unwrap();
            codes.insert(
                digraph
                    .analyze(SearchConfig::default())
                    .unwrap()
                    .canonical_code,
            );
            structural.insert(
                digraph
                    .analyze_structural(SearchConfig::default())
                    .unwrap()
                    .canonical_code,
            );
        }
        assert_eq!(codes.len(), classes[n - 1], "n = {n}");
        assert_eq!(structural.len(), classes[n - 1], "structural, n = {n}");
    }
}

/// Random graphs of up to 40 vertices and their random relabellings have
/// equal codes and group orders.
#[test]
fn relabelling_preserves_codes() {
    let mut state = 99u64;
    let mut below = |bound: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % bound
    };
    let cases = if cfg!(debug_assertions) { 40 } else { 200 };
    for case in 0..cases {
        let n = 5 + (case % 36) as usize;
        let density = 1 + below(9);
        let mut edges = vec![];
        for a in 0..n as u32 {
            for b in a + 1..n as u32 {
                if below(10) < density {
                    edges.push((a, b));
                }
            }
        }
        let colors: Vec<u32> = (0..n)
            .map(|_| if case % 4 == 0 { below(3) as u32 } else { 0 })
            .collect();
        let mut map: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            map.swap(i, below(i as u64 + 1) as usize);
        }
        let image: Vec<_> = edges
            .iter()
            .map(|&(a, b)| (map[a as usize], map[b as usize]))
            .collect();
        let mut image_colors = vec![0; n];
        for v in 0..n {
            image_colors[map[v] as usize] = colors[v];
        }
        let g = Graph::new(colors.clone(), &edges).unwrap();
        let h = Graph::new(image_colors.clone(), &image).unwrap();
        // Without orbit and coset pruning a symmetric graph's search is as
        // large as its group (n = 11 needs over 3 million nodes, before 7.0.0
        // as now), so the exhaustive setting is covered by the counts above.
        for bits in [5, 15] {
            let (a, b) = (
                g.analyze(config(bits)).unwrap(),
                h.analyze(config(bits)).unwrap(),
            );
            assert_eq!(
                a.canonical_code, b.canonical_code,
                "case {case}, settings {bits}"
            );
            assert_eq!(
                a.automorphisms.order(),
                b.automorphisms.order(),
                "case {case}"
            );
        }
        let arcs: Vec<(u32, u32, u32)> = edges
            .iter()
            .map(|&(x, y)| {
                let color = below(2) as u32;
                if below(2) == 0 {
                    (x, y, color)
                } else {
                    (y, x, color)
                }
            })
            .collect();
        let image_arcs: Vec<_> = arcs
            .iter()
            .map(|&(x, y, c)| (map[x as usize], map[y as usize], c))
            .collect();
        let d = ColoredDigraph::new(colors, &arcs).unwrap();
        let e = ColoredDigraph::new(image_colors, &image_arcs).unwrap();
        let config = SearchConfig::default();
        assert_eq!(
            d.analyze(config).unwrap().canonical_code,
            e.analyze(config).unwrap().canonical_code,
            "digraph case {case}"
        );
    }
}
