//! Machine-readable probe of `Graph::analyze_structural` for the GAP checker.
//! Input: JSON `{"graphs":[{name,degree,edges,colors}], "pairs":[[i,j],..]}`.
use caylex::{Graph, SearchConfig};
use serde_json::{Value, json};

fn graph(case: &Value) -> Graph {
    let n = case["degree"].as_u64().unwrap() as usize;
    let colors = case["colors"]
        .as_array()
        .map(|c| c.iter().map(|x| x.as_u64().unwrap() as u32).collect())
        .unwrap_or_else(|| vec![0; n]);
    let edges: Vec<(u32, u32)> = case["edges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| (e[0].as_u64().unwrap() as u32, e[1].as_u64().unwrap() as u32))
        .collect();
    Graph::new(colors, &edges).unwrap()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let input: Value =
        serde_json::from_str(&std::fs::read_to_string(std::env::args().nth(1).unwrap())?)?;
    let config = SearchConfig {
        node_limit: 50_000_000,
        depth_limit: 4096,
        ..SearchConfig::default()
    };
    let graphs: Vec<Graph> = input["graphs"]
        .as_array()
        .unwrap()
        .iter()
        .map(graph)
        .collect();
    let mut results = vec![];
    let mut output = vec![];
    for (case, graph) in input["graphs"].as_array().unwrap().iter().zip(&graphs) {
        let structural = graph.analyze_structural(config)?;
        let generic = graph.analyze(config)?;
        structural.automorphisms.verify()?;
        let s = &structural.structure;
        output.push(json!({"name":case["name"],
            "order":structural.automorphisms.order().to_string(),
            "generic_order":generic.automorphisms.order().to_string(),
            "generators":structural.automorphisms.generators().map(|p|p.images().to_vec()).collect::<Vec<_>>(),
            "canonical_label":structural.canonical_label.images(),
            "decomposed":s.decomposed(),"union_nodes":s.union_nodes,"join_nodes":s.join_nodes,
            "twin_nodes":s.twin_nodes,"module_nodes":s.module_nodes,"generic_searches":s.generic_searches,
            "largest_generic_search":s.largest_generic_search,"depth_fallbacks":s.depth_fallbacks,
            "certified":structural.automorphisms.stats().known_order_early_exits}));
        results.push((structural, generic));
    }
    let pairs: Vec<_> = input["pairs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|pair| {
            let (i, j) = (
                pair[0].as_u64().unwrap() as usize,
                pair[1].as_u64().unwrap() as usize,
            );
            let (a, b) = (&results[i], &results[j]);
            let equal = a.0.canonical_code == b.0.canonical_code;
            let isomorphism = equal.then(|| {
                a.0.canonical_label
                    .compose(&b.0.canonical_label.inverse())
                    .unwrap()
                    .images()
                    .to_vec()
            });
            json!({"left":i,"right":j,"structural_equal":equal,
                "generic_equal":a.1.canonical_code == b.1.canonical_code,
                "isomorphism":isomorphism})
        })
        .collect();
    // Normalizers of regular elementary abelian groups, in arbitrary ambients.
    let permutations = |value: &Value| -> Vec<caylex::Permutation> {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|p| {
                caylex::Permutation::new(
                    p.as_array()
                        .unwrap()
                        .iter()
                        .map(|x| x.as_u64().unwrap() as u32)
                        .collect(),
                )
                .unwrap()
            })
            .collect()
    };
    let mut normalizers = vec![];
    for case in input["normalizers"].as_array().unwrap() {
        let n = case["degree"].as_u64().unwrap() as usize;
        let h = caylex::PermutationGroup::new(n, permutations(&case["subgroup"]))?;
        let g = caylex::PermutationGroup::new(n, permutations(&case["ambient"]))?;
        let result = caylex::normalizer(&g, &h, config)?;
        result.group.verify()?;
        let affine = h.regular_elementary_abelian_normalizer()?;
        normalizers.push(json!({"order":result.group.order().to_string(),
            "generators":result.group.generators().map(|p|p.images().to_vec()).collect::<Vec<_>>(),
            "early_exits":result.stats.early_exits,"nodes":result.stats.nodes,
            "affine_order":affine.as_ref().map(|a|a.order().to_string()),
            "affine_generators":affine.as_ref().map(|a|a.generators().map(|p|p.images().to_vec()).collect::<Vec<_>>()),
            "factors":result.group.order_factorization()}));
    }
    println!(
        "{}",
        json!({"structural_canonical_code_version":caylex::STRUCTURAL_CANONICAL_CODE_VERSION,
            "graphs":output,"pairs":pairs,"normalizers":normalizers})
    );
    Ok(())
}
