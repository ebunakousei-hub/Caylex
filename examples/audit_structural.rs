//! Machine-readable probes of library APIs not exposed by the public CLI.
use caylex::{GroupOrder, Permutation, PermutationGroup};
use serde_json::{Value, json};

fn generators(value: &Value) -> Vec<Permutation> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|p| {
            Permutation::new(
                p.as_array()
                    .unwrap()
                    .iter()
                    .map(|x| x.as_u64().unwrap() as u32)
                    .collect(),
            )
            .unwrap()
        })
        .collect()
}
fn encode(group: &PermutationGroup) -> Vec<Vec<u32>> {
    group.generators().map(|p| p.images().to_vec()).collect()
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let input: Value =
        serde_json::from_str(&std::fs::read_to_string(std::env::args().nth(1).unwrap())?)?;
    let mut output = vec![];
    for case in input.as_array().unwrap() {
        let n = case["degree"].as_u64().unwrap() as usize;
        let base: Vec<_> = (0..n as u32).rev().collect();
        let g = PermutationGroup::with_base(n, generators(&case["generators"]), &base)?;
        let h = PermutationGroup::with_base(n, generators(&case["other_generators"]), &base)?;
        let derived = g.derived_subgroup()?;
        let closure = g.normal_closure(&h)?;
        let commutator = g.commutator_subgroup(&h)?;
        let ds = g.derived_series()?;
        let ls = g.lower_central_series()?;
        for group in [&g, &h, &derived, &closure, &commutator]
            .into_iter()
            .chain(ds.iter())
            .chain(ls.iter())
        {
            group.verify()?;
        }
        output.push(json!({"name":case["name"],"order":g.order().to_string(),
            "trivial":g.is_trivial(),"abelian":g.is_abelian(),"even":g.is_even(),
            "solvable":g.is_solvable()?,"nilpotent":g.is_nilpotent()?,
            "transitive":g.is_transitive(),"transitivity":g.transitivity()?,"primitive":g.is_primitive()?,
            "minimal_blocks":g.minimal_block_systems()?,"subgroup":h.is_subgroup_of(&g)?,
            "index":g.index_of(&h)?.map(|v|v.to_string()),"normal":g.is_normal(&h)?,
            "derived":encode(&derived),"normal_closure":encode(&closure),"commutator":encode(&commutator),
            "derived_series":ds.iter().map(encode).collect::<Vec<_>>(),
            "lower_central_series":ls.iter().map(encode).collect::<Vec<_>>() }));
    }
    let mut number = GroupOrder::one();
    for _ in 0..4 {
        number.multiply(100_003);
        number.multiply(100_019);
    }
    let factors: Vec<_> = number
        .try_factorize()?
        .into_iter()
        .map(|(p, e)| json!([p.to_string(), e]))
        .collect();
    println!(
        "{}",
        json!({"groups":output,"integer":number.to_string(),"factors":factors})
    );
    Ok(())
}
