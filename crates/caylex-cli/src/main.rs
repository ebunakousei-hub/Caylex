mod limits;
use caylex_bsgs::{BuildOptions, PermutationGroup, SlpInstruction};
use caylex_graph::{
    CANONICAL_CODE_VERSION, ColoredDigraph, Graph, GraphResult, STRUCTURAL_CANONICAL_CODE_VERSION,
    SearchConfig,
};
use caylex_permutation::Permutation;
use caylex_realization as realization;
use caylex_search::{
    RELATIVE_CANONICAL_CODE_VERSION, Refiner, SetRefiner, Structure, TupleRefiner,
    canonical_in_group, centralizer, extra_vertex_digraph_stabilizer, intersection, normalizer,
    set_stabilizer, set_transporter, structure_stabilizer, structure_transporter, tuple_stabilizer,
    tuple_transporter,
};
use clap::Parser;
use serde_json::{Value, json};
use std::io;
use std::time::Instant;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn array<'a>(value: &'a Value, name: &str) -> Result<&'a [Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| format!("{name} must be an array").into())
}
fn uint(value: &Value, name: &str) -> Result<u32> {
    value
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| format!("{name} must be a u32 integer").into())
}
fn points(value: &Value, name: &str) -> Result<Vec<u32>> {
    array(value, name)?.iter().map(|v| uint(v, name)).collect()
}
fn permutation(value: &Value) -> Result<Permutation> {
    Ok(Permutation::new(points(value, "permutation images")?)?)
}
fn optional_points(value: &Value, field: &str) -> Result<Vec<u32>> {
    value
        .get(field)
        .map(|v| points(v, field))
        .unwrap_or_else(|| Ok(vec![]))
}

fn group(request: &Value) -> Result<Value> {
    let degree = uint(&request["degree"], "degree")? as usize;
    let generators = array(&request["generators"], "generators")?
        .iter()
        .map(permutation)
        .collect::<Result<Vec<_>>>()?;
    let queries = request
        .get("queries")
        .map(|v| array(v, "queries"))
        .transpose()?
        .unwrap_or_default();
    let queries = queries
        .iter()
        .map(permutation)
        .collect::<Result<Vec<_>>>()?;
    let stabilizer_points = optional_points(request, "stabilizer_points")?;
    let base = optional_points(request, "base")?;
    let mut options = BuildOptions::default();
    if let Some(bytes) = request.get("transversal_cache_bytes") {
        options.transversal_cache_bytes = bytes
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("transversal_cache_bytes must fit usize")?;
    }
    let start = Instant::now();
    let g = PermutationGroup::with_base_and_options(degree, generators, &base, options)?;
    let build_ns = start.elapsed().as_nanos() as u64;
    let contains = queries
        .iter()
        .map(|p| g.contains(p))
        .collect::<caylex_core::Result<Vec<_>>>()?;
    let mut stabilizers = Vec::new();
    for point in stabilizer_points {
        let stab = g.point_stabilizer(point)?;
        stabilizers.push(json!({ "point": point, "order": stab.order().to_string(),
            "generators": stab.generators().map(|p| p.images()).collect::<Vec<_>>() }));
    }
    let mut result = json!({
        "degree": degree, "order": g.order().to_string(), "contains": contains,
        "base": g.base(), "orbit_sizes": g.orbit_sizes().collect::<Vec<_>>(),
        "level_generator_counts": g.level_generator_counts().collect::<Vec<_>>(),
        "strong_generators": g.strong_generators().map(|p| p.images()).collect::<Vec<_>>(),
        "stabilizers": stabilizers, "build_ns": build_ns,
        "storage_bytes_lower_bound": g.storage_bytes_lower_bound(),
        "retained_transversal_bytes":g.retained_transversal_bytes(),
        "build_stats": { "schreier_candidates": g.stats().schreier_candidates,
            "tree_edges_skipped": g.stats().tree_edges_skipped,
            "commuting_relations_skipped": g.stats().commuting_relations_skipped,
            "jerrum_filters":g.stats().jerrum_filters,"generators_removed":g.stats().generators_removed,
            "inserted_residues": g.stats().inserted_residues,
            "chain_rebuilds": g.stats().chain_rebuilds,
            "level_allocations": g.stats().level_allocations,
            "orbit_extensions": g.stats().orbit_extensions,
            "peak_transversal_cache_bytes": g.stats().peak_transversal_cache_bytes }
    });
    if request
        .get("verify")
        .map(|v| v.as_bool().ok_or("verify must be a boolean"))
        .transpose()?
        .unwrap_or(true)
    {
        let start = Instant::now();
        let report = g.verify()?;
        result["verification"] = json!({ "passed": true, "method": report.method.name(),
            "overgroup": report.overgroup,
            "schreier_relations": report.schreier_relations,
            "elapsed_ns": start.elapsed().as_nanos() as u64 });
    }
    if let Some(name) = request.get("name") {
        result["name"] = name.clone();
    }
    Ok(result)
}

fn config(request: &Value) -> Result<SearchConfig> {
    let mut config = SearchConfig::default();
    if let Some(limit) = request.get("node_limit") {
        config.node_limit = limit.as_u64().ok_or("node_limit must be a u64")?;
    }
    if let Some(limit) = request.get("depth_limit") {
        config.depth_limit = uint(limit, "depth_limit")? as usize;
    }
    if let Some(limit) = request.get("time_limit_ms") {
        config.time_limit_ms = Some(limit.as_u64().ok_or("time_limit_ms must be a u64")?);
    }
    if let Some(limit) = request.get("memory_limit_bytes") {
        config.memory_limit_bytes = Some(
            limit
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("memory_limit_bytes must fit usize")?,
        );
    }
    if let Some(prune) = request.get("orbit_pruning") {
        config.orbit_pruning = prune.as_bool().ok_or("orbit_pruning must be boolean")?;
    }
    if let Some(prune) = request.get("trace_pruning") {
        config.trace_pruning = prune.as_bool().ok_or("trace_pruning must be boolean")?;
    }
    if let Some(prune) = request.get("coset_pruning") {
        config.coset_pruning = prune.as_bool().ok_or("coset_pruning must be boolean")?;
    }
    if let Some(enabled) = request.get("dynamic_constraints") {
        config.dynamic_constraints = enabled
            .as_bool()
            .ok_or("dynamic_constraints must be boolean")?;
    }
    Ok(config)
}
fn graph(request: &Value) -> Result<Value> {
    graph_request(request, false)
}
fn digraph(request: &Value) -> Result<Value> {
    graph_request(request, true)
}
fn graph_input(request: &Value) -> Result<Graph> {
    if let Some(text) = request.get("graph6") {
        if request.get("edges").is_some() || request.get("colors").is_some() {
            return Err("graph6 cannot be combined with edges or colors".into());
        }
        let graph = Graph::from_graph6(text.as_str().ok_or("graph6 must be a string")?)?;
        if let Some(degree) = request.get("degree") {
            if uint(degree, "degree")? as usize != graph.degree() {
                return Err("degree differs from graph6".into());
            }
        }
        return Ok(graph);
    }
    let degree = uint(&request["degree"], "degree")? as usize;
    let colors = request
        .get("colors")
        .map(|v| points(v, "colors"))
        .transpose()?
        .unwrap_or_else(|| vec![0; degree]);
    if colors.len() != degree {
        return Err("colors length must equal degree".into());
    }
    let edges = array(&request["edges"], "edges")?
        .iter()
        .map(|e| {
            let pair = points(e, "edge")?;
            if pair.len() != 2 {
                return Err("each edge must contain two vertices".into());
            }
            Ok((pair[0], pair[1]))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Graph::new(colors, &edges)?)
}
fn colored_input(request: &Value) -> Result<ColoredDigraph> {
    if request.get("graph6").is_some() {
        return Err("graph6 represents simple undirected graphs".into());
    }
    let degree = uint(&request["degree"], "degree")? as usize;
    let colors = request
        .get("colors")
        .map(|v| points(v, "colors"))
        .transpose()?
        .unwrap_or_else(|| vec![0; degree]);
    if colors.len() != degree {
        return Err("colors length must equal degree".into());
    }
    let arcs = array(&request["edges"], "edges")?
        .iter()
        .map(|e| {
            let a = points(e, "arc")?;
            if a.len() != 3 {
                return Err("each colored arc must be [source,target,color]".into());
            }
            Ok((a[0], a[1], a[2]))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(ColoredDigraph::new(colors, &arcs)?)
}
fn graph_request(request: &Value, directed: bool) -> Result<Value> {
    let start = Instant::now();
    let (degree, result, encoded) = if directed {
        let graph = colored_input(request)?;
        (graph.degree(), graph.analyze(config(request)?)?, None)
    } else {
        let graph = graph_input(request)?;
        let encoded = match request.get("return_graph6") {
            Some(value) if value.as_bool().ok_or("return_graph6 must be boolean")? => {
                Some(graph.to_graph6()?)
            }
            _ => None,
        };
        (graph.degree(), graph.analyze(config(request)?)?, encoded)
    };
    let mut output = graph_output(request, degree, result, start.elapsed().as_nanos() as u64)?;
    if let Some(text) = encoded {
        output["graph6"] = json!(text);
    }
    Ok(output)
}
/// `Graph::analyze_structural` on the input of `graph`, or with
/// `"directed": true` `ColoredDigraph::analyze_structural` on the input of
/// `digraph`. Codes are of the structural kind (never comparable with `graph`
/// or `digraph` codes, nor between the undirected and directed kinds).
fn structure(request: &Value) -> Result<Value> {
    let start = Instant::now();
    let directed = match request.get("directed") {
        Some(value) => value.as_bool().ok_or("directed must be boolean")?,
        None => false,
    };
    let (degree, result) = if directed {
        let graph = colored_input(request)?;
        (graph.degree(), graph.analyze_structural(config(request)?)?)
    } else {
        let graph = graph_input(request)?;
        (graph.degree(), graph.analyze_structural(config(request)?)?)
    };
    result.automorphisms.verify()?;
    let s = &result.structure;
    let factorization: Vec<_> = result
        .automorphisms
        .order_factorization()
        .into_iter()
        .map(|(p, e)| json!([p, e]))
        .collect();
    let mut output = json!({"degree":degree,"directed":directed,
        "automorphism_order":result.automorphisms.order().to_string(),
        "order_factorization":factorization,
        "generators":result.automorphisms.generators().map(|p|p.images()).collect::<Vec<_>>(),
        "canonical_label":result.canonical_label.images(),"canonical_code":result.canonical_code,
        "canonical_code_kind":"structural","canonical_code_version":STRUCTURAL_CANONICAL_CODE_VERSION,
        "elapsed_ns":start.elapsed().as_nanos() as u64,
        "structure":{"decomposed":s.decomposed(),"union_nodes":s.union_nodes,"join_nodes":s.join_nodes,
            "twin_nodes":s.twin_nodes,"twin_vertices_contracted":s.twin_vertices_contracted,
            "isomorphic_copies":s.isomorphic_copies,"peeled_nodes":s.peeled_nodes,
            "module_nodes":s.module_nodes,"module_vertices_contracted":s.module_vertices_contracted,"linear_nodes":s.linear_nodes,
            "generic_searches":s.generic_searches,"generic_vertices":s.generic_vertices,
            "largest_generic_search":s.largest_generic_search,"depth_fallbacks":s.depth_fallbacks,
            "generic_ns":s.generic_ns,"group_ns":s.group_ns,"recognition_ns":s.recognition_ns},
        "stats":{"nodes":result.stats.nodes,"leaves":result.stats.leaves,
            "refinement_calls":result.stats.refinement_calls,"peak_memory_bytes":result.stats.peak_memory_bytes}});
    if let Some(name) = request.get("name") {
        output["name"] = name.clone();
    }
    Ok(output)
}
/// `Graph::isomorphism_to` between `left` and `right` (graph objects as for
/// `graph`); the isomorphism maps each left vertex to its right image.
fn isomorphic(request: &Value) -> Result<Value> {
    let start = Instant::now();
    let left = graph_input(request.get("left").ok_or("left graph is required")?)?;
    let right = graph_input(request.get("right").ok_or("right graph is required")?)?;
    let isomorphism = left.isomorphism_to(&right, config(request)?)?;
    if let Some(p) = &isomorphism {
        // Independent check of the witness: colours and every edge.
        let edges_preserved = (0..left.degree() as u32).all(|v| {
            left.neighbors(v).is_ok_and(|row| {
                row.iter().all(|&w| {
                    right
                        .neighbors(p.images()[v as usize])
                        .is_ok_and(|image| image.contains(&p.images()[w as usize]))
                })
            })
        });
        let colors_preserved =
            (0..left.degree()).all(|v| left.colors()[v] == right.colors()[p.images()[v] as usize]);
        if !edges_preserved || !colors_preserved {
            return Err("internal error: isomorphism witness failed its check".into());
        }
    }
    let mut output = json!({"degree":left.degree(),"isomorphic":isomorphism.is_some(),
        "isomorphism":isomorphism.as_ref().map(|p|p.images()),
        "elapsed_ns":start.elapsed().as_nanos() as u64});
    if let Some(name) = request.get("name") {
        output["name"] = name.clone();
    }
    Ok(output)
}
fn graph6(request: &Value) -> Result<Value> {
    let graph = graph_input(request)?;
    Ok(json!({"degree":graph.degree(),"graph6":graph.to_graph6()?}))
}
fn canonical(request: &Value) -> Result<Value> {
    let mut object = request
        .get("object")
        .cloned()
        .unwrap_or_else(|| request.clone());
    if !object.is_object() {
        return Err("object must be a JSON object".into());
    }
    if object.get("degree").is_none() {
        if let Some(n) = request.get("degree") {
            object["degree"] = n.clone();
        }
    }
    let kind = object
        .get("kind")
        .map(|value| value.as_str().ok_or("object kind must be a string"))
        .transpose()?
        .unwrap_or("graph");
    let structure: Box<dyn Refiner> = match kind {
        "graph" => Box::new(graph_input(&object)?),
        "digraph" => Box::new(colored_input(&object)?),
        "set" | "tuple" => {
            let degree = uint(&object["degree"], "degree")? as usize;
            let values = points(&object["points"], "points")?;
            if kind == "set" {
                Box::new(SetRefiner::stabilizer(degree, &values)?)
            } else {
                Box::new(TupleRefiner::stabilizer(degree, &values)?)
            }
        }
        _ => return Err("object kind must be graph, digraph, set or tuple".into()),
    };
    if let Some(degree) = request.get("degree") {
        if uint(degree, "degree")? as usize != structure.degree() {
            return Err("degree differs from object degree".into());
        }
    }
    let generators = array(&request["generators"], "generators")?
        .iter()
        .map(permutation)
        .collect::<Result<_>>()?;
    let group = PermutationGroup::new(structure.degree(), generators)?;
    let result = canonical_in_group(&group, structure.as_ref(), config(request)?)?;
    result.stabilizer.verify()?;
    Ok(
        json!({"degree":group.degree(),"canonical_code_kind":"relative","canonical_code_version":RELATIVE_CANONICAL_CODE_VERSION,
        "canonical_code":result.canonical_code,"canonical_label":result.canonical_label.images(),
        "stabilizer_order":result.stabilizer.order().to_string(),"stabilizer_generators":result.stabilizer.generators().map(|p|p.images()).collect::<Vec<_>>(),
        "stats":{"nodes":result.stats.nodes,"leaves":result.stats.leaves,"refinement_calls":result.stats.refinement_calls,
            "trace_pruned":result.stats.trace_pruned,"group_rebuilds":result.stats.group_rebuilds,"prefix_closure_products":result.stats.prefix_closure_products}}),
    )
}
fn factorize(request: &Value) -> Result<Value> {
    let degree = uint(&request["degree"], "degree")? as usize;
    let generators = array(&request["generators"], "generators")?
        .iter()
        .map(permutation)
        .collect::<Result<_>>()?;
    let group = PermutationGroup::new(degree, generators)?;
    let p = permutation(&request["permutation"])?;
    let word = group.factorize(&p)?;
    let Some(slp) = group.factorize_in_input_generators(&p)? else {
        return Ok(json!({"member":false,"strong_word":null,"input_slp":null}));
    };
    let evaluated = group.evaluate_input_slp(&slp)?;
    let instructions: Vec<_> = slp
        .instructions()
        .iter()
        .map(|step| match *step {
            SlpInstruction::Identity => json!({"op":"identity"}),
            SlpInstruction::Input(index) => json!({"op":"input","index":index}),
            SlpInstruction::Compose(a, b) => json!({"op":"compose","left":a,"right":b}),
            SlpInstruction::Inverse(a) => json!({"op":"inverse","value":a}),
        })
        .collect();
    Ok(
        json!({"member":true,"strong_word":word,"strong_generators":group.strong_generators().map(|g|g.images()).collect::<Vec<_>>(),
        "input_slp":{"degree":slp.degree(),"input_count":slp.input_count(),"instructions":instructions,"output":slp.output()},"evaluation":evaluated.images()}),
    )
}
fn graph_output(
    request: &Value,
    degree: usize,
    result: GraphResult,
    elapsed_ns: u64,
) -> Result<Value> {
    result.automorphisms.verify()?;
    let mut output = json!({ "degree": degree, "automorphism_order": result.automorphisms.order().to_string(),
        "generators": result.automorphisms.generators().map(|p| p.images()).collect::<Vec<_>>(),
        "canonical_label": result.canonical_label.images(), "canonical_code": result.canonical_code,
        "canonical_code_version": CANONICAL_CODE_VERSION,
        "rbase": result.rbase.points,
        "elapsed_ns": elapsed_ns,
        "stats": { "nodes": result.stats.nodes, "leaves": result.stats.leaves,
            "refinement_splits": result.stats.refinement_splits, "orbit_pruned": result.stats.orbit_pruned,
            "group_rebuilds": result.stats.group_rebuilds,
            "trace_pruned": result.stats.trace_pruned,
            "orbit_updates": result.stats.orbit_updates,
            "refinement_calls": result.stats.refinement_calls,
            "touched_cells": result.stats.touched_cells,"coset_returns":result.stats.coset_returns,
            "splitter_visits":result.stats.splitter_visits,
            "peak_memory_bytes":result.stats.peak_memory_bytes }
    });
    if let Some(name) = request.get("name") {
        output["name"] = name.clone();
    }
    Ok(output)
}

fn search(request: &Value) -> Result<Value> {
    let degree = uint(&request["degree"], "degree")? as usize;
    let generators = array(&request["generators"], "generators")?
        .iter()
        .map(permutation)
        .collect::<Result<Vec<_>>>()?;
    let g = PermutationGroup::new(degree, generators)?;
    let operation = request["operation"]
        .as_str()
        .ok_or("operation must be a string")?;
    let config = config(request)?;
    let start = Instant::now();
    let result = match operation {
        "intersection" | "centralizer" | "normalizer" => {
            let other = array(&request["other_generators"], "other_generators")?
                .iter()
                .map(permutation)
                .collect::<Result<Vec<_>>>()?;
            let h = PermutationGroup::new(degree, other)?;
            match operation {
                "intersection" => intersection(&g, &h, config)?,
                "centralizer" => centralizer(&g, &h, config)?,
                _ => normalizer(&g, &h, config)?,
            }
        }
        "structure_stabilizer" => {
            structure_stabilizer(&g, &parse_structure(&request["object"])?, config)?
        }
        "structure_transporter" => {
            let left = parse_structure(&request["left"])?;
            let right = parse_structure(&request["right"])?;
            let result = structure_transporter(&g, &left, &right, config)?;
            return Ok(
                json!({ "operation": operation,"permutation": result.permutation.as_ref().map(|p| p.images()),
                "elapsed_ns": start.elapsed().as_nanos() as u64,"stats": { "nodes": result.stats.nodes,"trace_pruned": result.stats.trace_pruned,"peak_memory_bytes": result.stats.peak_memory_bytes } }),
            );
        }
        "extra_vertex_stabilizer" => {
            let colors = points(&request["vertex_colors"], "vertex_colors")?;
            let arcs = array(&request["arcs"], "arcs")?
                .iter()
                .map(|e| {
                    let a = points(e, "arc")?;
                    if a.len() != 3 {
                        return Err("each arc must be [source,target,color]".into());
                    }
                    Ok((a[0], a[1], a[2]))
                })
                .collect::<Result<Vec<_>>>()?;
            extra_vertex_digraph_stabilizer(&g, &colors, &arcs, config)?
        }
        "set_stabilizer" => set_stabilizer(&g, &points(&request["points"], "points")?, config)?,
        "tuple_stabilizer" => tuple_stabilizer(&g, &points(&request["points"], "points")?, config)?,
        "set_transporter" | "tuple_transporter" => {
            let left = points(&request["left"], "left")?;
            let right = points(&request["right"], "right")?;
            let result = if operation == "set_transporter" {
                set_transporter(&g, &left, &right, config)?
            } else {
                tuple_transporter(&g, &left, &right, config)?
            };
            return Ok(
                json!({ "operation": operation,"permutation": result.permutation.as_ref().map(|p| p.images()),
                "elapsed_ns": start.elapsed().as_nanos() as u64,"stats": { "nodes": result.stats.nodes,"trace_pruned": result.stats.trace_pruned,"group_rebuilds": result.stats.group_rebuilds,"peak_memory_bytes": result.stats.peak_memory_bytes } }),
            );
        }
        _ => return Err("unknown group search operation".into()),
    };
    result.group.verify()?;
    Ok(
        json!({ "operation": operation,"order": result.group.order().to_string(),
        "generators": result.group.generators().map(|p| p.images()).collect::<Vec<_>>(),
        "elapsed_ns": start.elapsed().as_nanos() as u64,"rbase": result.rbase.points,
        "stats": { "nodes": result.stats.nodes,"leaves": result.stats.leaves,"trace_pruned": result.stats.trace_pruned,
            "orbit_pruned": result.stats.orbit_pruned,"group_rebuilds": result.stats.group_rebuilds,
            "constraint_pruned":result.stats.constraint_pruned,"group_preparations":result.stats.group_preparations,
            "coset_returns":result.stats.coset_returns,"peak_memory_bytes":result.stats.peak_memory_bytes } }),
    )
}

/// A composite object: a number is a point, `{"set":[...]}` and
/// `{"tuple":[...]}` nest, `{"const":k}` is fixed by every permutation.
fn parse_structure(value: &Value) -> Result<Structure> {
    if let Some(point) = value.as_u64() {
        return Ok(Structure::Point(
            u32::try_from(point).map_err(|_| "point does not fit u32")?,
        ));
    }
    let object = value
        .as_object()
        .filter(|o| o.len() == 1)
        .ok_or("a structure is a point, {\"set\":[...]}, {\"tuple\":[...]} or {\"const\":k}")?;
    let (kind, inner) = object.iter().next().expect("one entry");
    match kind.as_str() {
        "const" => Ok(Structure::Constant(
            inner.as_u64().ok_or("const must be a u64")?,
        )),
        "set" | "tuple" => {
            let items = inner
                .as_array()
                .ok_or("set and tuple take arrays")?
                .iter()
                .map(parse_structure)
                .collect::<Result<Vec<_>>>()?;
            Ok(if kind == "set" {
                Structure::Set(items)
            } else {
                Structure::Tuple(items)
            })
        }
        _ => Err("unknown structure kind".into()),
    }
}

fn perm(request: &Value) -> Result<Value> {
    let p = permutation(&request["left"])?;
    let q = permutation(&request["right"])?;
    let exponent = request
        .get("exponent")
        .map(|v| v.as_i64().ok_or("exponent must be an i64"))
        .transpose()?
        .unwrap_or(1);
    Ok(
        json!({ "compose": p.compose(&q)?.images(), "inverse": p.inverse().images(), "power": p.pow(exponent).images() }),
    )
}

fn realize(request: &Value) -> Result<Value> {
    let host_text = request["host_graph6"]
        .as_str()
        .ok_or("host_graph6 must be a string")?;
    let host = realization::from_graph6(host_text)?;
    let operation = request
        .get("operation")
        .and_then(Value::as_str)
        .unwrap_or("analyze");
    let config = config(request)?;
    if operation == "check" {
        let spec: realization::TypeSpec = serde_json::from_value(request["spec"].clone())?;
        let (_, validated) = spec.validate()?;
        let matches = realization::check(&validated, &host, config).map_err(|e| e.to_string())?;
        return Ok(
            json!({"operation": operation, "matches": matches, "complete": true,
            "backend":"caylex+rust_drlib", "scope":"this_host"}),
        );
    }
    if operation != "analyze" {
        return Err("realize operation must be analyze or check".into());
    }
    let probe_text = request["probe_graph6"]
        .as_str()
        .ok_or("probe_graph6 must be a string")?;
    let probe = realization::from_graph6(probe_text)?;
    let analysis = realization::analyze(&probe, &host, config).map_err(|e| e.to_string())?;
    let native_probe =
        realization::native::copies::Probe::new(&realization::to_native_graph(&probe)?)?;
    let result = analysis.result;
    let type_key = result
        .ty
        .as_ref()
        .map(|ty| realization::native::types::type_key(&native_probe, ty))
        .transpose()?;
    Ok(
        json!({"operation":operation, "backend":"caylex+rust_drlib", "native_canonical_backend_version":realization::native::aut::CANONICAL_BACKEND_VERSION, "complete":true, "scope":"this_host",
        "copies": result.ncopies.to_string(), "covers_host":result.c1, "copy_transitive":result.t,
        "automorphism_order":analysis.automorphisms.order().to_string(),
        "subgroup_generators":result.ty.as_ref().map(|ty|ty.h.generators()),
        "fusion_partition":result.ty.as_ref().map(|ty|&ty.pi), "type_key":type_key,
        "marking":result.f0}),
    )
}

#[derive(Parser)]
#[command(
    name = "caylex dr",
    about = "Native graph realization, scans and orbit-presheaf theory"
)]
struct NativeDrCli {
    #[command(subcommand)]
    command: realization::native::cli::DrCommand,
}

fn run() -> Result<()> {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let mut global_limits = limits::flags(&mut args)?;
    let json_command = args.first().is_some_and(|command| {
        matches!(
            command.as_str(),
            "group"
                | "graph6"
                | "canonical"
                | "factorize"
                | "realize"
                | "graph"
                | "structure"
                | "isomorphic"
                | "digraph"
                | "search"
                | "perm"
        )
    });
    // The unsupervised parent never reads or parses untrusted JSON, even when
    // the only resource limits are fields inside that as-yet-unparsed JSON.
    if !limits::is_worker() && (json_command || limits::enabled(global_limits)) {
        if json_command {
            global_limits = limits::json_envelope(global_limits);
        }
        let output = limits::supervise(&args, global_limits, None, false)?;
        use std::io::Write;
        io::stdout().write_all(&output)?;
        return Ok(());
    }
    let _worker_scope = limits::worker_scope()?;
    if args == ["--version"] || args == ["-V"] {
        println!(
            "caylex {} (engine {}; canonical code {})",
            env!("CARGO_PKG_VERSION"),
            caylex_core::ENGINE_VERSION,
            CANONICAL_CODE_VERSION
        );
        return Ok(());
    }
    if args.first().is_some_and(|s| s == "dr") {
        let cli = NativeDrCli::parse_from(
            std::iter::once("caylex dr".to_string()).chain(args.into_iter().skip(1)),
        );
        return realization::run_dr(cli.command, SearchConfig::default())
            .map_err(|e| e.to_string().into());
    }
    if args.is_empty() || args == ["--help"] || args == ["-h"] {
        println!(
            "Caylex — exact finite permutation groups\n\n  caylex demo\n  caylex group <input.json|->\n  caylex graph <input.json|->\n  caylex structure <input.json|->\n  caylex isomorphic <input.json|->\n  caylex graph6 <input.json|->\n  caylex canonical <input.json|->\n  caylex factorize <input.json|->\n  caylex digraph <input.json|->\n  caylex search <input.json|->\n  caylex perm <input.json|->\n  caylex realize <input.json|->\n  caylex dr <analyse|profile|joint|scan|target|...> [options]\n\nGlobal flags: --time-limit-ms N --memory-limit-bytes N (whole command).\nInput may be one object or an array of requests. Points are ZERO BASED.\nProducts use GAP's right action. Orders are exact decimal strings.\nDiagnostics go to stderr; failures exit nonzero without a partial JSON result."
        );
        return Ok(());
    }
    if args == ["demo"] {
        let output = group(&json!({ "degree": 4, "generators": [[1,2,3,0],[1,0,2,3]],
            "queries": [[2,1,0,3]], "stabilizer_points": [0] }))?;
        println!("{}", serde_json::to_string_pretty(&output)?);
        return Ok(());
    }
    if args.len() != 2 {
        return Err("expected command and JSON file; see --help".into());
    }
    let handler: fn(&Value) -> Result<Value> = match args[0].as_str() {
        "group" => group,
        "graph6" => graph6,
        "canonical" => canonical,
        "factorize" => factorize,
        "realize" => realize,
        "graph" => graph,
        "structure" => structure,
        "isomorphic" => isomorphic,
        "digraph" => digraph,
        "search" => search,
        "perm" => perm,
        _ => return Err("unknown command; see --help".into()),
    };
    let input = if args[1] == "-" {
        limits::read_json_input(io::stdin().lock())?
    } else {
        limits::read_json_input(std::fs::File::open(&args[1])?)?
    };
    let request: Value = serde_json::from_slice(&input)?;
    drop(input);
    let output = if let Some(requests) = request.as_array() {
        Value::Array(
            requests
                .iter()
                .map(|request| limits::request(&args[0], handler, request))
                .collect::<Result<_>>()?,
        )
    } else {
        limits::request(&args[0], handler, &request)?
    };
    let encoded = serde_json::to_string_pretty(&output)?;
    caylex_core::resources::checkpoint()?;
    println!("{encoded}");
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("caylex: {error}");
        std::process::exit(1);
    }
}
