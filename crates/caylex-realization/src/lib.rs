//! The user's realization theory with Caylex-computed full host automorphisms.
//! The imported native engine remains available as [`native`]; the validated
//! model and legacy external backend remain available as [`model`].
use std::collections::HashMap;

use anyhow::{Result, ensure};
use caylex_bsgs::PermutationGroup;
use caylex_graph::{Graph, SearchConfig};
use caylex_permutation::Permutation;
pub use condense::realization_type::{RealizationClass, RealizationRequest, TypeSpec};
pub use condense::realize as model;
use native::{copies::Probe, types::Mode};
pub use rust_drlib as native;

/// Convert an uncoloured Caylex graph without silently discarding colours.
pub fn to_native_graph(graph: &Graph) -> Result<native::graph::Graph> {
    ensure!(
        graph.colors().windows(2).all(|w| w[0] == w[1]),
        "realization theory uses uncoloured graphs; vertex colours would be lost"
    );
    let mut edges = Vec::new();
    for a in 0..graph.degree() as u32 {
        for &b in graph.neighbors(a)? {
            if a < b {
                edges.push((a as usize, b as usize));
            }
        }
    }
    native::graph::Graph::from_edges(graph.degree(), &edges)
}

pub fn from_native_graph(graph: &native::graph::Graph) -> Result<Graph> {
    let edges = graph
        .edges()
        .into_iter()
        .map(|(a, b)| Ok((u32::try_from(a)?, u32::try_from(b)?)))
        .collect::<Result<Vec<_>>>()?;
    Ok(Graph::new(vec![0; graph.n()], &edges)?)
}

pub fn from_graph6(graph6: &str) -> Result<Graph> {
    let _validated = model::graph::FiniteGraph::from_graph6(graph6)?;
    Ok(Graph::from_graph6(graph6)?)
}

pub fn from_native_group(group: &native::perm::PermGroup) -> Result<PermutationGroup> {
    let generators = group
        .generators()
        .iter()
        .map(|p| Permutation::new(p.clone()))
        .collect::<caylex_core::Result<_>>()?;
    Ok(PermutationGroup::new(group.degree(), generators)?)
}

/// The legacy group-order API saturates at u128::MAX; Caylex's order stays exact.
pub fn to_native_group(group: &PermutationGroup) -> native::perm::PermGroup {
    let generators = group.generators().map(|p| p.images().to_vec()).collect();
    let order = group.order().to_u128().unwrap_or(u128::MAX);
    native::perm::PermGroup::with_known_order(group.degree(), generators, order)
}

#[derive(Clone, Debug)]
pub struct Analysis {
    pub result: native::analyse::Analysis,
    pub automorphisms: PermutationGroup,
}

/// Exact analysis of one finite host. Absence in this host is not a
/// non-realizability theorem. This adapter bounds probes to 1..=7 and hosts to 64.
pub fn analyze(probe: &Graph, host: &Graph, config: SearchConfig) -> Result<Analysis> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    ensure!(
        (1..=7).contains(&probe.degree()),
        "probe order must be in 1..=7"
    );
    ensure!(
        host.degree() <= 64,
        "the validated realization adapter supports hosts up to 64 vertices"
    );
    let probe = Probe::new(&to_native_graph(probe)?)?;
    analyze_native(&probe, &to_native_graph(host)?, config)
}

/// Native graph entry point used by the integrated dr commands. The 64-vertex
/// compatibility-model bound does not apply here; search limits still do.
pub fn analyze_native(
    probe: &Probe,
    host: &native::graph::Graph,
    config: SearchConfig,
) -> Result<Analysis> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    ensure!((1..=7).contains(&probe.k), "probe order must be in 1..=7");
    // Only the group is needed: disconnected hosts, joins and twin classes
    // are assembled structurally instead of searched.
    let automorphisms = from_native_graph(host)?
        .analyze_structural(config)?
        .automorphisms;
    analyze_with_automorphisms(probe, host, &automorphisms, config)
}

fn analyze_with_automorphisms(
    probe: &Probe,
    native_host: &native::graph::Graph,
    full_group: &PermutationGroup,
    config: SearchConfig,
) -> Result<Analysis> {
    let automorphisms = full_group.clone();
    let bw = probe.work_graph(native_host);
    let n = bw.n();
    let k = probe.k;
    let mut result = native::analyse::Analysis {
        n,
        ncopies: 0,
        c1: false,
        t: false,
        aut_size: automorphisms.order().to_u128().unwrap_or(u128::MAX),
        ty: None,
        f0: None,
        orbits_of_b: 0,
    };
    let orbs = automorphisms.orbits();
    result.orbits_of_b = orbs.len();
    if n < k {
        return Ok(Analysis {
            result,
            automorphisms,
        });
    }
    // Every rooted enumeration counter is bounded by the number of ordered
    // injective k-tuples. Reject an unsupported numeric range before counting.
    let mut embedding_bound = 1u128;
    for i in 0..k {
        embedding_bound = embedding_bound
            .checked_mul((n - i) as u128)
            .ok_or_else(|| anyhow::anyhow!("embedding count range exceeds u128"))?;
    }
    let mut oid = vec![0usize; n];
    for (i, o) in orbs.iter().enumerate() {
        for &v in o {
            oid[v as usize] = i;
        }
    }
    let mut c1 = true;
    let mut total: u128 = 0;
    let mut f0: Option<Vec<usize>> = None;
    // In a homogeneous host every k-subset either induces the probe or none
    // does. Count binomially instead of enumerating rooted embeddings; e.g.
    // K7 in K35 already has millions of copies. The stabilizer still certifies
    // the copy action below, with arbitrary-precision host orders.
    let pairs = n * n.saturating_sub(1) / 2;
    let uniform = if bw.edge_count() == 0 || bw.edge_count() == pairs {
        let probe_pairs = k * k.saturating_sub(1) / 2;
        let matching = if bw.edge_count() == 0 {
            probe.yw.edge_count() == 0
        } else {
            probe.yw.edge_count() == probe_pairs
        };
        let mut through = 1u128;
        if matching {
            for i in 0..k - 1 {
                through = through * (n - 1 - i) as u128 / (i + 1) as u128;
            }
        }
        Some(if matching { through } else { 0 })
    } else {
        None
    };
    for o in &orbs {
        caylex_core::resources::checkpoint()?;
        let rep = o[0] as usize;
        let c = uniform.unwrap_or_else(|| native::copies::copies_through(probe, &bw, rep));
        if c == 0 {
            c1 = false;
        }
        total = total
            .checked_add(
                (o.len() as u128)
                    .checked_mul(c)
                    .ok_or_else(|| anyhow::anyhow!("copy count exceeds u128"))?,
            )
            .ok_or_else(|| anyhow::anyhow!("copy count exceeds u128"))?;
        if c > 0 && f0.is_none() {
            f0 = native::copies::one_copy_through(probe, &bw, rep);
        }
    }
    caylex_core::resources::checkpoint()?;
    debug_assert_eq!(total % k as u128, 0);
    let ncopies = total / k as u128;
    result.ncopies = ncopies;
    result.c1 = c1;
    let Some(f0) = f0 else {
        return Ok(Analysis {
            result,
            automorphisms,
        });
    };
    let s0: Vec<u32> = f0.iter().map(|&v| v as u32).collect();
    let stab = caylex_search::set_stabilizer(&automorphisms, &s0, config)?.group;
    let mut expected_aut_order = stab.order();
    expected_aut_order.multiply_u128(ncopies);
    result.t = automorphisms.order() == expected_aut_order;

    let mut h_caylex = PermutationGroup::new(k, vec![])?;
    if probe.aut_size > 1 {
        for generator in stab.generators() {
            let images: Vec<u32> = f0
                .iter()
                .map(|&v| {
                    let target = generator.images()[v] as usize;
                    f0.iter()
                        .position(|&w| w == target)
                        .expect("set_stabilizer preserves S0") as u32
                })
                .collect();
            let p = Permutation::new(images)?;
            if !p.is_identity() && !h_caylex.contains(&p)? {
                h_caylex.adjoin_generator(p)?;
                if h_caylex.order().to_u128() == Some(probe.aut_size) {
                    break;
                }
            }
        }
    }
    let hg = to_native_group(&h_caylex);
    let mut lab = HashMap::new();
    let pi: Vec<u8> = f0
        .iter()
        .map(|&v| {
            let next = lab.len() as u8;
            *lab.entry(oid[v]).or_insert(next)
        })
        .collect();
    result.ty = Some(native::types::Type::new(hg, &pi));
    result.f0 = Some(f0);
    Ok(Analysis {
        result,
        automorphisms,
    })
}

/// Decide membership in R(Y,H), R1(Y,H), R+(Y,H,pi), or R1+(Y,H,pi)
/// for this host, using one simultaneous conjugacy of H and pi.
pub fn check(request: &RealizationRequest, host: &Graph, config: SearchConfig) -> Result<bool> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let probe_graph = from_graph6(&request.probe().graph6()?)?;
    let analysis = analyze(&probe_graph, host, config)?;
    let mode = match request.class() {
        RealizationClass::R => Mode::Dr0,
        RealizationClass::R1 => Mode::Dr1,
        RealizationClass::RPlus => Mode::Dr0Plus,
        RealizationClass::R1Plus => Mode::Dr1Plus,
    };
    if !analysis.result.realization(mode) {
        return Ok(false);
    }
    let k = probe_graph.degree();
    let target_order = request.group().order() as u128;
    let mut caylex_group = PermutationGroup::new(k, vec![])?;
    if target_order > 1 {
        for elem in request.group().elements() {
            let images: Vec<u32> = elem.images().iter().map(|&v| v as u32).collect();
            let p = Permutation::new(images)?;
            if !p.is_identity() && !caylex_group.contains(&p)? {
                caylex_group.adjoin_generator(p)?;
                if caylex_group.order().to_u128() == Some(target_order) {
                    break;
                }
            }
        }
    }
    let group = to_native_group(&caylex_group);
    let labels = request
        .fusion()
        .map(|p| p.blocks().iter().map(|&x| x as u8).collect())
        .unwrap_or_else(|| vec![0; k]);
    let wanted = native::types::Type::new(group, &labels);
    let probe = Probe::new(&to_native_graph(&probe_graph)?)?;
    native::types::types_match(
        &probe,
        analysis.result.ty.as_ref().expect("nonempty analysis"),
        &wanted,
        mode,
    )
}

/// Construct an orbit presheaf from a Caylex subgroup. The caller owns the host
/// for the presheaf's lifetime. All generators are checked as automorphisms.
pub fn orbit_presheaf<'a>(
    host: &'a native::graph::Graph,
    group: &PermutationGroup,
    limit: usize,
) -> Result<native::category::OrbitPresheaf<'a>> {
    ensure!(group.degree() == host.n(), "group and host degrees differ");
    let native_group = to_native_group(group);
    ensure!(
        native::aut::verify_automorphism_subgroup(host, &native_group),
        "group does not preserve the host"
    );
    let order = group.order().to_u128().unwrap_or(u128::MAX);
    Ok(native::category::OrbitPresheaf::with_order(
        host,
        native_group.generators().to_vec(),
        order,
        limit,
    ))
}

/// Joint analysis with one full Caylex automorphism computation shared by all probes.
pub fn analyze_family(
    family: &native::joint::Family,
    host: &native::graph::Graph,
    config: SearchConfig,
) -> Result<(native::joint::JointAnalysis, PermutationGroup)> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    ensure!(
        family.probes.iter().all(|p| (1..=7).contains(&p.k)),
        "probe order must be in 1..=7"
    );
    let group = from_native_graph(host)?
        .analyze_structural(config)?
        .automorphisms;
    let per = family
        .probes
        .iter()
        .map(|p| analyze_with_automorphisms(p, host, &group, config).map(|a| a.result))
        .collect::<Result<Vec<_>>>()?;
    let mut orbit_ids = vec![0; host.n()];
    let orbits = group.orbits();
    for (i, orbit) in orbits.iter().enumerate() {
        for &v in orbit {
            orbit_ids[v as usize] = i;
        }
    }
    let phi = per
        .iter()
        .map(|a| {
            a.f0.as_ref()
                .map(|f| f.iter().map(|&v| orbit_ids[v]).collect())
        })
        .collect();
    let result = native::joint::JointAnalysis {
        n: host.n(),
        aut_size: group.order().to_u128().unwrap_or(u128::MAX),
        n_orbits: orbits.len(),
        per,
        phi,
    };
    Ok((result, group))
}

fn native_graph_argument(text: &str) -> Result<native::graph::Graph> {
    let contents;
    let value = if let Some(path) = text.strip_prefix('@') {
        contents = std::fs::read_to_string(path)?;
        contents.as_str()
    } else {
        text
    };
    let graph = Graph::from_graph6(value)?;
    to_native_graph(&graph)
}

/// Integrated native CLI routes. Other legacy search/configuration commands
/// remain available through their original implementation.
pub fn run_dr(command: native::cli::DrCommand, config: SearchConfig) -> Result<()> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    use serde_json::json;
    let mut output = match command {
        native::cli::DrCommand::Analyse(args) => {
            let mode = Mode::parse(&args.mode)?;
            let probe = Probe::new(&native_graph_argument(&args.probe)?)?;
            let host = native_graph_argument(&args.host)?;
            let analysis = analyze_native(&probe, &host, config)?;
            let result = analysis.result;
            let key = match (&result.ty, probe.aut_elems.is_some()) {
                (Some(ty), true) => Some(if mode.match_pi() {
                    native::types::type_key(&probe, ty)?
                } else {
                    native::types::h_type_key(&probe, &ty.h)?
                }),
                _ => None,
            };
            json!({"backend":"caylex","mode":args.mode,"host_order":result.n,"copies":result.ncopies.to_string(),
                "aut_order":analysis.automorphisms.order().to_string(),"T":result.t,"C1":result.c1,
                "realization":result.realization(mode),"type":result.ty.as_ref().map(|t|t.describe()),"type_key":key})
        }
        native::cli::DrCommand::Profile(args) => {
            let y = native_graph_argument(&args.probe)?;
            let host = native_graph_argument(&args.host)?;
            let probe = Probe::new(&y)?;
            let analysis = analyze_native(&probe, &host, config)?;
            let presheaf = orbit_presheaf(&host, &analysis.automorphisms, args.limit)?;
            let realization =
                native::category::Realization::from_analysis(&y, &analysis.result, &presheaf)?;
            let levels = native::category::profile(&realization, args.max_order)?;
            let rows:Vec<_>=levels.iter().map(|l|json!({"object":l.graph6,"order":l.order,"host_orbits":l.host_orbits,
                "probe_embeddings":l.probe_embeddings,"image_classes":l.image_classes,"surjective":l.surjective})).collect();
            json!({"backend":"caylex","aut_order":analysis.automorphisms.order().to_string(),"T":analysis.result.t,"C1":analysis.result.c1,"levels":rows})
        }
        native::cli::DrCommand::Joint(args) => {
            let mode = Mode::parse(&args.mode)?;
            let graphs = args
                .probes
                .split(',')
                .map(native_graph_argument)
                .collect::<Result<Vec<_>>>()?;
            let family = native::joint::Family::new(&graphs)?;
            let host = native_graph_argument(&args.host)?;
            let (joint, group) = analyze_family(&family, &host, config)?;
            let probes:Vec<_>=family.probes.iter().zip(&joint.per).zip(&joint.phi).map(|((p,a),phi)|json!({
                "probe":p.y.to_graph6(),"copies":a.ncopies.to_string(),"T":a.t,"C1":a.c1,"type":a.ty.as_ref().map(|t|t.describe()),"phi":phi})).collect();
            let key = if joint.per.iter().all(|a| a.t && a.ty.is_some()) {
                Some(native::joint::joint_key(&family, &joint)?)
            } else {
                None
            };
            json!({"backend":"caylex","host_order":joint.n,"aut_order":group.order().to_string(),"vertex_orbits":joint.n_orbits,
                "realization":joint.realization(mode),"embeddings_between_probes":family.has_embeddings_between(),"joint_key":key,
                "incidence_cycle_rank":joint.incidence_cycle_rank(),"probes":probes})
        }
        other => return native::cli::run(other),
    };
    output["native_canonical_backend_version"] = json!(native::aut::CANONICAL_BACKEND_VERSION);
    let encoded = serde_json::to_string(&output)?;
    caylex_core::resources::checkpoint()?;
    println!("{encoded}");
    Ok(())
}
