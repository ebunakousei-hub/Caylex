//! `condense dr ...`: command-line front end of the native drlib port.

use std::io::Write as _;

use anyhow::Result;
use clap::{Args, Subcommand};
use serde_json::json;

use super::analyse::{AnalyseOpts, analyse};
use super::aut::automorphism_group;
use super::category::{OrbitPresheaf, Realization, profile};
use super::copies::Probe;
use super::graph::Graph;
use super::scan::{ScanOpts, scan_geng, scan_n};
use super::types::{Mode, all_types, h_type_key, type_key};

#[derive(Debug, Subcommand)]
pub enum DrCommand {
    /// Decide which type of the probe a host realizes (native `DR_Analyse`).
    Analyse(AnalyseArgs),
    /// List all types of a probe up to simultaneous conjugacy (`DR_AllTypes`).
    Types(TypesArgs),
    /// Scan all connected hosts of a given order (`DR_ScanGraphs`).
    Scan(ScanArgs),
    /// Search for a host realizing a given type by coset construction (`DR_TargetSearch`).
    Target(TargetArgs),
    /// Re-verify the witnesses in a drlib JSON-lines results file with the native engine.
    Verify(VerifyArgs),
    /// Export the C4+leaf Z2 construction space as CEGAR JSON lines (`DR_ExportZ2Configs`).
    Config(ConfigArgs),
    /// Scan only the types not yet known (`DR_ScanMissing`).
    Missing(MissingArgs),
    /// Orbit-presheaf profile of a realization at every induced subobject of the probe.
    Profile(ProfileArgs),
    /// Simultaneous analysis of a host against a family of probes (types and joint fusion).
    Joint(JointArgs),
    /// Joint keys realized by all connected hosts of one order (family scan).
    JointScan(JointScanArgs),
}

#[derive(Debug, Args)]
pub struct JointArgs {
    /// Comma-separated probe graph6 strings (e.g. `Bw,Cr`).
    #[arg(long)]
    pub probes: String,
    #[arg(long)]
    pub host: String,
    #[arg(long, default_value = "DR1+")]
    pub mode: String,
}

#[derive(Debug, Args)]
pub struct JointScanArgs {
    #[arg(long)]
    probes: String,
    #[arg(long)]
    n: usize,
    #[arg(long, default_value = "DR1+")]
    mode: String,
    #[arg(long)]
    geng: Option<String>,
    #[arg(long)]
    jobs: Option<usize>,
    #[arg(long)]
    no_filter: bool,
}

#[derive(Debug, Args)]
pub struct AnalyseArgs {
    #[arg(long)]
    pub probe: String,
    #[arg(long)]
    pub host: String,
    /// DR1+ (default), DR1, DR0+ or DR0.
    #[arg(long, default_value = "DR1+")]
    pub mode: String,
}

#[derive(Debug, Args)]
pub struct TypesArgs {
    #[arg(long)]
    probe: String,
}

#[derive(Debug, Args)]
pub struct ScanArgs {
    #[arg(long)]
    probe: String,
    /// Host order.
    #[arg(long)]
    n: usize,
    #[arg(long, default_value = "DR1+")]
    mode: String,
    #[arg(long)]
    jobs: Option<usize>,
    /// Disable the necessary-condition filters (for auditing).
    #[arg(long)]
    no_filter: bool,
    /// Use nauty's geng (path or name) instead of the native generator.
    #[arg(long)]
    geng: Option<String>,
}

#[derive(Debug, Args)]
pub struct TargetArgs {
    #[arg(long)]
    probe: String,
    /// Target type given by a JSON spec (`subgroup_generators` 0-based, `fusion_partition`).
    #[arg(long, conflicts_with = "like")]
    spec: Option<std::path::PathBuf>,
    /// Target the type realized by this host graph (graph6).
    #[arg(long)]
    like: Option<String>,
    #[arg(long, default_value = "DR1+")]
    mode: String,
    /// Largest group order in the built-in group list.
    #[arg(long, default_value_t = 24)]
    max_order: usize,
    /// JSON file with extra groups to search (in addition to the built-in list).
    #[arg(long)]
    groups: Option<std::path::PathBuf>,
    #[arg(long, default_value_t = 40)]
    max_vertices: usize,
    #[arg(long, default_value_t = 1)]
    max_extra: usize,
    /// Wall-clock limit in seconds.
    #[arg(long)]
    time_limit: Option<u64>,
    /// Collect all hits instead of stopping at the first.
    #[arg(long)]
    all: bool,
    /// Random sampling search (`DR_RandomTargetSearch`) instead of the systematic one.
    #[arg(long)]
    random: bool,
    /// Random search: subsets of free orbitals tried per configuration.
    #[arg(long, default_value_t = 4)]
    trials: usize,
    /// Random search: inclusion percentage of each free orbital.
    #[arg(long, default_value_t = 20)]
    percent: u32,
    #[arg(long, default_value_t = 1)]
    seed: u64,
    /// Random search: stop after this many draws.
    #[arg(long, default_value_t = 1_000_000)]
    max_samples: u64,
    /// Resume file: finished groups are recorded and skipped on the next run.
    #[arg(long)]
    checkpoint: Option<std::path::PathBuf>,
    /// Also search the automorphism groups of connected graphs with up to N vertices.
    #[arg(long)]
    graph_groups: Option<usize>,
    /// Disable the `kill` pruning of free-orbital combinations.
    #[arg(long)]
    no_kill: bool,
    /// Disable the merging of equivalent epimorphisms (for audits).
    #[arg(long)]
    no_reduce_phi: bool,
    /// Disable the Aut(G)-orbit reduction of the subgroup K (for audits).
    #[arg(long)]
    no_reduce_aut: bool,
    /// Disable the 2-closure admissibility test (for audits).
    #[arg(long)]
    no_closure: bool,
    /// Require the group to be 2-closed (exhaustive search for G = Aut(B)).
    #[arg(long)]
    exact_closure: bool,
    /// Disable the orbit profile pre-check (`DR_GProfileOK`) before the exact analysis (for audits).
    #[arg(long)]
    no_profile: bool,
    /// drlib `exact` free-orbital search: only hosts on whose copies G is transitive
    /// (keeps every realization with Aut(B) = G), found by DPLL with learned clauses.
    /// Use with a large --max-extra (e.g. 1000 = any number of free orbitals).
    #[arg(long)]
    dpll: bool,
    /// Point stabilizers of blocks moved by a point stabilizer of H must be non-normal (drlib `nonNormal`).
    #[arg(long)]
    non_normal: bool,
    /// drlib `exact = true`: --dpll, --non-normal and --exact-closure together (hosts with G = Aut(B)).
    #[arg(long)]
    exact: bool,
    /// Extra G-orbits without probe vertices (drlib `spectatorOrbits`).
    #[arg(long, default_value_t = 0)]
    spectators: usize,
    /// Smallest host order (drlib `minVertices`).
    #[arg(long, default_value_t = 0)]
    min_vertices: usize,
    /// Largest |P_beta|/|Q_beta| (drlib `maxStabExt`).
    #[arg(long)]
    max_stab_ext: Option<usize>,
}

#[derive(Debug, Args)]
pub struct VerifyArgs {
    /// JSON-lines file written by drlib (`DR_AppendResult`).
    #[arg(long)]
    file: std::path::PathBuf,
    /// Skip witnesses with more vertices than this.
    #[arg(long, default_value_t = 400)]
    max_n: usize,
    #[arg(long)]
    limit: Option<usize>,
}

#[derive(Debug, Args)]
pub struct ConfigArgs {
    /// JSON file with the groups (`name`, `degree`, `generators`, 0-based images).
    #[arg(long)]
    groups: std::path::PathBuf,
    #[arg(long)]
    max_vertices: usize,
    /// Output JSON-lines file (default: standard output).
    #[arg(long)]
    out: Option<std::path::PathBuf>,
}

#[derive(Debug, Args)]
pub struct MissingArgs {
    #[arg(long)]
    probe: String,
    #[arg(long, default_value_t = 1)]
    nmin: usize,
    #[arg(long)]
    nmax: usize,
    #[arg(long, default_value = "DR1+")]
    mode: String,
    /// Result files (drlib JSON lines) whose types count as known.
    #[arg(long)]
    known: Vec<std::path::PathBuf>,
    #[arg(long)]
    geng: Option<String>,
    #[arg(long)]
    jobs: Option<usize>,
}

#[derive(Debug, Args)]
pub struct ProfileArgs {
    #[arg(long)]
    pub probe: String,
    #[arg(long)]
    pub host: String,
    #[arg(long, default_value_t = 6)]
    pub max_order: usize,
    /// Maximum number of orbit classes stored per level.
    #[arg(long, default_value_t = 5_000_000)]
    pub limit: usize,
}

pub fn run(cmd: DrCommand) -> Result<()> {
    match cmd {
        DrCommand::Analyse(a) => {
            let mode = Mode::parse(&a.mode)?;
            let p = Probe::new(&Graph::from_graph6(&g6arg(&a.probe)?)?)?;
            let b = Graph::from_graph6(&g6arg(&a.host)?)?;
            let r = analyse(&p, &b, &AnalyseOpts::default());
            let key = match (&r.ty, p.aut_elems.is_some()) {
                (Some(t), true) => Some(if mode.match_pi() {
                    type_key(&p, t)?
                } else {
                    h_type_key(&p, &t.h)?
                }),
                _ => None,
            };
            out(&json!({
                "mode": a.mode, "host_order": r.n, "copies": r.ncopies.to_string(), "aut_order": r.aut_size.to_string(),
                "T": r.t, "C1": r.c1, "realization": r.realization(mode),
                "type": r.ty.as_ref().map(|t| t.describe()), "type_key": key,
                "f0": r.f0.as_ref().map(|f| f.iter().map(|x| x + 1).collect::<Vec<_>>()),
            }))
        }
        DrCommand::Types(a) => {
            let p = Probe::new(&Graph::from_graph6(&g6arg(&a.probe)?)?)?;
            let ts = all_types(&p)?;
            let list: Vec<_> = ts
                .iter()
                .map(|t| json!({"type": t.describe(), "key": type_key(&p, t).unwrap()}))
                .collect();
            out(
                &json!({"probe": a.probe, "aut_order": p.aut_size.to_string(), "count": ts.len(), "types": list}),
            )
        }
        DrCommand::Scan(a) => {
            let p = Probe::new(&Graph::from_graph6(&g6arg(&a.probe)?)?)?;
            let mut opts = ScanOpts {
                mode: Mode::parse(&a.mode)?,
                filter: !a.no_filter,
                ..Default::default()
            };
            if let Some(j) = a.jobs {
                opts.jobs = j;
            }
            let res = match &a.geng {
                Some(g) => scan_geng(&p, g, a.n, &opts)?,
                None => scan_n(&p, a.n, &opts)?,
            };
            let entries: Vec<_> = res
                .sorted()
                .iter()
                .map(|(k, e)| json!({"key": k, "type": e.ty.describe(), "count": e.count, "witnesses": e.witnesses}))
                .collect();
            let s = &res.stats;
            out(&json!({
                "probe": a.probe, "n": a.n, "mode": a.mode, "types": entries.len(), "realizations": s.realizations,
                "stats": {"read": s.read, "exact_tests": s.exact_tests, "rejected_degrees": s.rejected_degrees,
                          "rejected_wl": s.rejected_wl, "rejected_no_cover": s.rejected_no_cover,
                          "rejected_profile": s.rejected_profile, "rejected_target": s.rejected_target},
                "entries": entries,
            }))
        }
        DrCommand::Target(a) => {
            let y = Graph::from_graph6(&g6arg(&a.probe)?)?;
            let p = Probe::new(&y)?;
            let mode = Mode::parse(&a.mode)?;
            let target = match (&a.like, &a.spec) {
                (Some(h), _) => {
                    let an = analyse(
                        &p,
                        &Graph::from_graph6(&g6arg(h)?)?,
                        &AnalyseOpts::default(),
                    );
                    anyhow::ensure!(
                        an.realization(mode),
                        "the host does not realize any type in mode {}",
                        a.mode
                    );
                    an.ty.unwrap()
                }
                (None, Some(path)) => {
                    let v: serde_json::Value =
                        serde_json::from_str(&std::fs::read_to_string(path)?)?;
                    let gens: Vec<Vec<u32>> =
                        serde_json::from_value(v["subgroup_generators"].clone())?;
                    let pi: Vec<u8> =
                        serde_json::from_value::<Vec<u64>>(v["fusion_partition"].clone())?
                            .iter()
                            .map(|&x| x as u8)
                            .collect();
                    let t = super::types::Type::new(super::perm::PermGroup::new(p.k, gens), &pi);
                    anyhow::ensure!(
                        super::types::is_admissible(&p, &t),
                        "the type is not admissible for the probe"
                    );
                    t
                }
                _ => anyhow::bail!("give --spec or --like"),
            };
            let mut groups = super::groups::default_groups(a.max_order);
            if let Some(path) = &a.groups {
                let mut extra =
                    super::groups::groups_from_json(&std::fs::read_to_string(path)?, 1024)?;
                groups.append(&mut extra);
                groups.sort_by_key(|g| g.order());
            }
            if let Some(gn) = a.graph_groups {
                groups.extend(super::groups::graph_like_groups(gn, a.max_order.max(48)));
                groups = super::groups::dedupe_groups(groups);
                groups.sort_by_key(|g| g.order());
            }
            let opts = super::coset::CosetOpts {
                mode,
                max_vertices: a.max_vertices,
                max_extra: a.max_extra,
                stop_at_first: !a.all,
                deadline: a
                    .time_limit
                    .map(|s| std::time::Instant::now() + std::time::Duration::from_secs(s)),
                kill: !a.no_kill,
                reduce_phi: !a.no_reduce_phi,
                reduce_aut: !a.no_reduce_aut,
                closure: !a.no_closure,
                exact_closure: a.exact_closure,
                profile: !a.no_profile,
                dpll: a.dpll,
                non_normal: a.non_normal,
                spectators: a.spectators,
                min_vertices: a.min_vertices,
                max_stab_ext: a.max_stab_ext,
                random: a.random.then_some((a.trials, a.percent)),
                ..Default::default()
            };
            let opts = if a.exact { opts.exact() } else { opts };
            let r = if a.random {
                let secs = a.time_limit.unwrap_or(60);
                super::groups::random_target_search(
                    &p,
                    &target,
                    &groups,
                    &opts,
                    std::time::Instant::now() + std::time::Duration::from_secs(secs),
                    a.max_samples,
                    a.seed,
                )?
            } else {
                super::groups::target_search_resumable(
                    &p,
                    &target,
                    &groups,
                    &opts,
                    a.checkpoint.as_deref(),
                )?
            };
            let found: Vec<_> = r
                .found
                .iter()
                .map(|f| json!({"graph6": f.graph6, "n": f.n, "aut_order": f.aut_order.to_string(), "group": f.group, "extra_orbitals": f.extra_orbitals}))
                .collect();
            let st = &r.stats;
            out(&json!({
                "target": target.describe(), "found": found,
                "stats": {"configs": st.configs, "graphs": st.graphs, "analysed": st.analysed, "duplicates": st.duplicates,
                          "unfaithful": st.unfaithful, "unkillable": st.unkillable, "epis_raw": st.epis_raw, "k_raw": st.k_raw, "closure_rejected": st.closure_rejected, "closure_s0_rejected": st.closure_s0_rejected, "profile_rejected": st.profile_rejected, "dpll_evaluations": st.dpll_evaluations, "dpll_learned": st.dpll_learned, "dpll_clean": st.dpll_clean, "groups_skipped": st.groups_skipped, "normal_skipped": st.normal_skipped, "k_used": st.k_used, "epis_used": st.epis_used, "samples": st.samples, "timed_out": st.timed_out, "groups_tried": groups.len()},
            }))
        }
        DrCommand::Verify(a) => {
            let rows = super::io::read_results(&a.file)?;
            let (mut ok, mut bad, mut skipped) = (0usize, 0usize, 0usize);
            let mut failures = Vec::new();
            let mut probes: std::collections::HashMap<String, Probe> = Default::default();
            for (i, r) in rows.iter().enumerate() {
                if a.limit.is_some_and(|l| i >= l) {
                    break;
                }
                let g6 = r.witness["g6"].as_str().unwrap_or("");
                if g6.is_empty() {
                    skipped += 1;
                    continue;
                }
                let b = Graph::from_graph6(g6)?;
                if b.n() > a.max_n {
                    skipped += 1;
                    continue;
                }
                let key = r.y.to_graph6();
                if !probes.contains_key(&key) {
                    probes.insert(key.clone(), Probe::new(&r.y)?);
                }
                let p = &probes[&key];
                let an = analyse(p, &b, &AnalyseOpts::default());
                let good = an.realization(Mode::Dr1Plus)
                    && super::types::types_match(p, an.ty.as_ref().unwrap(), &r.ty, Mode::Dr1Plus)?;
                if good {
                    ok += 1;
                } else {
                    bad += 1;
                    failures
                        .push(json!({"row": i + 1, "Y": key, "n": b.n(), "T": an.t, "C1": an.c1}));
                }
            }
            out(
                &json!({"file": a.file.display().to_string(), "rows": rows.len(), "verified": ok, "failed": bad, "skipped": skipped, "failures": failures}),
            )
        }
        DrCommand::Config(a) => {
            let groups =
                super::groups::groups_from_json(&std::fs::read_to_string(&a.groups)?, 512)?;
            let mut sink: Box<dyn std::io::Write> = match &a.out {
                Some(p) => Box::new(std::io::BufWriter::new(std::fs::File::create(p)?)),
                None => Box::new(std::io::BufWriter::new(std::io::stdout())),
            };
            for g in &groups {
                let st = super::config::export_z2_configs(g, a.max_vertices, &mut sink)?;
                eprintln!(
                    "config: group={} order={} tuples={} configs={}",
                    g.name,
                    g.order(),
                    st.tuples,
                    st.configs
                );
            }
            sink.flush()?;
            Ok(())
        }
        DrCommand::Missing(a) => {
            let y = Graph::from_graph6(&g6arg(&a.probe)?)?;
            let p = Probe::new(&y)?;
            let mut rows = Vec::new();
            for f in &a.known {
                rows.extend(super::io::read_results(f)?);
            }
            let known = super::io::known_types(&y, &rows);
            let mut opts = ScanOpts {
                mode: Mode::parse(&a.mode)?,
                ..Default::default()
            };
            if let Some(j) = a.jobs {
                opts.jobs = j;
            }
            let r = super::io::scan_missing(&p, a.nmin, a.nmax, &known, &opts, a.geng.as_deref())?;
            let found: Vec<_> = r
                .scan
                .sorted()
                .iter()
                .map(|(k, e)| json!({"key": k, "type": e.ty.describe(), "witnesses": e.witnesses}))
                .collect();
            out(&json!({
                "probe": a.probe, "known_types": known.len(), "found_new": found, "still_missing": r.missing.iter().map(|t| t.describe()).collect::<Vec<_>>(),
                "missing_after_n": r.per_n,
            }))
        }
        DrCommand::Profile(a) => {
            let y = Graph::from_graph6(&g6arg(&a.probe)?)?;
            let b = Graph::from_graph6(&g6arg(&a.host)?)?;
            let p = Probe::new(&y)?;
            // Aut(B) once: shared by the analysis and the orbit presheaf
            let g = automorphism_group(&b, None);
            let an = analyse(
                &p,
                &b,
                &AnalyseOpts {
                    aut: Some(g.clone()),
                },
            );
            let ps = OrbitPresheaf::with_order(&b, g.generators().to_vec(), g.order(), a.limit);
            let r = Realization::from_analysis(&y, &an, &ps)?;
            let lv = profile(&r, a.max_order)?;
            let rows: Vec<_> = lv
                .iter()
                .map(|l| json!({"object": l.graph6, "order": l.order, "host_orbits": l.host_orbits,
                                "probe_embeddings": l.probe_embeddings, "image_classes": l.image_classes,
                                "surjective": l.surjective}))
                .collect();
            out(&json!({"T": an.t, "C1": an.c1, "levels": rows}))
        }
        DrCommand::Joint(a) => {
            let mode = Mode::parse(&a.mode)?;
            let fam = family(&a.probes)?;
            let b = Graph::from_graph6(&g6arg(&a.host)?)?;
            let ja = super::joint::analyse_family(&fam, &b, None);
            let per: Vec<_> = fam
                .probes
                .iter()
                .zip(&ja.per)
                .zip(&ja.phi)
                .map(|((p, an), ph)| {
                    json!({"probe": p.y.to_graph6(), "copies": an.ncopies.to_string(), "T": an.t, "C1": an.c1,
                           "type": an.ty.as_ref().map(|t| t.describe()), "phi": ph})
                })
                .collect();
            let key = if ja.per.iter().all(|x| x.t && x.ty.is_some()) {
                Some(super::joint::joint_key(&fam, &ja)?)
            } else {
                None
            };
            out(
                &json!({"host_order": ja.n, "aut_order": ja.aut_size.to_string(), "vertex_orbits": ja.n_orbits,
                        "realization": ja.realization(mode), "embeddings_between_probes": fam.has_embeddings_between(),
                        "joint_key": key, "incidence_cycle_rank": ja.incidence_cycle_rank(), "probes": per}),
            )
        }
        DrCommand::JointScan(a) => {
            let fam = family(&a.probes)?;
            let mut opts = super::joint::JointScanOpts {
                mode: Mode::parse(&a.mode)?,
                filter: !a.no_filter,
                ..Default::default()
            };
            if let Some(j) = a.jobs {
                opts.jobs = j;
            }
            let r = super::joint::scan_family(&fam, a.n, a.geng.as_deref(), &opts)?;
            let entries: Vec<_> = r
                .entries
                .iter()
                .map(|(k, e)| json!({"joint_key": k, "count": e.count, "types": e.types, "vertex_orbits": e.n_orbits,
                                     "incidence_cycle_rank": e.incidence_cycle_rank, "witnesses": e.witnesses}))
                .collect();
            out(
                &json!({"probes": a.probes, "n": a.n, "mode": a.mode, "embeddings_between_probes": fam.has_embeddings_between(),
                        "joint_keys": entries.len(), "realizations": r.realizations,
                        "stats": {"read": r.read, "filtered": r.filtered, "exact_tests": r.exact_tests}, "entries": entries}),
            )
        }
    }
}

/// A graph6 argument; `@path` reads it from a file (long graph6 strings exceed command-line limits).
fn family(list: &str) -> Result<super::joint::Family> {
    let gs = list
        .split(',')
        .map(|s| Graph::from_graph6(&g6arg(s.trim())?))
        .collect::<Result<Vec<_>>>()?;
    super::joint::Family::new(&gs)
}

fn g6arg(s: &str) -> Result<String> {
    match s.strip_prefix('@') {
        Some(path) => Ok(std::fs::read_to_string(path)?.trim().to_string()),
        None => Ok(s.to_string()),
    }
}

fn out(v: &serde_json::Value) -> Result<()> {
    println!("{}", serde_json::to_string_pretty(v)?);
    Ok(())
}
