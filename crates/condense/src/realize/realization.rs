use std::{
    collections::BTreeSet,
    env,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
};

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::{
    graph::FiniteGraph as Graph,
    realization_type::{
        GraphRealizationType, Permutation, PermutationGroup, RealizationClass, VertexPartition,
    },
};

pub use crate::realization_type::TypeSpec;

const MAX_PROBE_VERTICES: usize = 7;
const MAX_HOST_VERTICES: usize = 64;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ScanResult {
    pub status: String,
    pub complete: bool,
    pub completeness_note: Option<String>,
    pub realization_class: String,
    pub probe_graph6: String,
    pub host_graph6: String,
    pub backend: String,
    pub maximum_copies: usize,
    pub found_types: Vec<FoundType>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CheckResult {
    pub verdict: String,
    pub complete: bool,
    pub completeness_note: Option<String>,
    pub realization_class: String,
    pub probe_graph6: String,
    pub host_graph6: String,
    pub backend: String,
    pub maximum_copies: usize,
    pub target_group_order: usize,
    pub target_fusion_partition: Vec<usize>,
    pub matching_type: Option<FoundType>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct FoundType {
    /// The full subgroup, as permutations of canonical probe labels.
    pub subgroup: Vec<Vec<usize>>,
    /// Canonical block labels for the fusion partition.
    pub fusion_partition: Vec<usize>,
    pub number_of_copies: usize,
    pub automorphism_group_order: String,
}

#[derive(Clone, Debug)]
struct CanonicalType {
    graph_code: u32,
    group: BTreeSet<Vec<usize>>,
    partition: Vec<usize>,
}

#[derive(Clone, Debug)]
struct DrscanRecord {
    graph_code: u32,
    copies: usize,
    automorphism_group_order: String,
    group: BTreeSet<Vec<usize>>,
    partition: Vec<usize>,
}

pub fn find_backend(explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(path) = explicit {
        ensure!(
            path.is_file(),
            "drscan executable not found: {}",
            path.display()
        );
        return Ok(path.to_path_buf());
    }
    if let Some(path) = env::var_os("CONDENSE_DRSCAN") {
        let path = PathBuf::from(path);
        ensure!(
            path.is_file(),
            "CONDENSE_DRSCAN does not name a file: {}",
            path.display()
        );
        return Ok(path);
    }

    let names = if cfg!(windows) {
        ["drscan.exe", "drscan"]
    } else {
        ["drscan", "drscan.exe"]
    };
    for name in names {
        if let Some(path) = find_in_path(name) {
            return Ok(path);
        }
    }

    for candidate in [
        PathBuf::from("DefectRealization_lite")
            .join("drlib")
            .join("bin")
            .join(if cfg!(windows) {
                "drscan.exe"
            } else {
                "drscan"
            }),
        PathBuf::from("drlib").join("bin").join(if cfg!(windows) {
            "drscan.exe"
        } else {
            "drscan"
        }),
    ] {
        if candidate.is_file() {
            return Ok(candidate);
        }
    }

    bail!(
        "drlib drscan was not found. Build the existing drlib backend, then pass \
         --backend <path> or set CONDENSE_DRSCAN. This CLI does not silently replace \
         the exact realization engine."
    )
}

pub fn analyze(
    probe_graph6: &str,
    host_graph6: &str,
    backend: Option<&Path>,
    max_copies: usize,
) -> Result<ScanResult> {
    validate_copy_limit(max_copies)?;
    let probe = Graph::from_graph6(probe_graph6).context("invalid probe graph6")?;
    let host = Graph::from_graph6(host_graph6).context("invalid host graph6")?;
    validate_backend_domain(&probe, &host)?;

    let backend = find_backend(backend)?;
    let records = run_drscan(&backend, &host, probe.order(), max_copies)?;
    let probe_code = canonical_graph_code(&probe);
    let found_types = records
        .into_iter()
        .filter(|record| record.graph_code == probe_code)
        .map(DrscanRecord::into_found_type)
        .collect();
    let (complete, completeness_note) = completeness(&probe, &host, max_copies);
    let probe_graph6 = probe.graph6()?;
    let host_graph6 = host.graph6()?;

    Ok(ScanResult {
        status: if complete { "complete" } else { "partial" }.to_owned(),
        complete,
        completeness_note,
        realization_class: "R1+".to_owned(),
        probe_graph6,
        host_graph6,
        backend: backend.display().to_string(),
        maximum_copies: max_copies,
        found_types,
    })
}

pub fn check(
    spec: &TypeSpec,
    host_graph6: &str,
    backend: Option<&Path>,
    max_copies: usize,
) -> Result<CheckResult> {
    ensure!(
        spec.realization_class == RealizationClass::R1Plus,
        "this backend currently decides only R1+ (Y,H,pi); received {:?}. \
         Other classes are intentionally not approximated by R1+.",
        spec.realization_class
    );
    validate_copy_limit(max_copies)?;

    let (_, request) = spec.validate()?;
    let probe = request.probe().as_ref();
    let host = Graph::from_graph6(host_graph6).context("invalid host graph6")?;
    validate_backend_domain(&probe, &host)?;
    let target_type = request.specified_type()?;
    let target = canonicalize_validated_type(&target_type)?;
    let backend = find_backend(backend)?;
    let records = run_drscan(&backend, &host, probe.order(), max_copies)?;
    let matching_record = records.into_iter().find(|record| {
        record.graph_code == target.graph_code
            && record.group == target.group
            && record.partition == target.partition
    });
    let (complete, completeness_note) = completeness(&probe, &host, max_copies);
    let verdict = if matching_record.is_some() {
        "realized"
    } else if complete {
        "not_realized"
    } else {
        "inconclusive"
    };

    let probe_graph6 = probe.graph6()?;
    let host_graph6 = host.graph6()?;
    Ok(CheckResult {
        verdict: verdict.to_owned(),
        complete,
        completeness_note,
        realization_class: "R1+".to_owned(),
        probe_graph6,
        host_graph6,
        backend: backend.display().to_string(),
        maximum_copies: max_copies,
        target_group_order: target.group.len(),
        target_fusion_partition: target.partition,
        matching_type: matching_record.map(DrscanRecord::into_found_type),
    })
}

fn validate_backend_domain(probe: &Graph, host: &Graph) -> Result<()> {
    ensure!(
        (2..=MAX_PROBE_VERTICES).contains(&probe.order()),
        "drlib drscan supports probes with 2..={MAX_PROBE_VERTICES} vertices; got {}",
        probe.order()
    );
    ensure!(
        host.order() >= probe.order() && host.order() <= MAX_HOST_VERTICES,
        "drlib drscan supports host sizes {}..={MAX_HOST_VERTICES}; got {}",
        probe.order(),
        host.order()
    );
    Ok(())
}

fn validate_copy_limit(max_copies: usize) -> Result<()> {
    ensure!(max_copies > 0, "--max-copies must be positive");
    if cfg!(windows) {
        ensure!(
            max_copies <= i32::MAX as usize,
            "on Windows, --max-copies must fit in the drscan C long integer"
        );
    }
    Ok(())
}

fn completeness(probe: &Graph, host: &Graph, max_copies: usize) -> (bool, Option<String>) {
    let all_subsets = binomial(host.order(), probe.order());
    let class_cap_safe = probe.order() < MAX_PROBE_VERTICES;
    let copy_cap_safe = all_subsets <= max_copies as u128;
    if class_cap_safe && copy_cap_safe {
        (true, None)
    } else {
        let mut reasons = Vec::new();
        if !copy_cap_safe {
            reasons.push(format!(
                "the host has C({}, {})={} possible vertex subsets, exceeding --max-copies={}",
                host.order(),
                probe.order(),
                all_subsets,
                max_copies
            ));
        }
        if !class_cap_safe {
            reasons.push(
                "drscan stores at most 1024 probe classes per host, while the 7-vertex \
                 graph census has more than 1024 isomorphism classes"
                    .to_owned(),
            );
        }
        (
            false,
            Some(format!(
                "A positive match is exact, but absence is not a non-realizability proof: {}.",
                reasons.join("; ")
            )),
        )
    }
}

fn run_drscan(
    backend: &Path,
    host: &Graph,
    probe_size: usize,
    max_copies: usize,
) -> Result<Vec<DrscanRecord>> {
    let mut child = Command::new(backend)
        .arg(probe_size.to_string())
        .arg(max_copies.to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("could not start drscan at {}", backend.display()))?;
    child
        .stdin
        .take()
        .context("drscan stdin was not available")?
        .write_all(format!("{}\n", host.graph6()?).as_bytes())
        .context("could not send graph6 input to drscan")?;
    let output = child
        .wait_with_output()
        .context("could not collect drscan output")?;
    ensure!(
        output.status.success(),
        "drscan exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );

    let stdout = String::from_utf8(output.stdout).context("drscan output was not UTF-8")?;
    stdout
        .lines()
        .filter(|line| line.starts_with("R "))
        .map(|line| parse_record(line, probe_size, host))
        .collect()
}

fn parse_record(line: &str, probe_size: usize, host: &Graph) -> Result<DrscanRecord> {
    let fields: Vec<&str> = line.split_whitespace().collect();
    ensure!(fields.len() == 8, "malformed drscan record: {line}");
    ensure!(fields[0] == "R", "unexpected drscan record: {line}");
    let graph_code = fields[1]
        .parse::<u32>()
        .with_context(|| format!("invalid canonical probe code in: {line}"))?;
    let copies = fields[4]
        .parse::<usize>()
        .with_context(|| format!("invalid copy count in: {line}"))?;
    let host_size = fields[2]
        .parse::<usize>()
        .with_context(|| format!("invalid host size in: {line}"))?;
    ensure!(
        host_size == host.order() && fields[3] == host.graph6()?,
        "drscan record refers to a different host graph: {line}"
    );
    let automorphism_group_order = fields[5].to_owned();
    let group_codes = fields[6]
        .strip_prefix("H=")
        .context("drscan record has no H field")?;
    let partition_codes = fields[7]
        .strip_prefix("P=")
        .context("drscan record has no P field")?;

    let permutations = all_permutations(probe_size);
    let mut group = BTreeSet::new();
    for code in group_codes.split(',') {
        let code = code
            .parse::<usize>()
            .with_context(|| format!("invalid permutation code in: {line}"))?;
        let permutation = permutations
            .get(code)
            .context("permutation code outside probe symmetric group")?;
        ensure!(
            group.insert(permutation.clone()),
            "duplicate element in drscan H field"
        );
    }
    ensure!(!group.is_empty(), "drscan returned an empty H subgroup");
    let partition = partition_codes
        .split(',')
        .map(|code| {
            code.parse::<usize>()
                .with_context(|| format!("invalid fusion label in: {line}"))
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        partition.len() == probe_size,
        "wrong number of fusion labels in drscan record: {line}"
    );

    let graph = graph_from_pattern(probe_size, graph_code)?;
    let group = PermutationGroup::from_elements(
        &graph,
        group
            .into_iter()
            .map(Permutation::new)
            .collect::<Result<Vec<_>>>()?,
    )
    .context("drlib returned a set that is not a probe automorphism subgroup")?;
    let partition = VertexPartition::new(partition, probe_size)
        .context("drlib returned an invalid fusion partition")?;
    let typed = GraphRealizationType::new(Arc::new(graph), group, partition)
        .context("drlib returned a fusion partition not invariant under its subgroup")?;
    let canonical = canonicalize_validated_type(&typed)?;
    Ok(DrscanRecord {
        graph_code,
        copies,
        automorphism_group_order,
        group: canonical.group,
        partition: canonical.partition,
    })
}

impl DrscanRecord {
    fn into_found_type(self) -> FoundType {
        FoundType {
            subgroup: self.group.into_iter().collect(),
            fusion_partition: self.partition,
            number_of_copies: self.copies,
            automorphism_group_order: self.automorphism_group_order,
        }
    }
}

fn canonicalize_validated_type(kind: &GraphRealizationType) -> Result<CanonicalType> {
    let probe = kind.probe().as_ref();
    let n = probe.order();
    let canonical = canonical_relabel(probe);
    let mut inverse = vec![0; n];
    for (canonical_label, &original_label) in canonical.canonical_to_original.iter().enumerate() {
        inverse[original_label] = canonical_label;
    }

    let canonical_group = kind
        .group()
        .elements()
        .iter()
        .map(|element| {
            element
                .images()
                .iter()
                .map(|&image| inverse[image])
                .collect::<Vec<_>>()
        })
        .collect::<BTreeSet<_>>();
    let group = canonical_group
        .into_iter()
        .map(|element| {
            canonical
                .canonical_to_original
                .iter()
                .map(|&old_label| element[old_label])
                .collect::<Vec<_>>()
        })
        .collect::<BTreeSet<_>>();
    let canonical_partition = normalize_partition(
        &canonical
            .canonical_to_original
            .iter()
            .map(|&original_label| kind.fusion().blocks()[original_label])
            .collect::<Vec<_>>(),
    );
    let canonical_graph = graph_from_pattern(n, canonical.code)?;
    let (group, partition) = canonicalize_pair(&canonical_graph, group, canonical_partition)?;

    Ok(CanonicalType {
        graph_code: canonical.code,
        group,
        partition,
    })
}

#[cfg(test)]
fn canonicalize_test_type(
    probe: &Graph,
    generators: &[Vec<usize>],
    partition: &[usize],
) -> Result<CanonicalType> {
    let generators = generators
        .iter()
        .cloned()
        .map(Permutation::new)
        .collect::<Result<Vec<_>>>()?;
    let group = PermutationGroup::generated_by(probe, &generators)?;
    let partition = VertexPartition::new(partition.to_vec(), probe.order())?;
    let kind = GraphRealizationType::new(Arc::new(probe.clone()), group, partition)?;
    canonicalize_validated_type(&kind)
}

struct CanonicalRelabel {
    code: u32,
    canonical_to_original: Vec<usize>,
}

fn canonical_relabel(graph: &Graph) -> CanonicalRelabel {
    let mut best_code = u32::MAX;
    let mut best_permutation = Vec::new();
    for permutation in all_permutations(graph.order()) {
        let code = graph_pattern(graph, &permutation);
        if code < best_code {
            best_code = code;
            best_permutation = permutation;
        }
    }
    CanonicalRelabel {
        code: best_code,
        canonical_to_original: best_permutation,
    }
}

fn canonical_graph_code(graph: &Graph) -> u32 {
    canonical_relabel(graph).code
}

fn graph_from_pattern(n: usize, pattern: u32) -> Result<Graph> {
    let mut adjacency = vec![vec![false; n]; n];
    let mut bit = 0;
    for u in 0..n {
        for v in (u + 1)..n {
            let edge = (pattern >> bit) & 1 == 1;
            adjacency[u][v] = edge;
            adjacency[v][u] = edge;
            bit += 1;
        }
    }
    Graph::new(adjacency)
}

fn canonicalize_pair(
    graph: &Graph,
    group: BTreeSet<Vec<usize>>,
    partition: Vec<usize>,
) -> Result<(BTreeSet<Vec<usize>>, Vec<usize>)> {
    let auts = all_permutations(graph.order())
        .into_iter()
        .filter(|permutation| {
            graph_pattern(graph, permutation)
                == graph_pattern(graph, &(0..graph.order()).collect::<Vec<_>>())
        })
        .collect::<Vec<_>>();
    let mut best: Option<(Vec<Vec<usize>>, Vec<usize>)> = None;
    for new_to_old in auts {
        let mut old_to_new = vec![0; graph.order()];
        for (new_label, &old_label) in new_to_old.iter().enumerate() {
            old_to_new[old_label] = new_label;
        }
        let conjugated = group
            .iter()
            .map(|element| {
                new_to_old
                    .iter()
                    .map(|&old_label| old_to_new[element[old_label]])
                    .collect::<Vec<_>>()
            })
            .collect::<BTreeSet<_>>();
        let conjugated_partition = normalize_partition(
            &new_to_old
                .iter()
                .map(|&old_label| partition[old_label])
                .collect::<Vec<_>>(),
        );
        let key = (
            conjugated.iter().cloned().collect(),
            conjugated_partition.clone(),
        );
        if best.as_ref().is_none_or(|current| key < *current) {
            best = Some(key);
        }
    }
    let (canonical_group, canonical_partition) =
        best.context("probe graph had no automorphisms, including the identity")?;
    Ok((canonical_group.into_iter().collect(), canonical_partition))
}

fn graph_pattern(graph: &Graph, new_to_old: &[usize]) -> u32 {
    let mut pattern = 0;
    let mut bit = 0;
    for u in 0..graph.order() {
        for v in (u + 1)..graph.order() {
            if graph.adjacency()[new_to_old[u]][new_to_old[v]] {
                pattern |= 1 << bit;
            }
            bit += 1;
        }
    }
    pattern
}

fn all_permutations(n: usize) -> Vec<Vec<usize>> {
    fn generate(position: usize, permutation: &mut [usize], output: &mut Vec<Vec<usize>>) {
        if position == permutation.len() {
            output.push(permutation.to_vec());
            return;
        }
        for index in position..permutation.len() {
            permutation.swap(position, index);
            generate(position + 1, permutation, output);
            permutation.swap(position, index);
        }
    }

    let mut values = (0..n).collect::<Vec<_>>();
    let mut permutations = Vec::new();
    generate(0, &mut values, &mut permutations);
    permutations.sort_unstable();
    permutations
}

fn normalize_partition(partition: &[usize]) -> Vec<usize> {
    let mut labels = Vec::new();
    partition
        .iter()
        .map(|label| {
            if let Some(index) = labels.iter().position(|known| known == label) {
                index
            } else {
                labels.push(*label);
                labels.len() - 1
            }
        })
        .collect()
}

fn binomial(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    (1..=k).fold(1_u128, |value, index| {
        value * (n - k + index) as u128 / index as u128
    })
}

fn find_in_path(name: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?).find_map(|directory| {
        let candidate = directory.join(name);
        candidate.is_file().then_some(candidate)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_graph6_examples() {
        let edge = Graph::from_graph6("A_").unwrap();
        assert_eq!(edge.order(), 2);
        assert!(edge.adjacency()[0][1]);

        let four_cycle = Graph::from_graph6("Cl").unwrap();
        assert_eq!(four_cycle.order(), 4);
        assert_eq!(
            four_cycle
                .adjacency()
                .iter()
                .map(|row| row.iter().filter(|&&edge| edge).count())
                .collect::<Vec<_>>(),
            vec![2, 2, 2, 2]
        );
    }

    #[test]
    fn graph6_rejects_nonzero_padding() {
        assert!(Graph::from_graph6("A`").is_err());
    }

    #[test]
    fn canonicalizes_isomorphic_graphs_and_type_data_together() {
        let probe = Graph::from_graph6("Cl").unwrap();
        let spec = canonicalize_test_type(&probe, &[vec![1, 0, 3, 2]], &[0, 0, 1, 1]).unwrap();
        assert_eq!(spec.group.len(), 2);

        let reversed = Graph::from_graph6("Cr").unwrap();
        let other = canonicalize_test_type(&reversed, &[vec![1, 0, 3, 2]], &[1, 1, 0, 0]).unwrap();
        assert_eq!(spec.graph_code, other.graph_code);
        assert_eq!(spec.group, other.group);
        assert_eq!(spec.partition, other.partition);
    }

    #[test]
    fn rejects_invalid_group_or_partition_data() {
        let edge = Graph::from_graph6("A_").unwrap();
        assert!(canonicalize_test_type(&edge, &[vec![0, 0]], &[0, 0]).is_err());
        assert!(canonicalize_test_type(&edge, &[vec![1, 0]], &[0, 1]).is_err());
    }

    #[test]
    fn parses_full_backend_group_elements() {
        let record = parse_record(
            "R 1 4 Cl 4 8 H=0,1 P=5,5",
            2,
            &Graph::from_graph6("Cl").unwrap(),
        )
        .unwrap();
        assert_eq!(record.group.len(), 2);
        assert_eq!(record.partition, vec![0, 0]);
    }

    #[test]
    fn reports_inconclusive_search_limits() {
        let probe = Graph::from_graph6("A_").unwrap();
        let host = Graph::from_graph6("Cl").unwrap();
        assert!(!completeness(&probe, &host, 5).0);
        assert!(completeness(&probe, &host, 6).0);
    }
}
