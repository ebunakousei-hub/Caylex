use std::collections::BTreeSet;

use anyhow::{Result, ensure};
use serde::Serialize;

use crate::graph::FiniteGraph;

const MAX_PROBE_ORDER: usize = 7;

#[derive(Clone, Debug, Serialize)]
pub struct InducedCopyScan {
    pub probe_graph6: String,
    pub host_graph6: String,
    pub possible_subsets: u128,
    pub subsets_examined: u128,
    pub induced_copies: u128,
    pub covered_vertices: usize,
    pub uncovered_vertices: Vec<usize>,
    pub complete: bool,
    pub completion_note: Option<String>,
}

pub fn scan_induced_copies(
    probe_graph6: &str,
    host_graph6: &str,
    max_subsets: u128,
) -> Result<InducedCopyScan> {
    ensure!(max_subsets > 0, "--max-subsets must be positive");
    let probe = FiniteGraph::from_graph6(probe_graph6)?;
    let host = FiniteGraph::from_graph6(host_graph6)?;
    ensure!(
        (1..=MAX_PROBE_ORDER).contains(&probe.order()),
        "native induced-copy scan supports probes with 1..={MAX_PROBE_ORDER} vertices"
    );
    ensure!(
        host.order() >= probe.order(),
        "host graph must have at least as many vertices as the probe"
    );

    let target_patterns = isomorphic_patterns(&probe);
    let total = binomial(host.order(), probe.order());
    let limit = total.min(max_subsets);
    let mut selected = (0..probe.order()).collect::<Vec<_>>();
    let mut examined = 0_u128;
    let mut copies = 0_u128;
    let mut covered = vec![false; host.order()];

    while examined < limit {
        examined += 1;
        if target_patterns.contains(&induced_pattern(&host, &selected)) {
            copies += 1;
            for &vertex in &selected {
                covered[vertex] = true;
            }
        }
        if !advance_combination(&mut selected, host.order()) {
            break;
        }
    }

    let uncovered_vertices = covered
        .iter()
        .enumerate()
        .filter_map(|(vertex, &is_covered)| (!is_covered).then_some(vertex))
        .collect::<Vec<_>>();
    let complete = examined == total;

    Ok(InducedCopyScan {
        probe_graph6: probe.graph6()?,
        host_graph6: host.graph6()?,
        possible_subsets: total,
        subsets_examined: examined,
        induced_copies: copies,
        covered_vertices: host.order() - uncovered_vertices.len(),
        uncovered_vertices,
        complete,
        completion_note: (!complete).then(|| {
            format!(
                "Only the first {examined} of {total} vertex subsets were examined; \
                 counts and coverage are lower bounds."
            )
        }),
    })
}

fn isomorphic_patterns(probe: &FiniteGraph) -> BTreeSet<u32> {
    let mut patterns = BTreeSet::new();
    let mut permutation = (0..probe.order()).collect::<Vec<_>>();
    loop {
        patterns.insert(induced_pattern(probe, &permutation));
        if !advance_permutation(&mut permutation) {
            break;
        }
    }
    patterns
}

fn induced_pattern(graph: &FiniteGraph, vertices: &[usize]) -> u32 {
    let mut pattern = 0_u32;
    let mut bit = 0;
    for u in 0..vertices.len() {
        for v in (u + 1)..vertices.len() {
            if graph.adjacency()[vertices[u]][vertices[v]] {
                pattern |= 1_u32 << bit;
            }
            bit += 1;
        }
    }
    pattern
}

fn advance_combination(vertices: &mut [usize], order: usize) -> bool {
    let size = vertices.len();
    for index in (0..size).rev() {
        let maximum = order - size + index;
        if vertices[index] < maximum {
            vertices[index] += 1;
            for next in (index + 1)..size {
                vertices[next] = vertices[next - 1] + 1;
            }
            return true;
        }
    }
    false
}

fn advance_permutation(permutation: &mut [usize]) -> bool {
    if permutation.len() < 2 {
        return false;
    }
    let Some(pivot) = (0..permutation.len() - 1)
        .rev()
        .find(|&index| permutation[index] < permutation[index + 1])
    else {
        return false;
    };
    let successor = (pivot + 1..permutation.len())
        .rev()
        .find(|&index| permutation[pivot] < permutation[index])
        .expect("a pivot has a larger successor");
    permutation.swap(pivot, successor);
    permutation[pivot + 1..].reverse();
    true
}

fn binomial(n: usize, k: usize) -> u128 {
    let k = k.min(n - k);
    (1..=k).fold(1_u128, |value, index| {
        value * (n - k + index) as u128 / index as u128
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_all_induced_paths_in_a_four_cycle_and_covers_every_vertex() {
        let scan = scan_induced_copies("Bo", "Cl", 6).unwrap();
        assert_eq!(scan.possible_subsets, 4);
        assert_eq!(scan.subsets_examined, 4);
        assert_eq!(scan.induced_copies, 4);
        assert_eq!(scan.covered_vertices, 4);
        assert!(scan.uncovered_vertices.is_empty());
        assert!(scan.complete);
    }

    #[test]
    fn reports_budget_exhaustion_as_incomplete_without_false_negative() {
        let scan = scan_induced_copies("A_", "Cl", 2).unwrap();
        assert_eq!(scan.subsets_examined, 2);
        assert!(scan.induced_copies <= 2);
        assert!(!scan.complete);
        assert!(scan.completion_note.is_some());
    }

    #[test]
    fn counts_no_triangle_inside_a_four_cycle() {
        let scan = scan_induced_copies("Bw", "Cl", 4).unwrap();
        assert_eq!(scan.induced_copies, 0);
        assert_eq!(scan.covered_vertices, 0);
        assert!(scan.complete);
    }

    #[test]
    fn rejects_zero_budget_and_oversized_probe() {
        assert!(scan_induced_copies("A_", "Cl", 0).is_err());
        assert!(scan_induced_copies("G?????", "Cl", 10).is_err());
    }

    #[test]
    fn combination_iterator_visits_each_subset_once() {
        let mut current = vec![0, 1, 2];
        let mut combinations = vec![current.clone()];
        while advance_combination(&mut current, 5) {
            combinations.push(current.clone());
        }
        assert_eq!(combinations.len(), 10);
        assert_eq!(combinations.last().unwrap(), &vec![2, 3, 4]);
    }

    #[test]
    fn permutation_iterator_visits_all_labelings_once() {
        let mut permutation = vec![0, 1, 2, 3];
        let mut permutations = vec![permutation.clone()];
        while advance_permutation(&mut permutation) {
            permutations.push(permutation.clone());
        }
        assert_eq!(permutations.len(), 24);
    }
}
