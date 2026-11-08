use std::{collections::BTreeSet, sync::Arc};

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

use crate::graph::{FiniteGraph, VertexId};

pub const MAX_PROBE_AUTOMORPHISMS: usize = 5_040;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum RealizationClass {
    #[serde(rename = "R")]
    R,
    #[serde(rename = "R1")]
    R1,
    #[serde(rename = "R+")]
    RPlus,
    #[serde(rename = "R1+")]
    R1Plus,
}

impl RealizationClass {
    pub fn requires_coverage(self) -> bool {
        matches!(self, Self::R1 | Self::R1Plus)
    }

    pub fn specifies_fusion(self) -> bool {
        matches!(self, Self::RPlus | Self::R1Plus)
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Permutation {
    images: Vec<usize>,
}

impl Permutation {
    pub fn new(images: Vec<usize>) -> Result<Self> {
        ensure!(
            images.len() <= crate::graph::MAX_GRAPH_VERTICES,
            "permutation degree exceeds the supported graph order"
        );
        let mut sorted = images.clone();
        sorted.sort_unstable();
        ensure!(
            sorted == (0..images.len()).collect::<Vec<_>>(),
            "permutation images must be a bijection of 0..{}",
            images.len()
        );
        Ok(Self { images })
    }

    pub fn identity(degree: usize) -> Result<Self> {
        ensure!(
            degree <= crate::graph::MAX_GRAPH_VERTICES,
            "permutation degree exceeds the supported graph order"
        );
        Self::new((0..degree).collect())
    }

    pub fn degree(&self) -> usize {
        self.images.len()
    }

    pub fn image(&self, vertex: VertexId) -> Result<VertexId> {
        ensure!(
            vertex.index() < self.degree(),
            "vertex is outside this permutation's domain"
        );
        VertexId::new(self.images[vertex.index()], self.degree())
    }

    pub fn images(&self) -> &[usize] {
        &self.images
    }

    pub fn compose(&self, right: &Self) -> Result<Self> {
        ensure!(
            self.degree() == right.degree(),
            "cannot compose permutations of different degrees"
        );
        Self::new(
            right
                .images
                .iter()
                .map(|&image| self.images[image])
                .collect(),
        )
    }

    fn is_automorphism_of(&self, graph: &FiniteGraph) -> bool {
        self.degree() == graph.order()
            && (0..graph.order()).all(|u| {
                (0..graph.order()).all(|v| {
                    graph.adjacency()[u][v] == graph.adjacency()[self.images[u]][self.images[v]]
                })
            })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PermutationGroup {
    degree: usize,
    elements: BTreeSet<Permutation>,
}

impl PermutationGroup {
    pub fn generated_by(graph: &FiniteGraph, generators: &[Permutation]) -> Result<Self> {
        for (index, generator) in generators.iter().enumerate() {
            ensure!(
                generator.is_automorphism_of(graph),
                "subgroup generator {index} is not an automorphism of the probe"
            );
        }

        let identity = Permutation::identity(graph.order())?;
        let mut elements = BTreeSet::from([identity.clone()]);
        let mut queue = vec![identity];
        let mut cursor = 0;
        while cursor < queue.len() {
            let current = queue[cursor].clone();
            cursor += 1;
            for generator in generators {
                let product = generator.compose(&current)?;
                if elements.insert(product.clone()) {
                    ensure!(
                        elements.len() <= MAX_PROBE_AUTOMORPHISMS,
                        "generated subgroup exceeded the probe symmetric-group cap"
                    );
                    queue.push(product);
                }
            }
        }
        Ok(Self {
            degree: graph.order(),
            elements,
        })
    }

    pub fn from_elements(
        graph: &FiniteGraph,
        elements: impl IntoIterator<Item = Permutation>,
    ) -> Result<Self> {
        let elements = elements.into_iter().collect::<BTreeSet<_>>();
        ensure!(
            !elements.is_empty(),
            "a permutation group must contain identity"
        );
        ensure!(
            elements.len() <= MAX_PROBE_AUTOMORPHISMS,
            "subgroup exceeds the supported probe symmetric-group cap"
        );
        let identity = Permutation::identity(graph.order())?;
        ensure!(
            elements.contains(&identity),
            "subgroup element list does not contain identity"
        );
        for element in &elements {
            ensure!(
                element.degree() == graph.order() && element.is_automorphism_of(graph),
                "subgroup contains an element which is not a probe automorphism"
            );
            for other in &elements {
                ensure!(
                    elements.contains(&element.compose(other)?),
                    "listed probe automorphisms are not closed under composition"
                );
            }
        }
        Ok(Self {
            degree: graph.order(),
            elements,
        })
    }

    pub fn degree(&self) -> usize {
        self.degree
    }

    pub fn order(&self) -> usize {
        self.elements.len()
    }

    pub fn elements(&self) -> &BTreeSet<Permutation> {
        &self.elements
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VertexPartition {
    blocks: Vec<usize>,
}

impl VertexPartition {
    pub fn new(blocks: Vec<usize>, order: usize) -> Result<Self> {
        ensure!(
            blocks.len() == order,
            "partition must assign one block to each of the {order} probe vertices"
        );
        Ok(Self {
            blocks: normalize_partition(&blocks),
        })
    }

    pub fn blocks(&self) -> &[usize] {
        &self.blocks
    }

    fn is_invariant_under(&self, group: &PermutationGroup) -> bool {
        self.blocks.len() == group.degree
            && group.elements.iter().all(|permutation| {
                (0..self.blocks.len())
                    .all(|vertex| self.blocks[vertex] == self.blocks[permutation.images[vertex]])
            })
    }
}

#[derive(Clone, Debug)]
pub struct GraphRealizationType {
    probe: Arc<FiniteGraph>,
    group: PermutationGroup,
    fusion: VertexPartition,
}

impl GraphRealizationType {
    pub fn new(
        probe: Arc<FiniteGraph>,
        group: PermutationGroup,
        fusion: VertexPartition,
    ) -> Result<Self> {
        ensure!(
            group.degree() == probe.order(),
            "permutation group degree does not equal probe order"
        );
        ensure!(
            fusion.is_invariant_under(&group),
            "fusion partition must be a union of subgroup orbits"
        );
        Ok(Self {
            probe,
            group,
            fusion,
        })
    }

    pub fn probe(&self) -> &Arc<FiniteGraph> {
        &self.probe
    }

    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }

    pub fn fusion(&self) -> &VertexPartition {
        &self.fusion
    }
}

#[derive(Clone, Debug)]
pub struct RealizationRequest {
    class: RealizationClass,
    probe: Arc<FiniteGraph>,
    group: PermutationGroup,
    fusion: Option<VertexPartition>,
}

impl RealizationRequest {
    pub fn new(
        class: RealizationClass,
        probe: Arc<FiniteGraph>,
        group: PermutationGroup,
        fusion: Option<VertexPartition>,
    ) -> Result<Self> {
        ensure!(
            group.degree() == probe.order(),
            "permutation group degree does not equal probe order"
        );
        ensure!(
            class.specifies_fusion() == fusion.is_some(),
            "fusion partition presence does not match realization class"
        );
        if let Some(partition) = &fusion {
            ensure!(
                partition.is_invariant_under(&group),
                "fusion partition must be a union of subgroup orbits"
            );
        }
        Ok(Self {
            class,
            probe,
            group,
            fusion,
        })
    }

    pub fn class(&self) -> RealizationClass {
        self.class
    }

    pub fn probe(&self) -> &Arc<FiniteGraph> {
        &self.probe
    }

    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }

    pub fn fusion(&self) -> Option<&VertexPartition> {
        self.fusion.as_ref()
    }

    pub fn specified_type(&self) -> Result<GraphRealizationType> {
        ensure!(
            self.class.specifies_fusion(),
            "realization class has no specified fusion partition"
        );
        GraphRealizationType::new(
            Arc::clone(&self.probe),
            self.group.clone(),
            self.fusion.clone().context("missing fusion partition")?,
        )
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct TypeSpec {
    pub realization_class: RealizationClass,
    pub probe_graph6: String,
    pub subgroup_generators: Vec<Vec<usize>>,
    pub fusion_partition: Option<Vec<usize>>,
}

impl TypeSpec {
    pub fn from_file(path: &std::path::Path) -> Result<Self> {
        let contents = std::fs::read_to_string(path)
            .with_context(|| format!("could not read type specification {}", path.display()))?;
        serde_json::from_str(&contents)
            .with_context(|| format!("invalid type specification JSON in {}", path.display()))
    }

    pub fn validate(&self) -> Result<(Arc<FiniteGraph>, RealizationRequest)> {
        let probe =
            Arc::new(FiniteGraph::from_graph6(&self.probe_graph6).context("invalid probe graph6")?);
        let generators = self
            .subgroup_generators
            .iter()
            .enumerate()
            .map(|(index, images)| {
                Permutation::new(images.clone())
                    .with_context(|| format!("invalid subgroup generator {index}"))
            })
            .collect::<Result<Vec<_>>>()?;
        let group = PermutationGroup::generated_by(&probe, &generators)?;
        let fusion = self
            .fusion_partition
            .as_ref()
            .map(|blocks| VertexPartition::new(blocks.clone(), probe.order()))
            .transpose()?;
        let request =
            RealizationRequest::new(self.realization_class, Arc::clone(&probe), group, fusion)?;
        Ok((probe, request))
    }
}

fn normalize_partition(blocks: &[usize]) -> Vec<usize> {
    let mut labels = Vec::new();
    blocks
        .iter()
        .map(|block| {
            if let Some(index) = labels.iter().position(|label| label == block) {
                index
            } else {
                labels.push(*block);
                labels.len() - 1
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path3() -> Arc<FiniteGraph> {
        Arc::new(FiniteGraph::from_graph6("Bo").unwrap())
    }

    #[test]
    fn realization_classes_keep_coverage_and_fusion_distinct() {
        assert!(!RealizationClass::R.specifies_fusion());
        assert!(!RealizationClass::R.requires_coverage());
        assert!(RealizationClass::R1.requires_coverage());
        assert!(!RealizationClass::R1.specifies_fusion());
        assert!(RealizationClass::RPlus.specifies_fusion());
        assert!(!RealizationClass::RPlus.requires_coverage());
        assert!(RealizationClass::R1Plus.specifies_fusion());
        assert!(RealizationClass::R1Plus.requires_coverage());
    }

    #[test]
    fn permutation_group_and_fusion_validate_together() {
        let graph = path3();
        let swap_ends = Permutation::new(vec![0, 2, 1]).unwrap();
        let group = PermutationGroup::generated_by(&graph, &[swap_ends.clone()]).unwrap();
        assert_eq!(group.order(), 2);
        let fusion = VertexPartition::new(vec![4, 8, 8], 3).unwrap();
        let kind = GraphRealizationType::new(Arc::clone(&graph), group.clone(), fusion).unwrap();
        assert_eq!(kind.group().order(), 2);
        assert!(
            VertexPartition::new(vec![0, 1, 2], 3)
                .and_then(|partition| GraphRealizationType::new(graph, group, partition))
                .is_err()
        );
    }

    #[test]
    fn permutation_image_rejects_vertex_from_another_degree() {
        let permutation = Permutation::new(vec![1, 0]).unwrap();
        let unrelated_vertex = VertexId::new(2, 3).unwrap();
        assert!(permutation.image(unrelated_vertex).is_err());
    }

    #[test]
    fn rejects_non_automorphisms_and_non_closed_groups() {
        let graph = path3();
        assert!(
            PermutationGroup::generated_by(&graph, &[Permutation::new(vec![1, 0, 2]).unwrap()])
                .is_err()
        );
        assert!(
            PermutationGroup::from_elements(
                &graph,
                [
                    Permutation::identity(3).unwrap(),
                    Permutation::new(vec![0, 2, 1]).unwrap()
                ]
            )
            .is_ok()
        );
        assert!(
            PermutationGroup::from_elements(&graph, [Permutation::new(vec![0, 2, 1]).unwrap()])
                .is_err()
        );
    }

    #[test]
    fn parses_type_spec_as_validated_graph_object() {
        let spec = TypeSpec {
            realization_class: RealizationClass::R1Plus,
            probe_graph6: "A_".to_owned(),
            subgroup_generators: vec![vec![1, 0]],
            fusion_partition: Some(vec![3, 3]),
        };
        let (_, request) = spec.validate().unwrap();
        assert_eq!(request.group().order(), 2);
        assert_eq!(request.fusion().unwrap().blocks(), &[0, 0]);
    }

    #[test]
    fn realization_request_preserves_class_distinctions() {
        let probe = Arc::new(FiniteGraph::from_graph6("A_").unwrap());
        let group =
            PermutationGroup::generated_by(&probe, &[Permutation::new(vec![1, 0]).unwrap()])
                .unwrap();
        for class in [RealizationClass::R, RealizationClass::R1] {
            assert!(
                RealizationRequest::new(class, Arc::clone(&probe), group.clone(), None).is_ok()
            );
        }
        for class in [RealizationClass::RPlus, RealizationClass::R1Plus] {
            assert!(
                RealizationRequest::new(
                    class,
                    Arc::clone(&probe),
                    group.clone(),
                    Some(VertexPartition::new(vec![0, 0], 2).unwrap())
                )
                .is_ok()
            );
        }
        assert!(
            RealizationRequest::new(
                RealizationClass::R,
                probe,
                group,
                Some(VertexPartition::new(vec![0, 0], 2).unwrap())
            )
            .is_err()
        );
    }

    #[test]
    fn class_without_fusion_can_omit_partition_in_json() {
        let spec: TypeSpec = serde_json::from_str(
            r#"{
                "realization_class": "R1",
                "probe_graph6": "A_",
                "subgroup_generators": [[1, 0]]
            }"#,
        )
        .unwrap();
        let (_, request) = spec.validate().unwrap();
        assert_eq!(request.class(), RealizationClass::R1);
        assert!(request.fusion().is_none());
    }
}
