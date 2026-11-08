use std::{fmt, sync::Arc};

use anyhow::{Context, Result, ensure};
use serde::Serialize;

pub const MAX_GRAPH_VERTICES: usize = 64;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct VertexId(usize);

impl VertexId {
    pub fn new(index: usize, order: usize) -> Result<Self> {
        ensure!(index < order, "vertex index {index} is outside 0..{order}");
        Ok(Self(index))
    }

    pub fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Debug)]
pub struct FiniteGraph {
    adjacency: Vec<Vec<bool>>,
    graph6: Option<String>,
}

impl FiniteGraph {
    pub fn new(adjacency: Vec<Vec<bool>>) -> Result<Self> {
        let order = adjacency.len();
        ensure!(
            order <= MAX_GRAPH_VERTICES,
            "this migrated graph model currently supports at most {MAX_GRAPH_VERTICES} vertices"
        );
        ensure!(
            adjacency.iter().all(|row| row.len() == order),
            "graph adjacency matrix must be square"
        );
        for u in 0..order {
            ensure!(!adjacency[u][u], "simple graphs cannot have loops");
            for v in (u + 1)..order {
                ensure!(
                    adjacency[u][v] == adjacency[v][u],
                    "undirected graph adjacency must be symmetric"
                );
            }
        }
        Ok(Self {
            adjacency,
            graph6: None,
        })
    }

    pub fn from_graph6(input: &str) -> Result<Self> {
        let mut encoded = input.trim();
        if let Some(rest) = encoded.strip_prefix(">>graph6<<") {
            encoded = rest.trim();
        }
        ensure!(!encoded.is_empty(), "graph6 input is empty");
        ensure!(
            !encoded.contains(char::is_whitespace),
            "expected one graph6 graph, not a graph6 file"
        );
        let bytes = encoded.as_bytes();
        ensure!(
            bytes.iter().all(|byte| (63..=126).contains(byte)),
            "graph6 input contains a character outside the graph6 alphabet"
        );
        let (order, prefix_len) = decode_order(bytes)?;
        ensure!(
            order <= MAX_GRAPH_VERTICES,
            "graph6 graph has {order} vertices; this implementation supports at most {MAX_GRAPH_VERTICES}"
        );
        let pair_count = order
            .checked_mul(order.saturating_sub(1))
            .context("graph order overflow")?
            / 2;
        let body_len = pair_count.div_ceil(6);
        ensure!(
            bytes.len() == prefix_len + body_len,
            "graph6 length does not match its vertex count"
        );
        let body = &bytes[prefix_len..];
        let mut adjacency = vec![vec![false; order]; order];
        let mut bit_index = 0;
        for v in 1..order {
            for u in 0..v {
                let byte = body[bit_index / 6] - 63;
                let bit = (byte >> (5 - bit_index % 6)) & 1 == 1;
                adjacency[u][v] = bit;
                adjacency[v][u] = bit;
                bit_index += 1;
            }
        }
        if pair_count % 6 != 0 && !body.is_empty() {
            let unused_bits = 6 - pair_count % 6;
            ensure!(
                (body[body.len() - 1] - 63) & ((1 << unused_bits) - 1) == 0,
                "graph6 padding bits must be zero"
            );
        }

        Ok(Self {
            adjacency,
            graph6: Some(encoded.to_owned()),
        })
    }

    pub fn order(&self) -> usize {
        self.adjacency.len()
    }

    pub fn is_adjacent(&self, u: VertexId, v: VertexId) -> Result<bool> {
        self.adjacency
            .get(u.index())
            .context("first vertex is outside this graph")?
            .get(v.index())
            .copied()
            .context("second vertex is outside this graph")
    }

    pub fn graph6(&self) -> Result<String> {
        if let Some(encoded) = &self.graph6 {
            return Ok(encoded.clone());
        }
        let order = self.order();
        let mut encoded = String::new();
        if order < 63 {
            encoded.push(char::from(order as u8 + 63));
        } else {
            encoded.push('~');
            encoded.push(char::from(((order >> 12) as u8) + 63));
            encoded.push(char::from((((order >> 6) & 63) as u8) + 63));
            encoded.push(char::from(((order & 63) as u8) + 63));
        }
        let mut bits = 0_u8;
        let mut bit_count = 0;
        for v in 1..order {
            for u in 0..v {
                bits = (bits << 1) | u8::from(self.adjacency[u][v]);
                bit_count += 1;
                if bit_count == 6 {
                    encoded.push(char::from(bits + 63));
                    bits = 0;
                    bit_count = 0;
                }
            }
        }
        if bit_count != 0 {
            bits <<= 6 - bit_count;
            encoded.push(char::from(bits + 63));
        }
        Ok(encoded)
    }

    pub(crate) fn adjacency(&self) -> &[Vec<bool>] {
        &self.adjacency
    }
}

impl PartialEq for FiniteGraph {
    fn eq(&self, other: &Self) -> bool {
        self.adjacency == other.adjacency
    }
}

impl Eq for FiniteGraph {}

impl fmt::Display for FiniteGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.graph6() {
            Ok(graph6) => f.write_str(&graph6),
            Err(_) => write!(f, "FiniteGraph({} vertices)", self.order()),
        }
    }
}

fn decode_order(bytes: &[u8]) -> Result<(usize, usize)> {
    let first = *bytes.first().context("missing graph6 vertex count")? - 63;
    if first < 63 {
        return Ok((first as usize, 1));
    }
    let second = *bytes.get(1).context("truncated graph6 vertex count")? - 63;
    if second < 63 {
        ensure!(bytes.len() >= 4, "truncated 18-bit graph6 vertex count");
        let order = ((second as usize) << 12)
            | (((bytes[2] - 63) as usize) << 6)
            | (bytes[3] - 63) as usize;
        ensure!(order >= 63, "non-canonical 18-bit graph6 vertex count");
        Ok((order, 4))
    } else {
        ensure!(bytes.len() >= 8, "truncated 36-bit graph6 vertex count");
        let mut order = 0_u64;
        for &byte in &bytes[2..8] {
            order = (order << 6) | (byte - 63) as u64;
        }
        ensure!(
            order > 258_047,
            "non-canonical 36-bit graph6 vertex count"
        );
        ensure!(
            order <= usize::MAX as u64,
            "graph6 vertex count is too large"
        );
        Ok((order as usize, 8))
    }
}

#[derive(Clone, Debug)]
pub struct InducedEmbedding {
    source: Arc<FiniteGraph>,
    target: Arc<FiniteGraph>,
    vertex_map: Vec<VertexId>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct FiniteGraphCategory;

impl FiniteGraphCategory {
    pub fn object_from_graph6(&self, graph6: &str) -> Result<Arc<FiniteGraph>> {
        Ok(Arc::new(FiniteGraph::from_graph6(graph6)?))
    }

    pub fn identity(&self, graph: Arc<FiniteGraph>) -> InducedEmbedding {
        InducedEmbedding::identity(graph)
    }

    pub fn induced_embedding(
        &self,
        source: Arc<FiniteGraph>,
        target: Arc<FiniteGraph>,
        vertex_map: Vec<VertexId>,
    ) -> Result<InducedEmbedding> {
        InducedEmbedding::new(source, target, vertex_map)
    }

    pub fn compose(
        &self,
        first: &InducedEmbedding,
        second: &InducedEmbedding,
    ) -> Result<InducedEmbedding> {
        first.then(second)
    }
}

impl InducedEmbedding {
    pub fn new(
        source: Arc<FiniteGraph>,
        target: Arc<FiniteGraph>,
        vertex_map: Vec<VertexId>,
    ) -> Result<Self> {
        ensure!(
            vertex_map.len() == source.order(),
            "induced embedding must map every source vertex"
        );
        let mut images = vertex_map
            .iter()
            .map(|vertex| vertex.index())
            .collect::<Vec<_>>();
        images.sort_unstable();
        ensure!(
            images.iter().all(|&image| image < target.order()),
            "induced embedding maps outside the target graph"
        );
        ensure!(
            images.windows(2).all(|pair| pair[0] != pair[1]),
            "induced embedding must be injective"
        );
        for u in 0..source.order() {
            for v in (u + 1)..source.order() {
                ensure!(
                    source.adjacency[u][v]
                        == target.adjacency[vertex_map[u].index()][vertex_map[v].index()],
                    "map does not preserve and reflect adjacency"
                );
            }
        }
        Ok(Self {
            source,
            target,
            vertex_map,
        })
    }

    pub fn identity(graph: Arc<FiniteGraph>) -> Self {
        let vertex_map = (0..graph.order()).map(|index| VertexId(index)).collect();
        Self {
            source: Arc::clone(&graph),
            target: graph,
            vertex_map,
        }
    }

    /// Compose `self` followed by `next`.
    pub fn then(&self, next: &Self) -> Result<Self> {
        ensure!(
            self.target == next.source,
            "induced embeddings are not composable: middle graph objects differ"
        );
        let vertex_map = self
            .vertex_map
            .iter()
            .map(|vertex| next.vertex_map[vertex.index()])
            .collect();
        Self::new(
            Arc::clone(&self.source),
            Arc::clone(&next.target),
            vertex_map,
        )
    }

    pub fn source(&self) -> &Arc<FiniteGraph> {
        &self.source
    }

    pub fn target(&self) -> &Arc<FiniteGraph> {
        &self.target
    }

    pub fn vertex_map(&self) -> &[VertexId] {
        &self.vertex_map
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn graph6_parses_and_round_trips_supported_graphs() {
        for graph6 in ["A_", "Bo", "Ck", "Cl"] {
            let graph = FiniteGraph::from_graph6(graph6).unwrap();
            assert_eq!(graph.graph6().unwrap(), graph6);
        }
        let path = FiniteGraph::from_graph6("Ck").unwrap();
        assert_eq!(path.order(), 4);
    }

    #[test]
    fn graph6_rejects_bad_padding_and_trailing_data() {
        assert!(FiniteGraph::from_graph6("A`").is_err());
        assert!(FiniteGraph::from_graph6("A_ B").is_err());
    }

    #[test]
    fn graph6_round_trips_the_supported_long_order_encoding() {
        let empty64 = FiniteGraph::new(vec![vec![false; 64]; 64]).unwrap();
        let graph6 = empty64.graph6().unwrap();
        assert_eq!(FiniteGraph::from_graph6(&graph6).unwrap(), empty64);
    }

    #[test]
    fn induced_embeddings_form_a_category() {
        let category = FiniteGraphCategory;
        let edge = category.object_from_graph6("A_").unwrap();
        let path = category.object_from_graph6("Bo").unwrap();
        let full = category.object_from_graph6("Cl").unwrap();
        let first = category
            .induced_embedding(
                Arc::clone(&edge),
                Arc::clone(&path),
                vec![VertexId(0), VertexId(1)],
            )
            .unwrap();
        let second = category
            .induced_embedding(
                Arc::clone(&path),
                Arc::clone(&full),
                vec![VertexId(1), VertexId(0), VertexId(2)],
            )
            .unwrap();
        let composite = category.compose(&first, &second).unwrap();
        assert_eq!(composite.vertex_map(), &[VertexId(1), VertexId(0)]);
        assert_eq!(
            category.identity(Arc::clone(&edge)).vertex_map(),
            first.vertex_map()
        );
        assert!(
            InducedEmbedding::new(
                Arc::clone(&edge),
                Arc::clone(&full),
                vec![VertexId(0), VertexId(2)]
            )
            .is_err()
        );
    }

    #[test]
    fn constructors_reject_malformed_graphs() {
        assert!(FiniteGraph::new(vec![vec![false, true], vec![false, false]]).is_err());
        assert!(FiniteGraph::new(vec![vec![true]]).is_err());
    }
}

impl TryFrom<&FiniteGraph> for rust_drlib::graph::Graph {
    type Error = anyhow::Error;
    fn try_from(f: &FiniteGraph) -> anyhow::Result<Self> {
        rust_drlib::graph::Graph::from_graph6(&f.graph6()?)
    }
}
