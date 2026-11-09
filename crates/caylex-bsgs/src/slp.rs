use caylex_core::{Error, Result};
use caylex_permutation::Permutation;
use std::collections::HashMap;

/// A topologically ordered straight-line program. Indices are zero based;
/// Compose(a, b) applies a first, then b (the right-action convention).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlpInstruction {
    Identity,
    Input(usize),
    Compose(usize, usize),
    Inverse(usize),
}

/// A compact expression over the exact input sequence, including identities
/// and duplicates. It never expands a shared expression into an exponential word.
#[derive(Clone, Debug)]
pub struct InputGeneratorSlp {
    degree: usize,
    input_count: usize,
    instructions: Vec<SlpInstruction>,
    output: usize,
}

impl InputGeneratorSlp {
    pub(crate) fn extract_chain(
        nodes: &[SlpInstruction],
        roots: &[usize],
        degree: usize,
        input_count: usize,
    ) -> Self {
        if roots.is_empty() {
            return Self {
                degree,
                input_count,
                instructions: vec![SlpInstruction::Identity],
                output: 0,
            };
        }
        // Sparse, iterative postorder: both time and scratch storage depend on
        // reachable instructions, not on the size of the generator arena.
        let mut map = HashMap::new();
        let mut instructions = Vec::new();
        let mut pending = Vec::new();
        for &root in roots {
            pending.push((root, false));
            while let Some((i, expanded)) = pending.pop() {
                if map.contains_key(&i) {
                    continue;
                }
                if !expanded {
                    pending.push((i, true));
                    match nodes[i] {
                        SlpInstruction::Compose(a, b) => pending.extend([(b, false), (a, false)]),
                        SlpInstruction::Inverse(a) => pending.push((a, false)),
                        _ => {}
                    }
                    continue;
                }
                let node = match nodes[i] {
                    SlpInstruction::Compose(a, b) => SlpInstruction::Compose(map[&a], map[&b]),
                    SlpInstruction::Inverse(a) => SlpInstruction::Inverse(map[&a]),
                    other => other,
                };
                map.insert(i, instructions.len());
                instructions.push(node);
            }
        }
        let mut output = map[&roots[0]];
        for &root in &roots[1..] {
            let next = instructions.len();
            instructions.push(SlpInstruction::Compose(output, map[&root]));
            output = next;
        }
        Self {
            degree,
            input_count,
            instructions,
            output,
        }
    }
    pub fn instructions(&self) -> &[SlpInstruction] {
        &self.instructions
    }
    pub fn output(&self) -> usize {
        self.output
    }
    pub fn input_count(&self) -> usize {
        self.input_count
    }
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Evaluate with the constructor inputs followed by adjoined inputs, in
    /// their original order. Rebased groups and stabilizers keep that lineage.
    pub fn evaluate(&self, inputs: &[Permutation]) -> Result<Permutation> {
        if inputs.len() != self.input_count {
            return Err(Error::InvalidConstraint("SLP input count mismatch".into()));
        }
        for p in inputs {
            if p.degree() != self.degree {
                return Err(Error::DegreeMismatch {
                    expected: self.degree,
                    actual: p.degree(),
                });
            }
        }
        let mut uses = vec![0usize; self.instructions.len()];
        uses[self.output] = 1;
        for node in &self.instructions {
            match *node {
                SlpInstruction::Compose(a, b) => {
                    uses[a] += 1;
                    uses[b] += 1;
                }
                SlpInstruction::Inverse(a) => uses[a] += 1,
                _ => {}
            }
        }
        let mut values: Vec<Option<Permutation>> = Vec::with_capacity(self.instructions.len());
        for node in &self.instructions {
            caylex_core::resources::checkpoint()?;
            let value = match *node {
                SlpInstruction::Identity => Permutation::identity(self.degree)?,
                SlpInstruction::Input(i) => inputs[i].clone(),
                SlpInstruction::Compose(a, b) => values[a]
                    .as_ref()
                    .unwrap()
                    .compose(values[b].as_ref().unwrap())?,
                SlpInstruction::Inverse(a) => values[a].as_ref().unwrap().inverse(),
            };
            let mut release = |i: usize| {
                uses[i] -= 1;
                if uses[i] == 0 {
                    values[i] = None;
                }
            };
            match *node {
                SlpInstruction::Compose(a, b) => {
                    release(a);
                    release(b);
                }
                SlpInstruction::Inverse(a) => release(a),
                _ => {}
            }
            values.push(Some(value));
        }
        Ok(values[self.output].take().unwrap())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn extracts_only_reachable_nodes_with_sharing_and_ordered_roots() {
        let mut nodes = vec![SlpInstruction::Identity; 100_000];
        nodes.extend([
            SlpInstruction::Input(0),
            SlpInstruction::Input(1),
            SlpInstruction::Compose(100_000, 100_001),
            SlpInstruction::Inverse(100_002),
        ]);
        let slp = InputGeneratorSlp::extract_chain(&nodes, &[100_003, 100_000, 100_002], 3, 2);
        assert_eq!(slp.instructions.len(), 6);
        let a = Permutation::from_cycles(3, &[&[0, 1, 2]]).unwrap();
        let b = Permutation::from_cycles(3, &[&[0, 1]]).unwrap();
        let product = a.compose(&b).unwrap();
        let expected = product
            .inverse()
            .compose(&a)
            .unwrap()
            .compose(&product)
            .unwrap();
        assert_eq!(slp.evaluate(&[a, b]).unwrap(), expected);
    }
    #[test]
    fn deep_expression_extraction_is_iterative() {
        let mut nodes = vec![SlpInstruction::Input(0)];
        for i in 0..20_000 {
            nodes.push(SlpInstruction::Compose(i, 0));
        }
        let slp = InputGeneratorSlp::extract_chain(&nodes, &[20_000], 1, 1);
        assert_eq!(slp.instructions.len(), nodes.len());
        assert!(
            slp.evaluate(&[Permutation::identity(1).unwrap()])
                .unwrap()
                .is_identity()
        );
    }
}
