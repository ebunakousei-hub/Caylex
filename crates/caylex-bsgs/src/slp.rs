use caylex_core::{Error, Result};
use caylex_permutation::Permutation;
// Keys are instruction indices (see `MixHasher`). The default SipHash was
// about 60% of extracting the long programs of random Schreier–Sims chains
// in `factorize_in_input_generators` (measured).
type IndexMap = crate::MixMap<usize, usize>;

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
    ) -> Result<Self> {
        caylex_core::resources::checkpoint()?;
        if roots.is_empty() {
            let result = Self {
                degree,
                input_count,
                instructions: vec![SlpInstruction::Identity],
                output: 0,
            };
            caylex_core::resources::checkpoint()?;
            return Ok(result);
        }
        // Sparse, iterative postorder: both time and scratch storage depend on
        // reachable instructions, not on the size of the generator arena.
        let mut map = IndexMap::default();
        let mut instructions = Vec::new();
        let mut pending = Vec::new();
        let mut steps = 0usize;
        for &root in roots {
            pending.push((root, false));
            while let Some((i, expanded)) = pending.pop() {
                if steps % 256 == 0 {
                    caylex_core::resources::checkpoint()?;
                }
                steps = steps.wrapping_add(1);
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
        for (i, &root) in roots[1..].iter().enumerate() {
            if i % 256 == 0 {
                caylex_core::resources::checkpoint()?;
            }
            let next = instructions.len();
            instructions.push(SlpInstruction::Compose(output, map[&root]));
            output = next;
        }
        caylex_core::resources::checkpoint()?;
        Ok(Self {
            degree,
            input_count,
            instructions,
            output,
        })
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
        self.evaluate_on(self.degree, inputs)
    }
    /// Evaluate on permutations of `degree` points instead, for example the
    /// images of the inputs under a homomorphism `φ`: the result is then
    /// `φ` of the element the program describes. `inputs` stand for the
    /// inputs in the order of [`Self::evaluate`].
    pub fn evaluate_on(&self, degree: usize, inputs: &[Permutation]) -> Result<Permutation> {
        caylex_core::resources::checkpoint()?;
        if inputs.len() != self.input_count {
            return Err(Error::InvalidConstraint("SLP input count mismatch".into()));
        }
        for (i, p) in inputs.iter().enumerate() {
            if i % 256 == 0 {
                caylex_core::resources::checkpoint()?;
            }
            if p.degree() != degree {
                return Err(Error::DegreeMismatch {
                    expected: degree,
                    actual: p.degree(),
                });
            }
        }
        let mut uses = vec![0usize; self.instructions.len()];
        uses[self.output] = 1;
        for (i, node) in self.instructions.iter().enumerate() {
            if i % 256 == 0 {
                caylex_core::resources::checkpoint()?;
            }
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
        // Released values of degree `degree`, whose storage the next
        // products and inverses reuse (programs from random Schreier–Sims
        // are long chains, and an allocation per instruction cost about as
        // much as the product itself; measured). The operands of an
        // instruction are released only after it is computed, so a buffer
        // taken here is never one of them. A buffer is allocated only when
        // none is free, so live plus free buffers never exceed the peak
        // number of live values: no more memory than dropping them.
        let mut free: Vec<Permutation> = Vec::new();
        for node in &self.instructions {
            caylex_core::resources::checkpoint()?;
            let value = match *node {
                SlpInstruction::Identity => Permutation::identity(degree)?,
                SlpInstruction::Input(i) => inputs[i].clone(),
                SlpInstruction::Compose(a, b) => {
                    let (a, b) = (values[a].as_ref().unwrap(), values[b].as_ref().unwrap());
                    match free.pop() {
                        Some(mut out) => {
                            a.compose_to(b, &mut out)?;
                            out
                        }
                        None => a.compose(b)?,
                    }
                }
                SlpInstruction::Inverse(a) => {
                    let a = values[a].as_ref().unwrap();
                    match free.pop() {
                        Some(mut out) => {
                            a.inverse_to(&mut out)?;
                            out
                        }
                        None => a.inverse(),
                    }
                }
            };
            let mut release = |i: usize| {
                uses[i] -= 1;
                if uses[i] == 0 {
                    if let Some(p) = values[i].take() {
                        free.push(p);
                    }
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
        let result = values[self.output].take().unwrap();
        caylex_core::resources::checkpoint()?;
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dag_extraction_propagates_resource_errors_and_can_be_retried() {
        let nodes = [SlpInstruction::Identity];
        let scope = caylex_core::ResourceScope::enter(caylex_core::ResourceLimits {
            time_limit_ms: Some(1),
            memory_limit_bytes: None,
        })
        .unwrap();
        std::thread::sleep(std::time::Duration::from_millis(5));
        assert!(matches!(
            InputGeneratorSlp::extract_chain(&nodes, &[0], 0, 0),
            Err(Error::TimeLimit { .. })
        ));
        drop(scope);
        let slp = InputGeneratorSlp::extract_chain(&nodes, &[0], 0, 0).unwrap();
        assert!(slp.evaluate(&[]).unwrap().is_identity());
    }

    #[test]
    fn extracts_only_reachable_nodes_with_sharing_and_ordered_roots() {
        let mut nodes = vec![SlpInstruction::Identity; 100_000];
        nodes.extend([
            SlpInstruction::Input(0),
            SlpInstruction::Input(1),
            SlpInstruction::Compose(100_000, 100_001),
            SlpInstruction::Inverse(100_002),
        ]);
        let slp =
            InputGeneratorSlp::extract_chain(&nodes, &[100_003, 100_000, 100_002], 3, 2).unwrap();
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
        let slp = InputGeneratorSlp::extract_chain(&nodes, &[20_000], 1, 1).unwrap();
        assert_eq!(slp.instructions.len(), nodes.len());
        assert!(
            slp.evaluate(&[Permutation::identity(1).unwrap()])
                .unwrap()
                .is_identity()
        );
    }
}
