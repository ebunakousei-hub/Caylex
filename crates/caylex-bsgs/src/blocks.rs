//! Block systems of a group given only by generators (Atkinson's algorithm).
//!
//! A block system of `G` is a `G`-invariant equivalence relation on the
//! points. Merging `u ~ v` forces `u^g ~ v^g` for every generator `g`; closing
//! the pair `(0, beta)` under this rule gives the finest invariant relation in
//! which `0` and `beta` share a block. Callers that rely on the result being a
//! block system still check it against the generators (`verify` does), so
//! this module affects which structure is found, never what is proved.
use super::find_root;
use caylex_core::{Result, resources::checkpoint};

/// Reusable workspace for [`BlockFinder::finest_containing`].
pub(crate) struct BlockFinder {
    parent: Vec<usize>,
    size: Vec<usize>,
    queue: Vec<(usize, usize)>,
}
impl BlockFinder {
    pub(crate) fn new(degree: usize) -> Self {
        Self {
            parent: vec![0; degree],
            size: vec![1; degree],
            queue: Vec::with_capacity(degree),
        }
    }
    /// The finest block system in which `0` and `beta` (`beta != 0`) share a
    /// block, as one label per point (blocks numbered in the order of their
    /// least points, so the block of `0` is `0`); `None` if it is the single
    /// block of all points. `gens` must be permutations of `0..degree`.
    pub(crate) fn finest_containing(
        &mut self,
        gens: &[&[u32]],
        beta: usize,
    ) -> Result<Option<Vec<u32>>> {
        let n = self.parent.len();
        debug_assert!(beta != 0 && beta < n);
        for (i, (parent, size)) in self.parent.iter_mut().zip(&mut self.size).enumerate() {
            *parent = i;
            *size = 1;
        }
        self.queue.clear();
        self.parent[beta] = 0;
        self.size[0] = 2;
        if n == 2 {
            return Ok(None);
        }
        self.queue.push((0, beta));
        while let Some((u, v)) = self.queue.pop() {
            checkpoint()?;
            for &g in gens {
                let (gu, gv) = (g[u] as usize, g[v] as usize);
                let ru = find_root(&mut self.parent, gu);
                let rv = find_root(&mut self.parent, gv);
                if ru != rv {
                    let (keep, drop) = if ru < rv { (ru, rv) } else { (rv, ru) };
                    self.parent[drop] = keep;
                    self.size[keep] += self.size[drop];
                    if self.size[keep] == n {
                        return Ok(None);
                    }
                    self.queue.push((gu, gv));
                }
            }
        }
        let mut ids = vec![u32::MAX; n];
        let mut next = 0;
        let labels = (0..n)
            .map(|v| {
                let root = find_root(&mut self.parent, v);
                if ids[root] == u32::MAX {
                    ids[root] = next;
                    next += 1;
                }
                ids[root]
            })
            .collect();
        Ok(Some(labels))
    }
}
