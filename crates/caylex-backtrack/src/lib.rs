//! Ordered partitions with integer cell IDs and reversible swaps/splits.
use caylex_core::{Result, validate_degree};

#[derive(Debug)]
enum Undo {
    Swap(usize, usize),
    Split {
        start: usize,
        new_start: usize,
        old_len: usize,
    },
}

/// A contiguous vertex array, its inverse positions, and cells identified by
/// their start offset. A zero length means the position is not a cell boundary.
/// Checkpoints refer to the current history and must be restored in LIFO order.
#[derive(Debug)]
pub struct Partition {
    vertices: Vec<u32>,
    positions: Vec<usize>,
    lengths: Vec<usize>,
    cell_of: Vec<usize>,
    undo: Vec<Undo>,
}

impl Partition {
    pub fn new(colors: &[u32]) -> Result<Self> {
        let n = colors.len();
        validate_degree(n)?;
        let mut result = Self {
            vertices: (0..n as u32).collect(),
            positions: (0..n).collect(),
            lengths: vec![0; n],
            cell_of: vec![0; n],
            undo: Vec::new(),
        };
        if n != 0 {
            result.lengths[0] = n;
            result.split_by_key(0, colors);
        }
        result.undo.clear();
        Ok(result)
    }

    pub fn checkpoint(&self) -> usize {
        self.undo.len()
    }
    pub fn vertices(&self) -> &[u32] {
        &self.vertices
    }
    pub fn cells(&self) -> Vec<usize> {
        self.lengths
            .iter()
            .enumerate()
            .filter_map(|(i, &len)| (len != 0).then_some(i))
            .collect()
    }
    pub fn cell(&self, start: usize) -> &[u32] {
        &self.vertices[start..start + self.lengths[start]]
    }
    pub fn cell_of(&self, vertex: u32) -> usize {
        self.cell_of[vertex as usize]
    }
    pub fn is_discrete(&self) -> bool {
        self.lengths.iter().all(|&n| n == 1)
    }

    /// Smallest non-singleton cell; ties use the order of cell boundaries.
    pub fn branching_cell(&self) -> Option<usize> {
        self.lengths
            .iter()
            .enumerate()
            .filter(|&(_, &n)| n > 1)
            .min_by_key(|&(i, &n)| (n, i))
            .map(|(i, _)| i)
    }

    fn swap_raw(&mut self, a: usize, b: usize) {
        self.vertices.swap(a, b);
        self.positions[self.vertices[a] as usize] = a;
        self.positions[self.vertices[b] as usize] = b;
    }
    fn swap(&mut self, a: usize, b: usize) {
        if a != b {
            self.swap_raw(a, b);
            self.undo.push(Undo::Swap(a, b));
        }
    }
    fn split_at(&mut self, start: usize, new_start: usize) {
        let old_len = self.lengths[start];
        assert!(start < new_start && new_start < start + old_len);
        self.lengths[start] = new_start - start;
        self.lengths[new_start] = start + old_len - new_start;
        for &v in &self.vertices[new_start..start + old_len] {
            self.cell_of[v as usize] = new_start;
        }
        self.undo.push(Undo::Split {
            start,
            new_start,
            old_len,
        });
    }

    pub fn individualize(&mut self, vertex: u32) {
        let start = self.cell_of(vertex);
        if self.lengths[start] == 1 {
            return;
        }
        self.swap(start, self.positions[vertex as usize]);
        self.split_at(start, start + 1);
    }

    /// Sort one cell by per-vertex keys. Returns resulting boundaries if it
    /// splits, or an empty vector otherwise. Keys must cover the vertex domain.
    pub fn split_by_key(&mut self, start: usize, keys: &[u32]) -> Vec<usize> {
        let len = self.lengths[start];
        if len <= 1 {
            return Vec::new();
        }
        let mut sorted: Vec<_> = self
            .cell(start)
            .iter()
            .map(|&v| (keys[v as usize], v))
            .collect();
        if sorted.iter().all(|&(key, _)| key == sorted[0].0) {
            return Vec::new();
        }
        sorted.sort_unstable();
        for (offset, &(_, v)) in sorted.iter().enumerate() {
            self.swap(start + offset, self.positions[v as usize]);
        }
        let mut parts = vec![start];
        let mut previous = start;
        for offset in 1..len {
            if sorted[offset - 1].0 != sorted[offset].0 {
                let next = start + offset;
                self.split_at(previous, next);
                parts.push(next);
                previous = next;
            }
        }
        parts
    }

    pub fn rollback(&mut self, checkpoint: usize) {
        assert!(
            checkpoint <= self.undo.len(),
            "invalid partition checkpoint"
        );
        while self.undo.len() > checkpoint {
            match self.undo.pop().unwrap() {
                Undo::Swap(a, b) => self.swap_raw(a, b),
                Undo::Split {
                    start,
                    new_start,
                    old_len,
                } => {
                    self.lengths[start] = old_len;
                    self.lengths[new_start] = 0;
                    for &v in &self.vertices[new_start..start + old_len] {
                        self.cell_of[v as usize] = start;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nested_swaps_and_splits_restore_all_indices() {
        let mut p = Partition::new(&[1, 0, 1, 0, 1, 1]).unwrap();
        let original = p.vertices.clone();
        let cells = p.cells();
        let first = p.checkpoint();
        p.individualize(4);
        let second = p.checkpoint();
        let snapshot = p.vertices.clone();
        p.split_by_key(p.cell_of(5), &[0, 0, 1, 1, 2, 2]);
        p.individualize(3);
        p.rollback(second);
        assert_eq!(p.vertices, snapshot);
        p.rollback(first);
        assert_eq!(p.vertices, original);
        assert_eq!(p.cells(), cells);
        for (pos, &v) in p.vertices.iter().enumerate() {
            assert_eq!(p.positions[v as usize], pos);
            assert!(p.cell(p.cell_of(v)).contains(&v));
        }
    }
}
