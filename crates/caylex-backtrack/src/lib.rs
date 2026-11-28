//! Reusable partition/refiner search. This crate has NO dependency on BSGS:
//! search-time pruning uses only discovered permutations and orbit arrays.
mod generators;
mod orbits;
mod prefix_table;
mod search;
mod trace;
use caylex_core::{Result, validate_degree};
pub use search::{BranchContext, CanonicalAction, ColoredCsrView, RefinerSession};
pub use search::{
    RawSearchResult, RefinementContext, Refiner, SearchConfig, SearchStats, Side, canonical_search,
    canonical_search_with_generators, subgroup_search, transporter_search,
};
pub use trace::{RBase, TraceEvent};

#[derive(Debug)]
struct Split {
    start: usize,
    new_start: usize,
    old_len: usize,
}

/// Cell IDs are start offsets. Cell order is invariant; order WITHIN a cell is
/// deliberately unspecified and is not restored by rollback. Iterating cells
/// follows linked boundaries without a scan or temporary allocation.
#[derive(Debug)]
pub struct Partition {
    vertices: Vec<u32>,
    positions: Vec<usize>,
    lengths: Vec<usize>,
    cell_of: Vec<usize>,
    next: Vec<usize>,
    cell_count: usize,
    undo: Vec<Split>,
    /// Scratch of `split_by_key_into`: `(key << 32) | vertex` of one cell.
    sort_buf: Vec<u64>,
}
impl Partition {
    pub fn new(colors: &[u32]) -> Result<Self> {
        let n = colors.len();
        validate_degree(n)?;
        let mut p = Self {
            vertices: (0..n as u32).collect(),
            positions: (0..n).collect(),
            lengths: vec![0; n],
            cell_of: vec![0; n],
            next: vec![n; n],
            cell_count: usize::from(n != 0),
            undo: Vec::with_capacity(n),
            sort_buf: Vec::new(),
        };
        if n != 0 {
            p.lengths[0] = n;
            let mut parts = Vec::with_capacity(n);
            p.split_by_key_into(0, colors, &mut parts);
        }
        p.undo.clear();
        Ok(p)
    }
    pub fn degree(&self) -> usize {
        self.vertices.len()
    }
    pub fn checkpoint(&self) -> usize {
        self.undo.len()
    }
    pub fn vertices(&self) -> &[u32] {
        &self.vertices
    }
    pub fn cell_count(&self) -> usize {
        self.cell_count
    }
    pub fn cell_assignment(&self) -> Vec<usize> {
        self.cell_of.clone()
    }
    pub fn split_events_since(&self, mark: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.undo[mark..].iter().map(|s| (s.start, s.new_start))
    }
    /// The splits since `mark`, in order, as `(start, new_start, length)`:
    /// the cell at `start` of `length` points became `start..new_start` and
    /// `new_start..start + length`.
    pub fn splits_since(&self, mark: usize) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        self.undo[mark..]
            .iter()
            .map(|s| (s.start, s.new_start, s.old_len))
    }
    pub fn cells(&self) -> Cells<'_> {
        Cells {
            partition: self,
            next: 0,
        }
    }
    pub fn next_cell(&self, cell: usize) -> usize {
        self.next[cell]
    }
    pub fn cell(&self, start: usize) -> &[u32] {
        &self.vertices[start..start + self.lengths[start]]
    }
    pub fn cell_of(&self, vertex: u32) -> usize {
        self.cell_of[vertex as usize]
    }
    pub fn is_discrete(&self) -> bool {
        self.cell_count == self.vertices.len()
    }
    /// The smallest non-singleton cell, the first of equal sizes. Cells are
    /// visited in position order, so the first cell of size 2 (the least
    /// possible) is the answer and ends the scan.
    pub fn branching_cell(&self) -> Option<usize> {
        let n = self.vertices.len();
        let mut best: Option<(usize, usize)> = None;
        let mut cell = 0;
        while cell < n {
            let len = self.lengths[cell];
            if len > 1 && best.is_none_or(|(size, _)| len < size) {
                best = Some((len, cell));
                if len == 2 {
                    break;
                }
            }
            cell = self.next[cell];
        }
        best.map(|(_, cell)| cell)
    }
    fn split_at(&mut self, start: usize, new_start: usize) {
        let end = start + self.lengths[start];
        self.split_unlabelled(start, new_start);
        self.label(new_start, end);
    }
    /// Splits the cell at `start` at `new_start` and records the split, but
    /// leaves `cell_of` of the new cell `new_start..` unchanged: the caller
    /// must [`Self::label`] it before `cell_of` is read again.
    fn split_unlabelled(&mut self, start: usize, new_start: usize) {
        let old_len = self.lengths[start];
        assert!(start < new_start && new_start < start + old_len);
        self.lengths[start] = new_start - start;
        self.lengths[new_start] = start + old_len - new_start;
        self.next[new_start] = self.next[start];
        self.next[start] = new_start;
        self.cell_count += 1;
        self.undo.push(Split {
            start,
            new_start,
            old_len,
        });
    }
    /// Sets `cell_of` of the points at positions `from..to` to `from`.
    fn label(&mut self, from: usize, to: usize) {
        self.label_as(from, from, to);
    }
    /// Sets `cell_of` of the points at positions `from..to` to `cell`.
    fn label_as(&mut self, cell: usize, from: usize, to: usize) {
        for &v in &self.vertices[from..to] {
            self.cell_of[v as usize] = cell;
        }
    }
    pub fn individualize(&mut self, vertex: u32) {
        let start = self.cell_of(vertex);
        if self.lengths[start] == 1 {
            return;
        }
        let pos = self.positions[vertex as usize];
        self.vertices.swap(start, pos);
        self.positions[self.vertices[pos] as usize] = pos;
        self.positions[vertex as usize] = start;
        self.split_at(start, start + 1);
    }
    /// No allocation on uniform cells, and no vertex-copy/swap undo log. The
    /// supplied output buffer is reusable; parts are ordered by exact key.
    pub fn split_by_key_into(&mut self, start: usize, keys: &[u32], parts: &mut Vec<usize>) {
        parts.clear();
        let len = self.lengths[start];
        if len <= 2 {
            // Uniformity test and the two-point swap as for any key type.
            self.split_by_values(start, keys, parts);
            return;
        }
        let key = keys[self.vertices[start] as usize];
        if self.cell(start).iter().all(|&v| keys[v as usize] == key) {
            return;
        }
        // The points are sorted by `(key, vertex)`, packed into one `u64`
        // so that the sort compares integers instead of looking keys up.
        // The parts, their order (by key) and the recorded splits are those
        // of any sort by key; only the order of the points inside a part
        // differs (ascending), which `Partition` leaves unspecified (see
        // the type's documentation: rollback does not restore it either).
        let mut buf = std::mem::take(&mut self.sort_buf);
        buf.clear();
        buf.extend(
            self.vertices[start..start + len]
                .iter()
                .map(|&v| (u64::from(keys[v as usize]) << 32) | u64::from(v)),
        );
        buf.sort_unstable();
        for (pos, &packed) in (start..).zip(&buf) {
            let v = packed as u32;
            self.vertices[pos] = v;
            self.positions[v as usize] = pos;
        }
        // As in `split_by_values`: cut left to right, label each part once.
        parts.push(start);
        let mut previous = start;
        for i in 1..len {
            if buf[i] >> 32 != buf[i - 1] >> 32 {
                self.split_unlabelled(previous, start + i);
                parts.push(start + i);
                previous = start + i;
            }
        }
        for i in 1..parts.len() {
            let to = parts.get(i + 1).copied().unwrap_or(start + len);
            self.label(parts[i], to);
        }
        self.sort_buf = buf;
    }
    pub fn split_by_signature_into(
        &mut self,
        start: usize,
        keys: &[Vec<(u64, u32)>],
        parts: &mut Vec<usize>,
    ) {
        self.split_by_values(start, keys, parts);
    }
    fn split_by_values<T: Ord>(&mut self, start: usize, keys: &[T], parts: &mut Vec<usize>) {
        parts.clear();
        let len = self.lengths[start];
        if len <= 1 {
            return;
        }
        let key = &keys[self.vertices[start] as usize];
        if self.cell(start).iter().all(|&v| &keys[v as usize] == key) {
            return;
        }
        if len == 2 {
            if keys[self.vertices[start] as usize] > keys[self.vertices[start + 1] as usize] {
                self.vertices.swap(start, start + 1);
            }
            self.positions[self.vertices[start] as usize] = start;
            self.positions[self.vertices[start + 1] as usize] = start + 1;
            self.split_at(start, start + 1);
            parts.extend([start, start + 1]);
            return;
        }
        self.vertices[start..start + len]
            .sort_unstable_by(|&a, &b| keys[a as usize].cmp(&keys[b as usize]));
        for pos in start..start + len {
            self.positions[self.vertices[pos] as usize] = pos;
        }
        // The splits are recorded left to right, each cutting the remainder
        // of the cell, exactly as before (`splits_since` replays them). Each
        // split used to relabel the whole remainder, `O(len)` per part and
        // `O(len²)` for a cell cut into singletons; the final `cell_of` of a
        // point is the start of its own part either way, so each part is
        // labelled once, after the cuts. Nothing reads `cell_of` between.
        parts.push(start);
        let mut previous = start;
        for pos in start + 1..start + len {
            if keys[self.vertices[pos - 1] as usize] != keys[self.vertices[pos] as usize] {
                self.split_unlabelled(previous, pos);
                parts.push(pos);
                previous = pos;
            }
        }
        for i in 1..parts.len() {
            let to = parts.get(i + 1).copied().unwrap_or(start + len);
            self.label(parts[i], to);
        }
    }
    pub fn split_by_key(&mut self, start: usize, keys: &[u32]) -> Vec<usize> {
        let mut parts = Vec::new();
        self.split_by_key_into(start, keys, &mut parts);
        parts
    }
    pub fn rollback(&mut self, checkpoint: usize) {
        assert!(
            checkpoint <= self.undo.len(),
            "invalid partition checkpoint"
        );
        while self.undo.len() > checkpoint {
            let Split {
                start,
                new_start,
                old_len,
            } = self.undo.pop().unwrap();
            self.lengths[start] = old_len;
            self.lengths[new_start] = 0;
            self.next[start] = self.next[new_start];
            self.cell_count -= 1;
            // Undoing this split sets `cell_of` to `start` on
            // `new_start..start + old_len`. If the split undone next (still
            // above the checkpoint) relabels a range containing that one, it
            // overwrites every point written here, and nothing reads
            // `cell_of` in between, so the write is skipped. A cell cut into
            // parts left to right is undone right to left, each split inside
            // the one before, so the undo costs `O(len)`, not `O(len²)`.
            let end = start + old_len;
            let overwritten = self.undo.len() > checkpoint && {
                let below = &self.undo[self.undo.len() - 1];
                below.new_start <= new_start && end <= below.start + below.old_len
            };
            if !overwritten {
                self.label_as(start, new_start, end);
            }
        }
    }
}
pub struct Cells<'a> {
    partition: &'a Partition,
    next: usize,
}
impl Iterator for Cells<'_> {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        if self.next >= self.partition.vertices.len() {
            return None;
        }
        let cell = self.next;
        self.next = self.partition.next[cell];
        Some(cell)
    }
}

#[derive(Debug)]
struct SparseSet {
    dense: Vec<usize>,
    sparse: Vec<usize>,
}
impl SparseSet {
    fn new(n: usize) -> Self {
        Self {
            dense: Vec::with_capacity(n),
            sparse: vec![0; n],
        }
    }
    fn insert(&mut self, x: usize) -> bool {
        let index = self.sparse[x];
        if self.dense.get(index) == Some(&x) {
            return false;
        }
        self.sparse[x] = self.dense.len();
        self.dense.push(x);
        true
    }
    /// Inserts `x`, which the caller knows is absent.
    fn insert_absent(&mut self, x: usize) {
        debug_assert!(self.dense.get(self.sparse[x]) != Some(&x));
        self.sparse[x] = self.dense.len();
        self.dense.push(x);
    }
    fn clear(&mut self) {
        self.dense.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn logical(p: &Partition) -> Vec<Vec<u32>> {
        p.cells()
            .map(|c| {
                let mut v = p.cell(c).to_vec();
                v.sort_unstable();
                v
            })
            .collect()
    }
    #[test]
    fn rollback_restores_cells_not_irrelevant_internal_order() {
        let mut p = Partition::new(&[1, 0, 1, 0, 1, 1]).unwrap();
        let original = logical(&p);
        let mark = p.checkpoint();
        p.individualize(4);
        let nested = p.checkpoint();
        let snapshot = logical(&p);
        p.split_by_key(p.cell_of(5), &[0, 0, 1, 1, 2, 2]);
        p.individualize(3);
        p.rollback(nested);
        assert_eq!(logical(&p), snapshot);
        p.rollback(mark);
        assert_eq!(logical(&p), original);
        for (pos, &v) in p.vertices.iter().enumerate() {
            assert_eq!(p.positions[v as usize], pos);
            assert!(p.cell(p.cell_of(v)).contains(&v));
        }
        assert_eq!(p.cells().count(), p.cell_count());
    }
    #[test]
    fn two_vertex_splits_preserve_positions_and_rollback() {
        for keys in [[1, 2], [2, 1], [1, 1]] {
            let mut p = Partition::new(&[0, 0]).unwrap();
            let mark = p.checkpoint();
            let mut parts = vec![];
            p.split_by_key_into(0, &keys, &mut parts);
            if keys[0] == keys[1] {
                assert!(parts.is_empty());
            } else {
                assert_eq!(parts, [0, 1]);
                assert!(keys[p.vertices[0] as usize] < keys[p.vertices[1] as usize]);
            }
            p.rollback(mark);
            assert_eq!(logical(&p), vec![vec![0, 1]]);
            p.individualize(0);
            assert_eq!(p.cell(0), [0]);
            assert_eq!(p.cell(1), [1]);
        }
    }
    /// Every internal invariant `cell_of`, `positions`, `lengths`, `next`
    /// and `cell_count` must satisfy, checked from scratch.
    fn assert_consistent(p: &Partition) {
        let n = p.degree();
        let mut start = 0;
        let mut cells = 0;
        while start < n {
            let len = p.lengths[start];
            assert!(len >= 1);
            assert_eq!(p.next[start], start + len, "cells are consecutive runs");
            for pos in start..start + len {
                let v = p.vertices[pos];
                assert_eq!(p.positions[v as usize], pos);
                assert_eq!(p.cell_of[v as usize], start, "cell_of of {v}");
            }
            cells += 1;
            start += len;
        }
        assert_eq!(start, n);
        assert_eq!(cells, p.cell_count());
        let smallest = p
            .cells()
            .filter(|&c| p.lengths[c] > 1)
            .min_by_key(|&c| (p.lengths[c], c));
        assert_eq!(p.branching_cell(), smallest);
    }
    #[test]
    fn batched_labelling_keeps_every_invariant_through_splits_and_rollbacks() {
        // Splits into many parts (the case whose labelling was batched),
        // individualizations and nested rollbacks in a random order, with
        // the full invariants checked after every step.
        let mut state = 0x2545_F491_4F6C_DD1Du64;
        let mut below = |m: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % m as u64) as usize
        };
        for n in [1usize, 2, 3, 7, 16, 40] {
            let colors: Vec<u32> = (0..n).map(|_| below(3) as u32).collect();
            let mut p = Partition::new(&colors).unwrap();
            assert_consistent(&p);
            // (checkpoint, cells, recorded splits) at each mark.
            type Mark = (usize, Vec<Vec<u32>>, Vec<(usize, usize, usize)>);
            let mut marks: Vec<Mark> = vec![];
            let mut parts = vec![];
            for _ in 0..400 {
                match below(5) {
                    0 => marks.push((p.checkpoint(), logical(&p), p.splits_since(0).collect())),
                    1 if !marks.is_empty() => {
                        let (mark, cells, splits) = marks.swap_remove(below(marks.len()));
                        marks.retain(|m| m.0 <= mark);
                        p.rollback(mark);
                        assert_eq!(logical(&p), cells);
                        assert_eq!(p.splits_since(0).collect::<Vec<_>>(), splits);
                    }
                    2 => p.individualize(below(n) as u32),
                    _ => {
                        let cell = p.cell_of(below(n) as u32);
                        let range = 1 + below(n);
                        let keys: Vec<u32> = (0..n).map(|_| below(range) as u32).collect();
                        let before = p.cell(cell).to_vec();
                        let mark = p.checkpoint();
                        p.split_by_key_into(cell, &keys, &mut parts);
                        // Parts in key order, recorded left to right, each
                        // cutting the remainder of the cell.
                        let mut expected = vec![];
                        for w in parts.windows(2) {
                            expected.push((w[0], w[1], cell + before.len() - w[0]));
                            assert!(
                                keys[p.cell(w[0])[0] as usize] < keys[p.cell(w[1])[0] as usize]
                            );
                        }
                        assert_eq!(p.splits_since(mark).collect::<Vec<_>>(), expected);
                    }
                }
                assert_consistent(&p);
            }
        }
    }
    #[test]
    fn uniform_cell_does_not_grow_scratch_or_undo() {
        let mut p = Partition::new(&[0; 100]).unwrap();
        let mut parts = Vec::new();
        for _ in 0..100 {
            p.split_by_key_into(0, &[0; 100], &mut parts);
        }
        assert_eq!(parts.capacity(), 0);
        assert_eq!(p.checkpoint(), 0);
    }
}
