use caylex_permutation::Permutation;

/// Flat orbit labels with small-to-large merging. All members of a merged
/// component get their label updated at union time: a branch test is O(1).
#[derive(Debug)]
pub(crate) struct OrbitPartition {
    label: Vec<usize>,
    next: Vec<usize>,
    tail: Vec<usize>,
    size: Vec<usize>,
    searched: Vec<u32>,
    /// Orbits containing a searched point whose subtree held a group element.
    found: Vec<u32>,
    epoch: u32,
    merged: bool,
    pub processed: usize,
}

impl OrbitPartition {
    pub fn new(n: usize) -> Self {
        Self {
            label: (0..n).collect(),
            next: vec![n; n],
            tail: (0..n).collect(),
            size: vec![1; n],
            searched: vec![0; n],
            found: vec![0; n],
            epoch: 1,
            merged: false,
            processed: 0,
        }
    }
    pub fn reset(&mut self) {
        self.processed = 0;
        // Epoch marks clear searched flags in O(1), including frames reused
        // before any automorphism has been discovered.
        if let Some(epoch) = self.epoch.checked_add(1) {
            self.epoch = epoch;
        } else {
            self.searched.fill(0);
            self.found.fill(0);
            self.epoch = 1;
        }
        if !self.merged {
            return;
        }
        let n = self.label.len();
        for i in 0..n {
            self.label[i] = i;
            self.next[i] = n;
            self.tail[i] = i;
            self.size[i] = 1;
        }
        self.merged = false;
    }
    fn union(&mut self, a: usize, b: usize) {
        let mut a = self.label[a];
        let mut b = self.label[b];
        if a == b {
            return;
        }
        self.merged = true;
        if self.size[a] < self.size[b] {
            std::mem::swap(&mut a, &mut b);
        }
        let mut p = b;
        while p < self.label.len() {
            self.label[p] = a;
            p = self.next[p];
        }
        self.next[self.tail[a]] = b;
        self.tail[a] = self.tail[b];
        self.size[a] += self.size[b];
        if self.searched[b] == self.epoch {
            self.searched[a] = self.epoch;
        }
        if self.found[b] == self.epoch {
            self.found[a] = self.epoch;
        }
    }
    /// `union(i, i)` changes nothing (both labels are equal), so fixed
    /// points are skipped.
    pub fn union_permutation(&mut self, p: &Permutation) {
        for (i, &x) in p.images().iter().enumerate() {
            if i != x as usize {
                self.union(i, x as usize);
            }
        }
    }
    pub fn union_conjugated(&mut self, a: &Permutation, b: &Permutation, a_inv: &Permutation) {
        let a_img = a.images();
        let b_img = b.images();
        let inv_img = a_inv.images();
        for (i, &ax) in a_img.iter().enumerate() {
            let y = inv_img[b_img[ax as usize] as usize] as usize;
            if i != y {
                self.union(i, y);
            }
        }
    }
    pub fn needs_search(&self, point: u32) -> bool {
        self.searched[self.label[point as usize]] != self.epoch
    }
    pub fn mark_searched(&mut self, point: u32) {
        let root = self.label[point as usize];
        self.searched[root] = self.epoch;
    }
    /// Record that the searched subtree below `point` contained an element of
    /// the solution group. Orbits here come from a subgroup of the prefix
    /// stabilizer, so the flag is shared by the whole orbit.
    pub fn mark_found(&mut self, point: u32) {
        let root = self.label[point as usize];
        self.found[root] = self.epoch;
    }
    pub fn is_found(&self, point: u32) -> bool {
        self.found[self.label[point as usize]] == self.epoch
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reset_clears_marks_and_merges_across_frame_reuse() {
        let mut orbits = OrbitPartition::new(8);
        for _ in 0..3 {
            orbits.mark_searched(3);
            orbits.mark_searched(3);
            assert!(!orbits.needs_search(3));
            orbits.processed = 7;
            orbits.reset();
            assert_eq!(orbits.processed, 0);
            assert!((0..8).all(|v| orbits.needs_search(v)));
        }
        orbits.mark_searched(3);
        orbits.union(1, 3);
        orbits.union(4, 5);
        orbits.union(4, 6);
        orbits.union(1, 4);
        for v in [1, 3, 4, 5, 6] {
            assert!(!orbits.needs_search(v));
        }
        assert!(orbits.needs_search(0));
        orbits.reset();
        assert_eq!(orbits.label, (0..8).collect::<Vec<_>>());
        assert_eq!(orbits.next, vec![8; 8]);
        assert_eq!(orbits.tail, (0..8).collect::<Vec<_>>());
        assert_eq!(orbits.size, vec![1; 8]);
        assert!((0..8).all(|v| orbits.needs_search(v)));
        orbits.epoch = u32::MAX;
        orbits.mark_searched(2);
        orbits.reset();
        assert!((0..8).all(|v| orbits.needs_search(v)));
    }
}
