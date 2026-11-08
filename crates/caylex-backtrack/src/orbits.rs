use caylex_permutation::Permutation;

/// Flat orbit labels with small-to-large merging. All members of a merged
/// component get their label updated at union time: a branch test is O(1).
#[derive(Debug)]
pub(crate) struct OrbitPartition {
    label: Vec<usize>,
    next: Vec<usize>,
    tail: Vec<usize>,
    size: Vec<usize>,
    searched: Vec<bool>,
    pub processed: usize,
}
impl OrbitPartition {
    pub fn new(n: usize) -> Self {
        Self {
            label: (0..n).collect(),
            next: vec![n; n],
            tail: (0..n).collect(),
            size: vec![1; n],
            searched: vec![false; n],
            processed: 0,
        }
    }
    pub fn reset(&mut self) {
        let n = self.label.len();
        for i in 0..n {
            self.label[i] = i;
            self.next[i] = n;
            self.tail[i] = i;
            self.size[i] = 1;
            self.searched[i] = false;
        }
        self.processed = 0;
    }
    fn union(&mut self, a: usize, b: usize) {
        let mut a = self.label[a];
        let mut b = self.label[b];
        if a == b {
            return;
        }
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
        self.searched[a] |= self.searched[b];
    }
    pub fn union_permutation(&mut self, p: &Permutation) {
        for (i, &x) in p.images().iter().enumerate() {
            self.union(i, x as usize);
        }
    }
    pub fn needs_search(&self, point: u32) -> bool {
        !self.searched[self.label[point as usize]]
    }
    pub fn mark_searched(&mut self, point: u32) {
        self.searched[self.label[point as usize]] = true;
    }
}
