//! The automorphisms a search has found, in discovery order.

use caylex_permutation::Permutation;
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::mem::size_of;
use std::ops::Deref;

/// Distinct nonidentity permutations in the order they were first inserted.
///
/// A search without orbit (or coset) pruning meets every automorphism at a
/// leaf, so duplicate detection by a linear scan made it quadratic in the
/// number of leaves (`Sym(9)`: 410 s). The index buckets the list positions
/// by a hash of the images, so an insertion compares only the permutations
/// of its bucket. The hasher has fixed keys, and the list order is the
/// insertion order, so results are deterministic and identical to the scan.
#[derive(Debug, Default)]
pub(crate) struct GeneratorList {
    list: Vec<Permutation>,
    index: HashMap<u64, Vec<u32>>,
}
impl GeneratorList {
    fn key(p: &Permutation) -> u64 {
        let mut hasher = DefaultHasher::new();
        p.images().hash(&mut hasher);
        hasher.finish()
    }
    /// Appends `p` unless it is the identity or already listed; returns
    /// whether it was appended.
    pub(crate) fn insert(&mut self, p: Permutation) -> bool {
        if p.is_identity() {
            return false;
        }
        let bucket = self.index.entry(Self::key(&p)).or_default();
        if bucket.iter().any(|&i| self.list[i as usize] == p) {
            return false;
        }
        bucket.push(self.list.len() as u32);
        self.list.push(p);
        true
    }
    /// Like [`Self::insert`], cloning `p` only when it is new.
    pub(crate) fn insert_ref(&mut self, p: &Permutation) -> bool {
        if p.is_identity() || self.contains(p) {
            return false;
        }
        self.insert(p.clone())
    }
    pub(crate) fn contains(&self, p: &Permutation) -> bool {
        self.index
            .get(&Self::key(p))
            .is_some_and(|bucket| bucket.iter().any(|&i| self.list[i as usize] == *p))
    }
    /// Bytes held: the permutations' images and about one index entry each.
    pub(crate) fn memory_bytes(&self, degree: usize) -> usize {
        self.list.len() * (degree * size_of::<u32>() + size_of::<(u64, Vec<u32>)>() + 4)
    }
    pub(crate) fn into_vec(self) -> Vec<Permutation> {
        self.list
    }
}
impl Deref for GeneratorList {
    type Target = [Permutation];
    fn deref(&self) -> &[Permutation] {
        &self.list
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keeps_first_occurrences_in_order_and_skips_the_identity() {
        let p = |v: &[u32]| Permutation::new(v.to_vec()).unwrap();
        let mut list = GeneratorList::default();
        assert!(!list.insert(p(&[0, 1, 2])));
        assert!(list.insert(p(&[1, 0, 2])));
        assert!(list.insert(p(&[1, 2, 0])));
        assert!(!list.insert(p(&[1, 0, 2])));
        assert!(!list.insert_ref(&p(&[1, 2, 0])));
        assert!(list.insert_ref(&p(&[0, 2, 1])));
        assert_eq!(
            list.iter().map(|g| g.images().to_vec()).collect::<Vec<_>>(),
            vec![vec![1, 0, 2], vec![1, 2, 0], vec![0, 2, 1]]
        );
        assert!(list.contains(&p(&[0, 2, 1])));
        assert!(!list.contains(&p(&[2, 1, 0])));
    }
}
