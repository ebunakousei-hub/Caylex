//! Products of discovered automorphisms sifted along the current prefix.
//!
//! At a search node with prefix `b_0..b_{k-1}`, the table holds, for some
//! pairs `(level, point)`, an element `u` of the discovered group that fixes
//! `b_0..b_{level-1}` and maps `b_level` to `point`, with its inverse.
//! Sifting `g` along the prefix divides it by these elements; a residue that
//! fixes the whole prefix lies in the prefix stabilizer of the discovered
//! group, so its orbits may prune candidates. Without a match the element is
//! stored instead. This is a partial Schreier–Sims without a BSGS: it can
//! only find fewer stabilizer elements than exist, which weakens pruning but
//! never changes a result.
use caylex_core::{Result, resources::checkpoint};
use caylex_permutation::Permutation;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::mem::size_of;

use crate::orbits::OrbitPartition;

/// One stored coset representative of the prefix chain (its `(level,
/// point)` is the key of the table's index).
pub(crate) struct Entry {
    pub(crate) element: Permutation,
    pub(crate) inverse: Permutation,
}
impl Entry {
    fn oriented(&self, inverse: bool) -> &Permutation {
        if inverse {
            &self.inverse
        } else {
            &self.element
        }
    }
}

/// The stored representatives, in insertion order, with an index by
/// `(level, point)` (each pair is stored at most once).
#[derive(Default)]
pub(crate) struct PrefixTable {
    entries: Vec<Entry>,
    index: HashMap<u64, usize, BuildHasherDefault<KeyHasher>>,
}

/// Packs `(level, point)` into one index key.
fn key(level: usize, point: u32) -> u64 {
    ((level as u64) << 32) | u64::from(point)
}

/// Mixes the packed keys with one multiplication. The keys are levels and
/// points of one search, so SipHash's resistance to chosen collisions buys
/// nothing (a collision only costs time) and cost a fifth of the closure.
#[derive(Default)]
struct KeyHasher(u64);
impl Hasher for KeyHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(self.0 ^ u64::from(b));
        }
    }
    fn write_u64(&mut self, key: u64) {
        let x = (key ^ (key >> 29)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = x ^ (x >> 32);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
impl PrefixTable {
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
    pub(crate) fn entries(&self) -> &[Entry] {
        &self.entries
    }
    pub(crate) fn clear(&mut self) {
        self.entries.clear();
        self.index.clear();
    }
    /// Lower bound on the heap memory held, for a degree-`degree` search.
    pub(crate) fn memory_bytes(&self, degree: usize) -> usize {
        self.entries.len() * (2 * degree * size_of::<u32>() + size_of::<(u64, usize)>())
    }
    /// Sifts `g` along `prefix`. Returns the residue if it fixes the prefix
    /// and is not the identity; `None` if it is the identity or if a new
    /// representative was stored (the residue at the first unmatched level).
    pub(crate) fn sift(&mut self, mut g: Permutation, prefix: &[u32]) -> Option<Permutation> {
        for (level, &base_point) in prefix.iter().enumerate() {
            let point = g.images()[base_point as usize];
            if point == base_point {
                continue;
            }
            match self.index.get(&key(level, point)) {
                Some(&i) => g.compose_assign(&self.entries[i].inverse).ok()?,
                None => {
                    let inverse = g.inverse();
                    self.index.insert(key(level, point), self.entries.len());
                    self.entries.push(Entry {
                        element: g,
                        inverse,
                    });
                    return None;
                }
            }
        }
        (!g.is_identity()).then_some(g)
    }
    /// Closes products of the representatives stored from `first` on with
    /// all earlier ones (both orientations of each), within a budget of 512
    /// products, adding the orbits of every residue to `orbits`. A bounded
    /// budget weakens pruning if exhausted, never the exact leaf condition.
    /// Returns the products formed and the residues found.
    pub(crate) fn close(
        &mut self,
        prefix: &[u32],
        first: usize,
        orbits: &mut OrbitPartition,
    ) -> Result<(u64, u64)> {
        let mut row = first;
        let mut products = 0;
        let mut residues = 0;
        while row < self.entries.len() && products < 512 {
            for other in 0..=row {
                for variant in 0..4 {
                    if products == 512 {
                        return Ok((products, residues));
                    }
                    let a = self.entries[row].oriented(variant & 1 == 1);
                    let b = self.entries[other].oriented(variant & 2 == 2);
                    if products % 8 == 0 {
                        checkpoint()?;
                    }
                    let product = a.compose(b)?;
                    products += 1;
                    if let Some(stabilizer) = self.sift(product, prefix) {
                        debug_assert!(prefix.iter().all(|&v| stabilizer.images()[v as usize] == v));
                        orbits.union_permutation(&stabilizer);
                        residues += 1;
                    }
                }
            }
            row += 1;
        }
        Ok((products, residues))
    }
}
