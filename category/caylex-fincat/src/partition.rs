//! Union–find with the classes numbered by their least element, shared by
//! the colimits of [`crate::Copresheaf`] (and its left Kan extensions) and
//! by the coequalizers and pushouts of finite sets in `caylex-cap`.

/// Union–find on `0..n` that links the larger root under the smaller, with
/// path halving. So `parent[x] ≤ x` always (a link points to a smaller
/// root, and halving replaces a parent by an ancestor, smaller still),
/// and the root of a class is its least element.
///
/// Linking by index rather than by size costs a worse worst-case bound
/// (`O(m log_{1+m/n} n)` for `m` operations instead of `O(m α(n))`;
/// Tarjan and van Leeuwen), but numbering the classes by least element is
/// then a single increasing pass with no further array (see
/// [`Partition::classes`]), and the whole measured 1.6 to 3.5 times as
/// fast on random, path-shaped and binomial-tree-shaped inputs of 10^6
/// and 10^7 elements (against union by size; caylex-cap's `FinSets`,
/// 2026-11-27).
#[derive(Clone, Debug)]
pub struct Partition {
    parent: Vec<u32>,
}

impl Partition {
    /// The partition of `0..n` into singletons. The elements and the
    /// number of classes are `u32`, so `n ≤ u32::MAX` (panics otherwise).
    pub fn new(n: usize) -> Self {
        assert!(
            n <= u32::MAX as usize,
            "a partition of at most u32::MAX elements"
        );
        Self {
            parent: (0..n).map(|x| x as u32).collect(),
        }
    }
    /// The least element of the class of `x`.
    #[inline]
    pub fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let up = self.parent[self.parent[x as usize] as usize];
            self.parent[x as usize] = up;
            x = up;
        }
        x
    }
    /// Merges the classes of `a` and `b`.
    #[inline]
    pub fn union(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        if a < b {
            self.parent[b as usize] = a;
        } else if b < a {
            self.parent[a as usize] = b;
        }
    }
    /// The class of each element, the classes numbered by their least
    /// element, and the number of classes. In increasing order, `x` is the
    /// least element of its class iff it is a root, and otherwise its class
    /// is that of `parent[x] < x`, already numbered; so the classes
    /// overwrite the parents in place.
    pub fn classes(self) -> (Vec<u32>, usize) {
        let mut class = self.parent;
        let mut count = 0u32;
        for x in 0..class.len() {
            let p = class[x] as usize;
            class[x] = if p == x {
                count += 1;
                count - 1
            } else {
                class[p]
            };
        }
        (class, count as usize)
    }
}
