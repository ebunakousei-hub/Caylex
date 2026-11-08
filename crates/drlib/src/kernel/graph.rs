//! Simple undirected graphs on `0..n` with word-parallel adjacency rows.
//!
//! Port of `drlib/lib/graph.g` (constructors, complement, components, graph6)
//! with bitset rows so that the induced-copy search can intersect candidate
//! sets a word at a time.

use anyhow::{Result, bail, ensure};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Graph {
    n: usize,
    w: usize,
    rows: Vec<u64>,
}

#[inline]
pub fn words_for(n: usize) -> usize {
    n.div_ceil(64).max(1)
}

impl Graph {
    pub fn empty(n: usize) -> Self {
        let w = words_for(n);
        Graph {
            n,
            w,
            rows: vec![0; n * w],
        }
    }

    pub fn from_edges(n: usize, edges: &[(usize, usize)]) -> Result<Self> {
        let mut g = Graph::empty(n);
        for &(a, b) in edges {
            ensure!(
                a < n && b < n && a != b,
                "invalid edge ({a},{b}) for {n} vertices"
            );
            g.add_edge(a, b);
        }
        Ok(g)
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }
    /// Number of 64-bit words per adjacency row.
    #[inline]
    pub fn words(&self) -> usize {
        self.w
    }
    #[inline]
    pub fn row(&self, v: usize) -> &[u64] {
        &self.rows[v * self.w..(v + 1) * self.w]
    }
    #[inline]
    pub fn has_edge(&self, a: usize, b: usize) -> bool {
        self.rows[a * self.w + (b >> 6)] >> (b & 63) & 1 == 1
    }
    pub fn add_edge(&mut self, a: usize, b: usize) {
        self.rows[a * self.w + (b >> 6)] |= 1 << (b & 63);
        self.rows[b * self.w + (a >> 6)] |= 1 << (a & 63);
    }
    pub fn degree(&self, v: usize) -> usize {
        self.row(v).iter().map(|x| x.count_ones() as usize).sum()
    }
    pub fn degrees(&self) -> Vec<usize> {
        (0..self.n).map(|v| self.degree(v)).collect()
    }
    pub fn neighbors(&self, v: usize) -> impl Iterator<Item = usize> + '_ {
        BitIter::new(self.row(v))
    }
    pub fn edge_count(&self) -> usize {
        self.rows
            .iter()
            .map(|x| x.count_ones() as usize)
            .sum::<usize>()
            / 2
    }
    pub fn edges(&self) -> Vec<(usize, usize)> {
        let mut e = Vec::with_capacity(self.edge_count());
        for a in 0..self.n {
            for b in self.neighbors(a).filter(|&b| b > a) {
                e.push((a, b));
            }
        }
        e
    }

    pub fn complement(&self) -> Graph {
        let mut g = Graph::empty(self.n);
        if self.n <= 1 {
            return g;
        }
        let last_mask = if self.n & 63 == 0 {
            u64::MAX
        } else {
            (1u64 << (self.n & 63)) - 1
        };
        for a in 0..self.n {
            let src = &self.rows[a * self.w..(a + 1) * self.w];
            let dst = &mut g.rows[a * self.w..(a + 1) * self.w];
            for w in 0..self.w {
                dst[w] = !src[w];
            }
            dst[self.w - 1] &= last_mask;
            dst[a >> 6] &= !(1u64 << (a & 63));
        }
        g
    }

    /// Induced subgraph on `vs`; vertex `vs[i]` becomes `i`.
    pub fn induced(&self, vs: &[usize]) -> Graph {
        let m = vs.len();
        let mut g = Graph::empty(m);
        for i in 0..m {
            let row = self.row(vs[i]);
            for j in 0..i {
                let vj = vs[j];
                if (row[vj >> 6] >> (vj & 63)) & 1 == 1 {
                    g.add_edge(i, j);
                }
            }
        }
        g
    }

    /// Relabel so that vertex `v` becomes `p[v]`.
    pub fn relabel(&self, p: &[u32]) -> Graph {
        let mut g = Graph::empty(self.n);
        for a in 0..self.n {
            let pa = p[a] as usize;
            for b in self.neighbors(a) {
                if b > a {
                    g.add_edge(pa, p[b] as usize);
                }
            }
        }
        g
    }

    /// Upper-triangle adjacency code of `self.relabel(p)` without allocating the relabelled graph.
    pub fn relabel_code(&self, p: &[u32]) -> Vec<u64> {
        let total = self.n * self.n.saturating_sub(1) / 2;
        let mut c = vec![0u64; total.div_ceil(64).max(1)];
        for a in 0..self.n {
            let pa = p[a] as usize;
            for b in self.neighbors(a) {
                if b > a {
                    let pb = p[b] as usize;
                    let (i, j) = if pa < pb { (pa, pb) } else { (pb, pa) };
                    let k = j * (j - 1) / 2 + i;
                    c[k >> 6] |= 1u64 << (63 - (k & 63));
                }
            }
        }
        c
    }

    pub fn component_of(&self, v: usize) -> Vec<usize> {
        let mut seen = vec![false; self.n];
        let mut stack = vec![v];
        seen[v] = true;
        let mut out = Vec::new();
        while let Some(u) = stack.pop() {
            out.push(u);
            for x in self.neighbors(u) {
                if !seen[x] {
                    seen[x] = true;
                    stack.push(x);
                }
            }
        }
        out.sort_unstable();
        out
    }
    pub fn is_connected(&self) -> bool {
        self.n <= 1 || self.component_of(0).len() == self.n
    }
    pub fn components(&self) -> Vec<Vec<usize>> {
        let mut seen = vec![false; self.n];
        let mut out = Vec::new();
        for v in 0..self.n {
            if !seen[v] {
                let c = self.component_of(v);
                for &x in &c {
                    seen[x] = true;
                }
                out.push(c);
            }
        }
        out
    }

    pub fn disjoint_union(&self, other: &Graph) -> Graph {
        let mut g = Graph::empty(self.n + other.n);
        for (a, b) in self.edges() {
            g.add_edge(a, b);
        }
        for (a, b) in other.edges() {
            g.add_edge(a + self.n, b + self.n);
        }
        g
    }
    pub fn join(&self, other: &Graph) -> Graph {
        let mut g = self.disjoint_union(other);
        for a in 0..self.n {
            for b in 0..other.n {
                g.add_edge(a, self.n + b);
            }
        }
        g
    }
    /// `K1 ∨ D`; the apex is vertex 0 and vertex `i` of `D` becomes `i+1`.
    pub fn cone(&self) -> Graph {
        Graph::empty(1).join(self)
    }
    /// Add a pendant vertex `n` attached to `v`.
    pub fn add_leaf(&self, v: usize) -> Graph {
        let mut g = Graph::empty(self.n + 1);
        for (a, b) in self.edges() {
            g.add_edge(a, b);
        }
        g.add_edge(v, self.n);
        g
    }
    pub fn path(n: usize) -> Graph {
        Graph::from_edges(n, &(1..n).map(|i| (i - 1, i)).collect::<Vec<_>>()).unwrap()
    }
    pub fn cycle(n: usize) -> Graph {
        let mut e: Vec<_> = (1..n).map(|i| (i - 1, i)).collect();
        if n >= 3 {
            e.push((n - 1, 0));
        }
        Graph::from_edges(n, &e).unwrap()
    }
    pub fn complete(n: usize) -> Graph {
        let mut g = Graph::empty(n);
        for a in 0..n {
            for b in 0..a {
                g.add_edge(a, b);
            }
        }
        g
    }
    pub fn star(m: usize) -> Graph {
        Graph::from_edges(m + 1, &(1..=m).map(|i| (0, i)).collect::<Vec<_>>()).unwrap()
    }

    // ------------------------------------------------------------- graph6
    pub fn from_graph6(s: &str) -> Result<Graph> {
        let s = s.trim().strip_prefix(">>graph6<<").unwrap_or(s.trim());
        let b = s.as_bytes();
        ensure!(!b.is_empty(), "empty graph6 string");
        ensure!(
            b.iter().all(|x| (63..=126).contains(x)),
            "invalid graph6 alphabet"
        );
        let (n, mut p) = if b[0] == 126 {
            ensure!(b.len() >= 4 && b[1] != 126, "unsupported graph6 header");
            let n = (((b[1] - 63) as usize) << 12)
                | (((b[2] - 63) as usize) << 6)
                | (b[3] - 63) as usize;
            ensure!(n >= 63, "non-canonical 18-bit graph6 header");
            (n, 4)
        } else {
            ensure!((63..=126).contains(&b[0]), "invalid graph6 byte");
            ((b[0] - 63) as usize, 1)
        };
        let pairs = n
            .checked_mul(n.saturating_sub(1))
            .ok_or_else(|| anyhow::anyhow!("graph6 order overflow"))?
            / 2;
        ensure!(
            b.len() == p + pairs.div_ceil(6),
            "graph6 length does not match order"
        );
        if pairs % 6 != 0 {
            ensure!(
                (b[b.len() - 1] - 63) & ((1u8 << (6 - pairs % 6)) - 1) == 0,
                "nonzero graph6 padding"
            );
        }
        let mut g = Graph::empty(n);
        let (mut bit, mut x) = (6, 0u8);
        for j in 1..n {
            for i in 0..j {
                if bit == 6 {
                    ensure!(
                        p < b.len() && (63..=126).contains(&b[p]),
                        "truncated graph6 body"
                    );
                    x = b[p] - 63;
                    p += 1;
                    bit = 0;
                }
                if x >> (5 - bit) & 1 == 1 {
                    g.add_edge(i, j);
                }
                bit += 1;
            }
        }
        Ok(g)
    }

    pub fn to_graph6(&self) -> String {
        let n = self.n;
        let mut out = Vec::new();
        if n <= 62 {
            out.push(n as u8 + 63);
        } else {
            out.push(126);
            out.push((n >> 12) as u8 + 63);
            out.push(((n >> 6) & 63) as u8 + 63);
            out.push((n & 63) as u8 + 63);
        }
        let (mut x, mut bits) = (0u8, 0);
        for j in 1..n {
            for i in 0..j {
                x = (x << 1) | self.has_edge(i, j) as u8;
                bits += 1;
                if bits == 6 {
                    out.push(x + 63);
                    x = 0;
                    bits = 0;
                }
            }
        }
        if bits > 0 {
            out.push((x << (6 - bits)) + 63);
        }
        String::from_utf8(out).unwrap()
    }

    /// Upper-triangle adjacency as a comparable bit vector (graph6 order).
    pub fn code(&self) -> Vec<u64> {
        let total = self.n * self.n.saturating_sub(1) / 2;
        let mut c = vec![0u64; total.div_ceil(64).max(1)];
        let mut k = 0;
        for j in 1..self.n {
            for i in 0..j {
                if self.has_edge(i, j) {
                    c[k >> 6] |= 1 << (63 - (k & 63));
                }
                k += 1;
            }
        }
        c
    }
}

/// Iterate the set bits of a word slice in increasing order.
pub struct BitIter<'a> {
    words: &'a [u64],
    idx: usize,
    cur: u64,
}
impl<'a> BitIter<'a> {
    pub fn new(words: &'a [u64]) -> Self {
        BitIter {
            words,
            idx: 0,
            cur: words.first().copied().unwrap_or(0),
        }
    }
}
impl Iterator for BitIter<'_> {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        loop {
            if self.cur != 0 {
                let t = self.cur.trailing_zeros() as usize;
                self.cur &= self.cur - 1;
                return Some(self.idx * 64 + t);
            }
            self.idx += 1;
            if self.idx >= self.words.len() {
                return None;
            }
            self.cur = self.words[self.idx];
        }
    }
}

/// Validate that `p` is a permutation of `0..n`.
pub fn check_perm(p: &[u32], n: usize) -> Result<()> {
    if p.len() != n {
        bail!("permutation has degree {}, expected {n}", p.len());
    }
    let mut seen = vec![false; n];
    for &x in p {
        ensure!((x as usize) < n && !seen[x as usize], "not a permutation");
        seen[x as usize] = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn graph6_roundtrip_and_ops() {
        let g = Graph::cycle(5);
        assert_eq!(Graph::from_graph6(&g.to_graph6()).unwrap(), g);
        assert_eq!(g.complement(), Graph::cycle(5).relabel(&[0, 2, 4, 1, 3]));
        assert_eq!(Graph::complete(4).edge_count(), 6);
        assert!(Graph::path(4).is_connected());
        assert_eq!(Graph::empty(3).components().len(), 3);
        assert_eq!(Graph::path(3).cone().edge_count(), 5);
        let big = Graph::cycle(70);
        assert_eq!(Graph::from_graph6(&big.to_graph6()).unwrap(), big);
        assert_eq!(Graph::from_graph6("Bo").unwrap().n(), 3);
    }
}
