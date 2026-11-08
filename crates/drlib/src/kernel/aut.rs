//! Automorphism groups and canonical forms of (vertex-coloured) graphs.
//!
//! This replaces the nauty/GRAPE call of drlib with a self-contained
//! individualization–refinement search:
//!
//! * [`Partition`] is an ordered partition with Hopcroft-style *queue
//!   refinement* (splitter cells, counts of neighbours, smaller-half rule); the
//!   cell order, hence the colouring and the returned trace, depends only on
//!   isomorphism-invariant data.  After individualizing a vertex only the new
//!   singleton cell is queued, so a refinement costs `O(m log n)` rather than a
//!   full recolouring per round.
//! * The search tree is explored along a *first path*; at every level the other
//!   candidates are tried in post-order, pruned by the orbits of the
//!   automorphisms already found that fix the path prefix (one union-find per
//!   level) and by comparing refinement traces with the first path.
//! * The group order is the product of the level orbit sizes along the first
//!   path (exact, since the generators found at levels `>= d` generate the
//!   stabilizer of the first `d` path vertices), so no Schreier–Sims run is
//!   needed to report `|Aut|` or the orbits; every generator is verified
//!   against the graph before it is accepted.
//!
//! nauty remains usable externally for extreme sizes; this module needs no
//! external program.

use std::collections::VecDeque;

use super::graph::Graph;
use super::perm::{Perm, PermGroup};

#[inline]
fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100000001b3).rotate_left(23) ^ (x >> 7)
}

/// Adjacency in compressed-row form.
struct Adj {
    off: Vec<u32>,
    to: Vec<u32>,
}
impl Adj {
    fn new(g: &Graph) -> Adj {
        let mut off = Vec::with_capacity(g.n() + 1);
        let mut to = Vec::with_capacity(g.edge_count() * 2);
        off.push(0);
        for v in 0..g.n() {
            to.extend(g.neighbors(v).map(|u| u as u32));
            off.push(to.len() as u32);
        }
        Adj { off, to }
    }
    #[inline]
    fn nb(&self, v: usize) -> &[u32] {
        &self.to[self.off[v] as usize..self.off[v + 1] as usize]
    }
}

/// Scratch space shared by all refinements of one search.
struct Work {
    cnt: Vec<u32>,
    touched: Vec<u32>,
    inq: Vec<bool>,
    queue: VecDeque<u32>,
    members: Vec<u32>,
    outside: Vec<u32>,
    holes: Vec<usize>,
    frags: Vec<(usize, usize, u32)>,
}
impl Work {
    fn new(n: usize) -> Work {
        Work {
            cnt: vec![0; n],
            touched: Vec::with_capacity(n),
            inq: vec![false; n],
            queue: VecDeque::with_capacity(n),
            members: Vec::with_capacity(n),
            outside: Vec::with_capacity(n),
            holes: Vec::with_capacity(n),
            frags: Vec::with_capacity(n),
        }
    }
}

/// Ordered partition of `0..n`; a cell is identified by its start position.
#[derive(Clone)]
struct Partition {
    lab: Vec<u32>,
    pos: Vec<u32>,
    cid: Vec<u32>,
    len: Vec<u32>,
    ncells: usize,
}

impl Partition {
    fn uncoloured(n: usize) -> (Partition, Vec<u32>) {
        let lab: Vec<u32> = (0..n as u32).collect();
        let pos: Vec<u32> = (0..n as u32).collect();
        let cid = vec![0u32; n];
        let mut len = vec![0u32; n];
        if n > 0 {
            len[0] = n as u32;
        }
        let starts = if n > 0 { vec![0u32] } else { vec![] };
        let ncells = starts.len();
        (
            Partition {
                lab,
                pos,
                cid,
                len,
                ncells,
            },
            starts,
        )
    }

    fn from_colors(col: &[u32]) -> (Partition, Vec<u32>) {
        let n = col.len();
        if n == 0 || col.iter().all(|&c| c == col[0]) {
            return Self::uncoloured(n);
        }
        let mut lab: Vec<u32> = (0..n as u32).collect();
        lab.sort_unstable_by_key(|&v| (col[v as usize], v));
        let mut pos = vec![0u32; n];
        let mut cid = vec![0u32; n];
        let mut len = vec![0u32; n];
        let mut starts = Vec::new();
        let mut s = 0usize;
        for i in 0..n {
            pos[lab[i] as usize] = i as u32;
            if i == 0 || col[lab[i] as usize] != col[lab[i - 1] as usize] {
                s = i;
                starts.push(s as u32);
            }
            cid[lab[i] as usize] = s as u32;
            len[s] += 1;
        }
        let ncells = starts.len();
        (
            Partition {
                lab,
                pos,
                cid,
                len,
                ncells,
            },
            starts,
        )
    }

    fn is_discrete(&self) -> bool {
        self.ncells == self.lab.len()
    }

    /// Split `v` into its own cell placed first; returns the start of the singleton.
    fn individualize(&mut self, v: usize) -> u32 {
        let s = self.cid[v] as usize;
        let l = self.len[s] as usize;
        let p = self.pos[v] as usize;
        let u = self.lab[s];
        self.lab.swap(p, s);
        self.pos[u as usize] = p as u32;
        self.pos[v] = s as u32;
        self.len[s] = 1;
        self.len[s + 1] = (l - 1) as u32;
        for i in s + 1..s + l {
            self.cid[self.lab[i] as usize] = (s + 1) as u32;
        }
        self.ncells += 1;
        s as u32
    }

    /// First smallest non-singleton cell (members in vertex order).
    fn target_cell(&self) -> Option<Vec<usize>> {
        let n = self.lab.len();
        let mut best: Option<(usize, usize)> = None;
        let mut s = 0;
        while s < n {
            let l = self.len[s] as usize;
            if l > 1 && best.is_none_or(|(bl, _)| l < bl) {
                best = Some((l, s));
            }
            s += l;
        }
        let (l, s) = best?;
        let mut v: Vec<usize> = self.lab[s..s + l].iter().map(|&x| x as usize).collect();
        v.sort_unstable();
        Some(v)
    }

    /// Refine to the coarsest equitable partition using the splitters in `init`.
    fn refine(&mut self, adjs: &[Adj], init: &[u32], ws: &mut Work) -> u64 {
        ws.queue.clear();
        for &c in init {
            ws.inq[c as usize] = true;
            ws.queue.push_back(c);
        }
        let mut h = 0xcbf29ce484222325u64;
        while let Some(w) = ws.queue.pop_front() {
            ws.inq[w as usize] = false;
            if self.is_discrete() {
                continue;
            }
            let wl = self.len[w as usize] as usize;
            ws.members.clear();
            ws.members
                .extend_from_slice(&self.lab[w as usize..w as usize + wl]);
            h = mix(mix(h, w as u64), wl as u64);
            for (li, adj) in adjs.iter().enumerate() {
                h = mix(h, li as u64 + 1);
                ws.touched.clear();
                for i in 0..ws.members.len() {
                    let m = ws.members[i] as usize;
                    for &x in adj.nb(m) {
                        if ws.cnt[x as usize] == 0 {
                            ws.touched.push(x);
                        }
                        ws.cnt[x as usize] += 1;
                    }
                }
                let cid = &self.cid;
                let cnt = &ws.cnt;
                ws.touched
                    .sort_unstable_by_key(|&x| (cid[x as usize], cnt[x as usize], x));
                let mut i = 0;
                while i < ws.touched.len() {
                    let c = self.cid[ws.touched[i] as usize] as usize;
                    let mut j = i + 1;
                    while j < ws.touched.len() && self.cid[ws.touched[j] as usize] as usize == c {
                        j += 1;
                    }
                    let t = j - i;
                    let l = self.len[c] as usize;
                    let rs = c + l - t;
                    // move the touched vertices into the tail of the cell
                    ws.outside.clear();
                    for &v in &ws.touched[i..j] {
                        if (self.pos[v as usize] as usize) < rs {
                            ws.outside.push(v);
                        }
                    }
                    if !ws.outside.is_empty() {
                        ws.holes.clear();
                        for q in rs..c + l {
                            if ws.cnt[self.lab[q] as usize] == 0 {
                                ws.holes.push(q);
                            }
                        }
                        for (&a, &q) in ws.outside.iter().zip(ws.holes.iter()) {
                            let pa = self.pos[a as usize] as usize;
                            let u = self.lab[q];
                            self.lab.swap(pa, q);
                            self.pos[u as usize] = pa as u32;
                            self.pos[a as usize] = q as u32;
                        }
                    }
                    for (idx, &v) in ws.touched[i..j].iter().enumerate() {
                        self.lab[rs + idx] = v;
                        self.pos[v as usize] = (rs + idx) as u32;
                    }
                    // fragments (start, size, count)
                    ws.frags.clear();
                    if rs > c {
                        ws.frags.push((c, rs - c, 0));
                    }
                    let mut a = i;
                    while a < j {
                        let ca = ws.cnt[ws.touched[a] as usize];
                        let mut b = a + 1;
                        while b < j && ws.cnt[ws.touched[b] as usize] == ca {
                            b += 1;
                        }
                        ws.frags.push((rs + (a - i), b - a, ca));
                        a = b;
                    }
                    if ws.frags.len() > 1 {
                        for (k, &(st, sz, ct)) in ws.frags.iter().enumerate() {
                            h = mix(mix(mix(h, st as u64), sz as u64), ct as u64 + 1);
                            self.len[st] = sz as u32;
                            if k > 0 {
                                for q in st..st + sz {
                                    self.cid[self.lab[q] as usize] = st as u32;
                                }
                            }
                        }
                        self.ncells += ws.frags.len() - 1;
                        if ws.inq[c] {
                            for &(st, _, _) in ws.frags.iter().skip(1) {
                                ws.inq[st] = true;
                                ws.queue.push_back(st as u32);
                            }
                        } else {
                            let mut big = 0;
                            for (k, f) in ws.frags.iter().enumerate() {
                                if f.1 > ws.frags[big].1 {
                                    big = k;
                                }
                            }
                            for (k, &(st, _, _)) in ws.frags.iter().enumerate() {
                                if k != big {
                                    ws.inq[st] = true;
                                    ws.queue.push_back(st as u32);
                                }
                            }
                        }
                    }
                    i = j;
                }
                for &x in &ws.touched {
                    ws.cnt[x as usize] = 0;
                }
            }
        }
        mix(h, self.ncells as u64)
    }
}

fn is_automorphism(layers: &[Graph], init: &[u32], p: &[u32]) -> bool {
    let n = layers[0].n();
    for v in 0..n {
        if init[p[v] as usize] != init[v] {
            return false;
        }
    }
    layers.iter().all(|g| {
        (0..n).all(|v| g.degree(p[v] as usize) == g.degree(v))
            && (0..n).all(|a| {
                let pa = p[a] as usize;
                g.neighbors(a)
                    .all(|b| b <= a || g.has_edge(pa, p[b] as usize))
            })
    })
}

/// Union-find with class sizes.
#[derive(Clone)]
struct Uf {
    p: Vec<u32>,
    sz: Vec<u32>,
}
impl Uf {
    fn new(n: usize) -> Uf {
        Uf {
            p: (0..n as u32).collect(),
            sz: vec![1; n],
        }
    }
    fn find(&mut self, mut x: usize) -> usize {
        while self.p[x] as usize != x {
            self.p[x] = self.p[self.p[x] as usize];
            x = self.p[x] as usize;
        }
        x
    }
    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            let (big, small) = if self.sz[ra] >= self.sz[rb] {
                (ra, rb)
            } else {
                (rb, ra)
            };
            self.p[small] = big as u32;
            self.sz[big] += self.sz[small];
        }
    }
}

struct Search<'a> {
    layers: &'a [Graph],
    adj: Vec<Adj>,
    ws: Work,
    init: Vec<u32>,
    gens: Vec<Perm>,
    path: Vec<usize>,
    traces: Vec<u64>,
    /// `uf[d]`: orbits of the generators fixing `path[..d]` pointwise.
    uf: Vec<Uf>,
    first_leaf: Vec<u32>,
    order: u128,
}

impl Search<'_> {
    fn add_generator(&mut self, p: Perm, level: usize) {
        for d in 0..=level.min(self.uf.len() - 1) {
            for (x, &y) in p.iter().enumerate() {
                if x != y as usize {
                    self.uf[d].union(x, y as usize);
                }
            }
        }
        self.gens.push(p);
    }

    fn first_path(&mut self, part: Partition, depth: usize) {
        let Some(cell) = part.target_cell() else {
            self.first_leaf = part.cid.clone();
            return;
        };
        let n = self.layers[0].n();
        let v0 = cell[0];
        self.path.push(v0);
        self.uf.push(Uf::new(n));
        let mut child = part.clone();
        let s = child.individualize(v0);
        let t = child.refine(&self.adj, &[s], &mut self.ws);
        self.traces.push(t);
        self.first_path(child, depth + 1);
        let mut tried = vec![v0];
        for &w in &cell[1..] {
            let skip = tried.iter().any(|&x| {
                let (a, b) = (self.uf[depth].find(x), self.uf[depth].find(w));
                a == b
            });
            if skip {
                continue;
            }
            tried.push(w);
            let mut c = part.clone();
            let s = c.individualize(w);
            let t = c.refine(&self.adj, &[s], &mut self.ws);
            if t != self.traces[depth] {
                continue;
            }
            if let Some(p) = self.find_equivalent(c, depth + 1) {
                self.add_generator(p, depth);
            }
        }
        let r = self.uf[depth].find(v0);
        self.order = self.order.saturating_mul(self.uf[depth].sz[r] as u128);
    }

    /// Look below a non-first-path node for a leaf giving an automorphism.
    fn find_equivalent(&mut self, part: Partition, depth: usize) -> Option<Perm> {
        let Some(cell) = part.target_cell() else {
            if depth != self.traces.len() {
                return None;
            }
            let n = self.layers[0].n();
            let mut inv_leaf = vec![0u32; n];
            for (v, &r) in part.cid.iter().enumerate() {
                inv_leaf[r as usize] = v as u32;
            }
            let p: Perm = (0..n)
                .map(|v| inv_leaf[self.first_leaf[v] as usize])
                .collect();
            return is_automorphism(self.layers, &self.init, &p).then_some(p);
        };
        if depth >= self.traces.len() {
            return None;
        }
        for &w in &cell {
            let mut c = part.clone();
            let s = c.individualize(w);
            let t = c.refine(&self.adj, &[s], &mut self.ws);
            if t != self.traces[depth] {
                continue;
            }
            if let Some(p) = self.find_equivalent(c, depth + 1) {
                return Some(p);
            }
        }
        None
    }
}

fn root_partition(init: &[u32], adj: &[Adj], ws: &mut Work) -> (Partition, u64) {
    let (mut part, starts) = Partition::from_colors(init);
    let t = part.refine(adj, &starts, ws);
    (part, t)
}

fn symmetric_group_gens(n: usize) -> (Vec<Perm>, u128) {
    let order = (1..=n as u128).fold(1u128, |a, b| a.saturating_mul(b));
    if n <= 1 {
        return (vec![], 1);
    }
    let mut swap: Perm = (0..n as u32).collect();
    swap.swap(0, 1);
    if n == 2 {
        return (vec![swap], 2);
    }
    let mut cycle: Perm = (1..n as u32).collect();
    cycle.push(0);
    (vec![swap, cycle], order)
}

/// Automorphism group of `g` preserving the vertex colouring `colors` (if any).
pub fn automorphism_group(g: &Graph, colors: Option<&[u32]>) -> PermGroup {
    let n = g.n();
    if n <= 1 {
        return PermGroup::trivial(n);
    }
    if colors.is_none_or(|c| c.iter().all(|&x| x == c[0])) {
        let m = g.edge_count();
        if m == 0 || m == n * (n - 1) / 2 {
            let (gens, order) = symmetric_group_gens(n);
            return PermGroup::with_known_order(n, gens, order);
        }
    }
    automorphism_group_layers(std::slice::from_ref(g), colors)
}

/// Automorphism group of an edge-coloured graph given as colour classes
/// `layers` (simple graphs on the same vertex set): the permutations that
/// preserve every layer (and the vertex colouring `colors`, if any).
pub fn automorphism_group_layers(layers: &[Graph], colors: Option<&[u32]>) -> PermGroup {
    let n = layers.first().map_or(0, |g| g.n());
    if n <= 1 {
        return PermGroup::trivial(n);
    }
    let init: Vec<u32> = colors.map(|c| c.to_vec()).unwrap_or_else(|| vec![0; n]);
    let adj: Vec<Adj> = layers.iter().map(Adj::new).collect();
    let mut ws = Work::new(n);
    let (part, _) = root_partition(&init, &adj, &mut ws);
    let mut s = Search {
        layers,
        adj,
        ws,
        init,
        gens: vec![],
        path: vec![],
        traces: vec![],
        uf: vec![],
        first_leaf: vec![],
        order: 1,
    };
    s.first_path(part, 0);
    let order = s.order;
    PermGroup::with_known_order(n, s.gens, order)
}

/// Canonical code and labelling `(code, labeling)` of an uncoloured graph `g`,
/// avoiding constructing the relabelled [`Graph`] until needed.
pub fn canonical_code(g: &Graph) -> (Vec<u64>, Perm) {
    let n = g.n();
    if n == 0 {
        return (vec![0], vec![]);
    }
    let m = g.edge_count();
    if m == 0 {
        let total = n * n.saturating_sub(1) / 2;
        return (
            vec![0u64; total.div_ceil(64).max(1)],
            (0..n as u32).collect(),
        );
    }
    if m == n * (n - 1) / 2 {
        return (g.code(), (0..n as u32).collect());
    }
    let init = vec![0u32; n];
    let adj = vec![Adj::new(g)];
    let mut ws = Work::new(n);
    let (part, t0) = root_partition(&init, &adj, &mut ws);
    if part.is_discrete() {
        let lab = part.cid;
        return (g.relabel_code(&lab), lab);
    }
    let layers = std::slice::from_ref(g);
    let mut s = Search {
        layers,
        adj,
        ws,
        init,
        gens: vec![],
        path: vec![],
        traces: vec![],
        uf: vec![],
        first_leaf: vec![],
        order: 1,
    };
    s.first_path(part.clone(), 0);
    let mut cs = Canon {
        g,
        adj: s.adj,
        ws: s.ws,
        gens: s.gens,
        prefix: Vec::new(),
        traces: vec![t0],
        best: None,
    };
    cs.dfs(part);
    let (_, code, lab) = cs.best.unwrap();
    (code, lab)
}

/// Canonical form: `(canonical graph, labeling)` where `labeling[v]` is the
/// new name of `v`.  Isomorphic graphs (with equal colourings) give equal forms.
pub fn canonical_form(g: &Graph, colors: Option<&[u32]>) -> (Graph, Perm) {
    if colors.is_none() {
        let (_, lab) = canonical_code(g);
        return (g.relabel(&lab), lab);
    }
    let n = g.n();
    if n == 0 {
        return (g.clone(), vec![]);
    }
    let init: Vec<u32> = colors.map(|c| c.to_vec()).unwrap_or_else(|| vec![0; n]);
    let adj = vec![Adj::new(g)];
    let mut ws = Work::new(n);
    let (part, t0) = root_partition(&init, &adj, &mut ws);
    if part.is_discrete() {
        let lab = part.cid;
        return (g.relabel(&lab), lab);
    }
    let layers = std::slice::from_ref(g);
    let mut s = Search {
        layers,
        adj,
        ws,
        init,
        gens: vec![],
        path: vec![],
        traces: vec![],
        uf: vec![],
        first_leaf: vec![],
        order: 1,
    };
    s.first_path(part.clone(), 0);
    let mut cs = Canon {
        g,
        adj: s.adj,
        ws: s.ws,
        gens: s.gens,
        prefix: Vec::new(),
        traces: vec![t0],
        best: None,
    };
    cs.dfs(part);
    let (_, _, lab) = cs.best.unwrap();
    (g.relabel(&lab), lab)
}

/// [`canonical_form`] when the (colour-preserving) automorphism group is already known.
///
/// The canonical leaf minimises (sequence of refinement traces, adjacency
/// code) over the individualisation-refinement tree.  Traces are
/// label-invariant, so a branch whose trace prefix exceeds the best one is
/// pruned; branches equivalent under the pointwise stabiliser of the prefix
/// in `aut` give the same leaves and only one per orbit is explored.  The
/// stabiliser is passed down the tree (one Schreier-Sims step per node).
pub fn canonical_form_with_aut(
    g: &Graph,
    colors: Option<&[u32]>,
    aut: &PermGroup,
) -> (Graph, Perm) {
    let n = g.n();
    if n == 0 {
        return (g.clone(), vec![]);
    }
    let init: Vec<u32> = colors.map(|c| c.to_vec()).unwrap_or_else(|| vec![0; n]);
    let adj = vec![Adj::new(g)];
    let mut ws = Work::new(n);
    let (part, t0) = root_partition(&init, &adj, &mut ws);
    if part.is_discrete() {
        let lab = part.cid;
        return (g.relabel(&lab), lab);
    }
    let mut cs = Canon {
        g,
        adj,
        ws,
        gens: aut.generators().to_vec(),
        prefix: Vec::new(),
        traces: vec![t0],
        best: None,
    };
    cs.dfs(part);
    let (_, _, lab) = cs.best.unwrap();
    (g.relabel(&lab), lab)
}

/// Canonical-labelling search (see [`canonical_form_with_aut`]).
struct Canon<'a> {
    g: &'a Graph,
    adj: Vec<Adj>,
    ws: Work,
    /// Known automorphisms: the generators of `aut`, plus those found between equivalent leaves.
    gens: Vec<Perm>,
    prefix: Vec<usize>,
    traces: Vec<u64>,
    /// Best leaf: (traces, adjacency code, labelling vertex -> position).
    best: Option<(Vec<u64>, Vec<u64>, Perm)>,
}

impl Canon<'_> {
    fn worse_than_best(&self) -> bool {
        self.best.as_ref().is_some_and(|(bt, _, _)| {
            let d = self.traces.len().min(bt.len());
            self.traces[..d] > bt[..d]
        })
    }

    /// Orbit ids of the known automorphisms that fix the prefix pointwise
    /// (a subgroup of the pointwise stabiliser: exact on the first path,
    /// where the generators of an individualisation-refinement search form a
    /// strong generating set; finer but still sound elsewhere).
    fn orbit_ids(&self) -> Option<Vec<usize>> {
        if self.gens.is_empty() {
            return None;
        }
        let n = self.g.n();
        let mut uf: Vec<usize> = (0..n).collect();
        let mut any = false;
        fn find(uf: &mut [usize], mut a: usize) -> usize {
            while uf[a] != a {
                uf[a] = uf[uf[a]];
                a = uf[a];
            }
            a
        }
        for p in self
            .gens
            .iter()
            .filter(|p| self.prefix.iter().all(|&x| p[x] as usize == x))
        {
            any = true;
            for (a, &b) in p.iter().enumerate() {
                let (ra, rb) = (find(&mut uf, a), find(&mut uf, b as usize));
                if ra != rb {
                    uf[ra.max(rb)] = ra.min(rb);
                }
            }
        }
        if !any {
            return None;
        }
        for a in 0..n {
            find(&mut uf, a);
        }
        Some(uf)
    }

    fn dfs(&mut self, part: Partition) {
        let Some(cell) = part.target_cell() else {
            let lab: Perm = part.cid;
            let code = self.g.relabel_code(&lab);
            match self.best.as_ref() {
                Some((bt, bc, blab)) if *bt == self.traces && *bc == code => {
                    // equal certificates: blab^-1 . lab is an automorphism
                    let mut binv = vec![0u32; lab.len()];
                    for (v, &pos) in blab.iter().enumerate() {
                        binv[pos as usize] = v as u32;
                    }
                    let a: Perm = lab.iter().map(|&pos| binv[pos as usize]).collect();
                    if a.iter().enumerate().any(|(v, &x)| x as usize != v) {
                        self.gens.push(a);
                    }
                }
                Some((bt, bc, _)) if (&bt[..], bc) <= (&self.traces[..], &code) => {}
                _ => self.best = Some((self.traces.clone(), code, lab)),
            }
            return;
        };
        let mut done: Vec<usize> = Vec::with_capacity(cell.len());
        let mut known = self.gens.len();
        let mut orbit_of = self.orbit_ids();
        for &w in &cell {
            if known != self.gens.len() {
                // automorphisms found below: coarser orbits for the remaining siblings
                known = self.gens.len();
                orbit_of = self.orbit_ids();
            }
            if let Some(ref orb) = orbit_of {
                if done.iter().any(|&o| orb[o] == orb[w]) {
                    continue;
                }
                done.push(w);
            }
            let mut c = part.clone();
            let s = c.individualize(w);
            let t = c.refine(&self.adj, &[s], &mut self.ws);
            self.traces.push(t);
            if !self.worse_than_best() {
                self.prefix.push(w);
                self.dfs(c);
                self.prefix.pop();
            }
            self.traces.pop();
        }
    }
}

/// Isomorphism test through canonical forms.
pub fn isomorphic(a: &Graph, b: &Graph) -> bool {
    a.n() == b.n()
        && a.edge_count() == b.edge_count()
        && canonical_form(a, None).0 == canonical_form(b, None).0
}

/// Verify (for tests and audits) that every generator is an automorphism.
pub fn verify_group(g: &Graph, grp: &PermGroup) -> bool {
    let zero = vec![0u32; g.n()];
    grp.generators()
        .iter()
        .all(|p| is_automorphism(std::slice::from_ref(g), &zero, p))
}

#[cfg(test)]
mod tests {
    #[test]
    fn edge_coloured_complete_graphs() {
        use super::*;
        // K4 with a perfect matching coloured differently: automorphism group is D4 (order 8)
        let matching = Graph::from_edges(4, &[(0, 1), (2, 3)]).unwrap();
        let rest = Graph::from_edges(4, &[(0, 2), (0, 3), (1, 2), (1, 3)]).unwrap();
        assert_eq!(
            automorphism_group_layers(&[matching.clone(), rest.clone()], None).order(),
            8
        );
        // a single layer equals the plain automorphism group
        assert_eq!(
            automorphism_group_layers(&[Graph::cycle(5)], None).order(),
            10
        );
        // C6 split into two perfect matchings (alternate edges) plus the rest: dihedral stabiliser of the colouring
        let m1 = Graph::from_edges(6, &[(0, 1), (2, 3), (4, 5)]).unwrap();
        let m2 = Graph::from_edges(6, &[(1, 2), (3, 4), (5, 0)]).unwrap();
        let other = Graph::cycle(6).complement();
        assert_eq!(automorphism_group_layers(&[m1, m2, other], None).order(), 6);
    }

    use super::*;

    fn petersen() -> Graph {
        let mut e = Vec::new();
        for i in 0..5 {
            e.push((i, (i + 1) % 5));
            e.push((i, i + 5));
            e.push((i + 5, (i + 2) % 5 + 5));
        }
        Graph::from_edges(10, &e).unwrap()
    }

    #[test]
    fn known_group_orders() {
        assert_eq!(automorphism_group(&Graph::cycle(7), None).order(), 14);
        assert_eq!(automorphism_group(&Graph::complete(6), None).order(), 720);
        assert_eq!(automorphism_group(&Graph::path(5), None).order(), 2);
        assert_eq!(automorphism_group(&Graph::star(5), None).order(), 120);
        assert_eq!(automorphism_group(&petersen(), None).order(), 120);
        assert_eq!(
            automorphism_group(
                &Graph::complete(3).disjoint_union(&Graph::complete(3)),
                None
            )
            .order(),
            72
        );
        let k33 = Graph::from_edges(
            6,
            &[
                (0, 3),
                (0, 4),
                (0, 5),
                (1, 3),
                (1, 4),
                (1, 5),
                (2, 3),
                (2, 4),
                (2, 5),
            ],
        )
        .unwrap();
        assert_eq!(automorphism_group(&k33, None).order(), 72);
        let cube = Graph::from_edges(
            8,
            &(0..8usize)
                .flat_map(|v| {
                    (0..3).filter_map(move |b| (v < (v ^ (1 << b))).then_some((v, v ^ (1 << b))))
                })
                .collect::<Vec<_>>(),
        )
        .unwrap();
        assert_eq!(automorphism_group(&cube, None).order(), 48);
        assert!(verify_group(
            &petersen(),
            &automorphism_group(&petersen(), None)
        ));
    }

    #[test]
    fn order_from_search_matches_schreier_sims() {
        // the product-of-orbits order must equal the Schreier–Sims order of the same generators
        for g in [
            petersen(),
            Graph::cycle(9),
            Graph::complete(5).cone(),
            Graph::star(4).disjoint_union(&Graph::path(3)),
        ] {
            let a = automorphism_group(&g, None);
            let b = PermGroup::new(g.n(), a.generators().to_vec());
            assert_eq!(a.order(), b.order());
        }
    }

    #[test]
    fn canonical_forms_agree_on_relabelings() {
        let g = petersen();
        let p: Perm = vec![3, 7, 1, 9, 0, 5, 2, 8, 4, 6];
        assert_eq!(
            canonical_form(&g, None).0,
            canonical_form(&g.relabel(&p), None).0
        );
        assert!(!isomorphic(
            &Graph::cycle(6),
            &Graph::complete(3).disjoint_union(&Graph::complete(3))
        ));
        assert!(isomorphic(
            &Graph::cycle(6),
            &Graph::cycle(6).relabel(&[2, 4, 0, 5, 1, 3])
        ));
    }

    #[test]
    fn coloured_automorphisms() {
        let g = Graph::path(4);
        assert_eq!(automorphism_group(&g, Some(&[1, 0, 0, 0])).order(), 1);
        assert_eq!(automorphism_group(&g, Some(&[1, 0, 0, 1])).order(), 2);
    }

    #[test]
    fn exhaustive_small_graphs_against_brute_force() {
        // every graph on <= 6 vertices: |Aut| equals the brute-force count
        fn brute(g: &Graph) -> u128 {
            let n = g.n();
            let mut perm: Vec<u32> = (0..n as u32).collect();
            let mut count = 0u128;
            fn rec(g: &Graph, i: usize, perm: &mut Vec<u32>, count: &mut u128) {
                let n = g.n();
                if i == n {
                    *count += 1;
                    return;
                }
                for j in i..n {
                    perm.swap(i, j);
                    if (0..i)
                        .all(|a| g.has_edge(a, i) == g.has_edge(perm[a] as usize, perm[i] as usize))
                    {
                        rec(g, i + 1, perm, count);
                    }
                    perm.swap(i, j);
                }
            }
            rec(g, 0, &mut perm, &mut count);
            count
        }
        for n in 1..=6usize {
            let pairs: Vec<(usize, usize)> =
                (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
            for mask in 0u32..(1 << pairs.len()) {
                let mut g = Graph::empty(n);
                for (k, &(a, b)) in pairs.iter().enumerate() {
                    if mask >> k & 1 == 1 {
                        g.add_edge(a, b);
                    }
                }
                let a = automorphism_group(&g, None);
                assert_eq!(a.order(), brute(&g), "n={n} mask={mask}");
                assert!(verify_group(&g, &a));
            }
        }
    }

    /// The canonical form is a complete invariant: 156 classes on 6 vertices,
    /// and random relabellings of symmetric graphs (with and without vertex
    /// colours) give the same code.
    #[test]
    fn canonical_form_is_a_complete_invariant() {
        let n = 6;
        let pairs: Vec<(usize, usize)> = (0..n).flat_map(|b| (0..b).map(move |a| (a, b))).collect();
        let mut classes = std::collections::HashSet::new();
        for m in 0u64..(1 << pairs.len()) {
            let e: Vec<(usize, usize)> = pairs
                .iter()
                .enumerate()
                .filter(|(i, _)| m >> i & 1 == 1)
                .map(|(_, &p)| p)
                .collect();
            classes.insert(
                canonical_form(&Graph::from_edges(n, &e).unwrap(), None)
                    .0
                    .code(),
            );
        }
        assert_eq!(classes.len(), 156);
        let mut seed = 0x1234_5678_9abc_def1u64;
        let mut rnd = |k: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % k as u64) as usize
        };
        let mut graphs = vec![
            petersen(),
            Graph::complete(9),
            Graph::cycle(12),
            Graph::cycle(5).disjoint_union(&Graph::cycle(5)),
            Graph::cycle(6).join(&Graph::empty(3)),
        ];
        graphs.push(petersen().complement());
        for g in graphs {
            let gn = g.n();
            let colors: Vec<u32> = (0..gn).map(|v| (v % 2) as u32).collect();
            let (c0, _) = canonical_form(&g, None);
            let (k0, _) = canonical_form(&g, Some(&colors));
            for _ in 0..20 {
                let mut p: Vec<u32> = (0..gn as u32).collect();
                for i in (1..gn).rev() {
                    p.swap(i, rnd(i + 1));
                }
                let h = g.relabel(&p);
                assert_eq!(canonical_form(&h, None).0.code(), c0.code());
                let mut hc = vec![0u32; gn];
                for v in 0..gn {
                    hc[p[v] as usize] = colors[v];
                }
                assert_eq!(canonical_form(&h, Some(&hc)).0.code(), k0.code());
            }
        }
    }
}
