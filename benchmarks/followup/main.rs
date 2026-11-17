//! Follow-up round (0.6.6): the harness of `benchmarks/sgs` (0.6.5), whose
//! cases and modes keep their meaning, plus the case `thr1000-p4` (a long
//! base) and coloured digraphs: the family `digraph` with the modes
//! `digraph-generic` (`ColoredDigraph::analyze`, every tree) and
//! `digraph-structural` (`ColoredDigraph::analyze_structural`, only with the
//! `digraph-api` feature). With that feature, `--digraph-codes` prints the
//! structural code, group order and depth fallbacks of every digraph case
//! and of 60 random nested substitutions, each checked under two
//! relabellings, so two trees can be compared byte for byte. The 0.6.5 description follows.
//!
//! Direct strong-generating-set chains and peeled threshold chains (0.6.5),
//! measured on workloads identical for every source tree. This is the
//! harness of `benchmarks/structure` (0.6.4) with three additions, so its
//! cases and modes keep their meaning:
//!
//! * the `threshold` and `shell` families: nested isolated / dominating
//!   vertices (threshold graphs), alone and around other structure;
//! * the modes `chain-structural` and `chain-generic`, which time only
//!   `PermutationGroup::with_base_and_exact_order` on the base, generators
//!   and order that the tree's own `analyze_structural` / `analyze` returned
//!   (computed once, outside the timing);
//! * the mode `member`, 256 membership tests on the finished structural
//!   group (elements and non-elements), to show the retained transversal
//!   layout keeps membership cost.
//!
//! Both measured trees have `analyze_structural`, so every build uses
//! `new-api`. The default build only uses APIs shared with earlier snapshots.
use caylex::{ColoredDigraph, Graph, Permutation, PermutationGroup, SearchConfig};
use std::hint::black_box;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

type Edges = Vec<(u32, u32)>;
#[derive(Clone)]
struct G {
    n: usize,
    edges: Edges,
    colors: Vec<u32>,
}
impl G {
    fn new(n: usize, edges: Edges) -> Self {
        Self {
            n,
            edges,
            colors: vec![0; n],
        }
    }
    /// Relabel by a seeded shuffle so that no family is favoured by its input order.
    fn shuffled(&self, seed: u64) -> Self {
        let mut rng = Rng(seed);
        let mut map: Vec<u32> = (0..self.n as u32).collect();
        for i in (1..self.n).rev() {
            map.swap(i, rng.below(i + 1));
        }
        let mut colors = vec![0; self.n];
        for v in 0..self.n {
            colors[map[v] as usize] = self.colors[v];
        }
        Self {
            n: self.n,
            edges: self
                .edges
                .iter()
                .map(|&(a, b)| (map[a as usize], map[b as usize]))
                .collect(),
            colors,
        }
    }
    fn complement(&self) -> Self {
        let mut adjacent = vec![false; self.n * self.n];
        for &(a, b) in &self.edges {
            adjacent[a as usize * self.n + b as usize] = true;
            adjacent[b as usize * self.n + a as usize] = true;
        }
        let mut edges = vec![];
        for a in 0..self.n {
            for b in a + 1..self.n {
                if !adjacent[a * self.n + b] {
                    edges.push((a as u32, b as u32));
                }
            }
        }
        Self {
            n: self.n,
            edges,
            colors: self.colors.clone(),
        }
    }
}
fn union(parts: &[G]) -> G {
    let mut n = 0;
    let mut edges = vec![];
    let mut colors = vec![];
    for part in parts {
        edges.extend(
            part.edges
                .iter()
                .map(|&(a, b)| (a + n as u32, b + n as u32)),
        );
        colors.extend_from_slice(&part.colors);
        n += part.n;
    }
    G { n, edges, colors }
}
fn copies(part: &G, k: usize) -> G {
    union(&vec![part.clone(); k])
}
fn cycle(n: u32) -> G {
    G::new(n as usize, (0..n).map(|v| (v, (v + 1) % n)).collect())
}
fn path(n: u32) -> G {
    G::new(n as usize, (0..n - 1).map(|v| (v, v + 1)).collect())
}
fn complete(n: u32) -> G {
    G::new(
        n as usize,
        (0..n)
            .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
            .collect(),
    )
}
fn petersen() -> G {
    let mut edges = vec![];
    for i in 0..5 {
        edges.push((i, (i + 1) % 5));
        edges.push((i, i + 5));
        edges.push((i + 5, (i + 2) % 5 + 5));
    }
    G::new(10, edges)
}
fn hypercube(d: u32) -> G {
    let n = 1u32 << d;
    let mut edges = vec![];
    for v in 0..n {
        for b in 0..d {
            if v & (1 << b) == 0 {
                edges.push((v, v | (1 << b)));
            }
        }
    }
    G::new(n as usize, edges)
}
fn grid(w: u32, h: u32, torus: bool) -> G {
    let mut edges = vec![];
    for y in 0..h {
        for x in 0..w {
            let v = y * w + x;
            if x + 1 < w {
                edges.push((v, v + 1));
            } else if torus && w > 2 {
                edges.push((v, y * w));
            }
            if y + 1 < h {
                edges.push((v, v + w));
            } else if torus && h > 2 {
                edges.push((v, x));
            }
        }
    }
    G::new((w * h) as usize, edges)
}
fn prism(n: u32) -> G {
    let mut edges = vec![];
    for i in 0..n {
        edges.push((i, (i + 1) % n));
        edges.push((i + n, (i + 1) % n + n));
        edges.push((i, i + n));
    }
    G::new(2 * n as usize, edges)
}
fn complete_bipartite(a: u32, b: u32) -> G {
    G::new(
        (a + b) as usize,
        (0..a)
            .flat_map(|x| (a..a + b).map(move |y| (x, y)))
            .collect(),
    )
}
fn paley(q: u32) -> G {
    let squares: Vec<bool> = {
        let mut s = vec![false; q as usize];
        for x in 1..q {
            s[(x * x % q) as usize] = true;
        }
        s
    };
    let mut edges = vec![];
    for a in 0..q {
        for b in a + 1..q {
            if squares[(b - a) as usize] {
                edges.push((a, b));
            }
        }
    }
    G::new(q as usize, edges)
}
/// Replace every vertex by `m` independent (or, if `clique`, adjacent) twins.
fn blowup(base: &G, m: u32, clique: bool) -> G {
    let mut edges = vec![];
    for &(a, b) in &base.edges {
        for i in 0..m {
            for j in 0..m {
                edges.push((a * m + i, b * m + j));
            }
        }
    }
    if clique {
        for v in 0..base.n as u32 {
            for i in 0..m {
                for j in i + 1..m {
                    edges.push((v * m + i, v * m + j));
                }
            }
        }
    }
    G::new(base.n * m as usize, edges)
}
/// Attach `leaves` pendant vertices to every vertex.
fn pendant(base: &G, leaves: u32) -> G {
    let mut edges = base.edges.clone();
    let mut next = base.n as u32;
    for v in 0..base.n as u32 {
        for _ in 0..leaves {
            edges.push((v, next));
            next += 1;
        }
    }
    G::new(next as usize, edges)
}
fn random_gnp(n: u32, percent: u64, seed: u64) -> G {
    let mut rng = Rng(seed);
    let mut edges = vec![];
    for a in 0..n {
        for b in a + 1..n {
            if rng.next() % 100 < percent {
                edges.push((a, b));
            }
        }
    }
    G::new(n as usize, edges)
}
fn random_regular(n: u32, d: u32, seed: u64) -> G {
    let mut rng = Rng(seed);
    loop {
        let mut stubs: Vec<u32> = (0..n)
            .flat_map(|v| std::iter::repeat_n(v, d as usize))
            .collect();
        for i in (1..stubs.len()).rev() {
            stubs.swap(i, rng.below(i + 1));
        }
        let mut edges: Edges = stubs
            .chunks(2)
            .map(|c| (c[0].min(c[1]), c[0].max(c[1])))
            .collect();
        edges.sort_unstable();
        if edges.iter().all(|&(a, b)| a != b) && edges.windows(2).all(|w| w[0] != w[1]) {
            return G::new(n as usize, edges);
        }
    }
}
fn random_tree(n: u32, seed: u64) -> G {
    let mut rng = Rng(seed);
    G::new(
        n as usize,
        (1..n).map(|v| (rng.below(v as usize) as u32, v)).collect(),
    )
}
fn binary_tree(depth: u32) -> G {
    let n = (1u32 << (depth + 1)) - 1;
    G::new(n as usize, (1..n).map(|v| ((v - 1) / 2, v)).collect())
}
/// Random cograph from a random cotree: repeatedly join or unite two parts.
fn random_cograph(n: u32, seed: u64) -> G {
    let mut rng = Rng(seed);
    let mut parts: Vec<Vec<u32>> = (0..n).map(|v| vec![v]).collect();
    let mut edges = vec![];
    while parts.len() > 1 {
        let a = parts.swap_remove(rng.below(parts.len()));
        let b = parts.swap_remove(rng.below(parts.len()));
        if rng.next() & 1 == 1 {
            for &x in &a {
                for &y in &b {
                    edges.push((x.min(y), x.max(y)));
                }
            }
        }
        let mut merged = a;
        merged.extend(b);
        parts.push(merged);
    }
    G::new(n as usize, edges)
}

/// Vertex v is dominating (adjacent to all earlier vertices) when
/// `v % period == 0`, isolated when added otherwise: a threshold graph whose
/// cotree is a path of length about `n`.
fn threshold(n: usize, period: usize) -> G {
    let mut edges = vec![];
    for v in 1..n as u32 {
        if (v as usize).is_multiple_of(period) {
            edges.extend((0..v).map(|w| (w, v)));
        }
    }
    G::new(n, edges)
}
/// Substitute `modules[i]` for vertex `i` of `quotient` (0.6.6 cases).
fn substitute(quotient: &G, modules: &[G]) -> G {
    let mut start = vec![0u32];
    for m in modules {
        start.push(start.last().unwrap() + m.n as u32);
    }
    let mut edges = vec![];
    for (i, m) in modules.iter().enumerate() {
        edges.extend(m.edges.iter().map(|&(a, b)| (a + start[i], b + start[i])));
    }
    for &(a, b) in &quotient.edges {
        for x in start[a as usize]..start[a as usize + 1] {
            for y in start[b as usize]..start[b as usize + 1] {
                edges.push((x, y));
            }
        }
    }
    G::new(*start.last().unwrap() as usize, edges)
}
/// `core` inside `layers` alternating single isolated / dominating vertices.
fn shell(core: &G, layers: usize) -> G {
    let mut graph = core.clone();
    for layer in 0..layers {
        let v = graph.n as u32;
        if layer % 2 == 1 {
            graph.edges.extend((0..v).map(|w| (w, v)));
        }
        graph.colors.push(0);
        graph.n += 1;
    }
    graph
}
fn cases() -> Vec<(&'static str, &'static str, G)> {
    let cubic6 = union(&[copies(&complete_bipartite(3, 3), 4), copies(&prism(3), 4)]);
    let cubic8 = union(&[
        copies(&hypercube(3), 3),
        copies(&prism(4).complement().complement(), 0),
        // Wagner graph (Moebius ladder on 8 vertices), cubic and not the cube.
        copies(
            &G::new(
                8,
                (0..8u32)
                    .map(|v| (v, (v + 1) % 8))
                    .chain((0..4u32).map(|v| (v, v + 4)))
                    .collect(),
            ),
            3,
        ),
    ]);
    let mut colored = copies(&cycle(5), 12);
    for v in 0..colored.n {
        colored.colors[v] = u32::from(v / 5 >= 6);
    }
    vec![
        ("union", "8xC5", copies(&cycle(5), 8)),
        ("union", "16xC5", copies(&cycle(5), 16)),
        ("union", "32xC5", copies(&cycle(5), 32)),
        ("union", "6xPetersen", copies(&petersen(), 6)),
        ("union", "12xPetersen", copies(&petersen(), 12)),
        ("union", "20xK2", copies(&complete(2), 20)),
        ("union", "16xK4", copies(&complete(4), 16)),
        ("union", "10xP4", copies(&path(4), 10)),
        ("union", "8xQ3", copies(&hypercube(3), 8)),
        ("union", "4xgrid4", copies(&grid(4, 4, false), 4)),
        ("union", "12xC5-2colors", colored),
        ("union-mixed", "4xK33+4xprism3", cubic6),
        ("union-mixed", "3xQ3+3xWagner", cubic8),
        (
            "union-mixed",
            "6xC3+3xC6+2xC9",
            union(&[
                copies(&cycle(3), 6),
                copies(&cycle(6), 3),
                copies(&cycle(9), 2),
            ]),
        ),
        (
            "union-mixed",
            "C4..C11",
            union(&(4..12).map(cycle).collect::<Vec<_>>()),
        ),
        ("co-union", "co-8xC5", copies(&cycle(5), 8).complement()),
        (
            "co-union",
            "co-6xPetersen",
            copies(&petersen(), 6).complement(),
        ),
        ("twins", "K8.8.8", blowup(&complete(3), 8, false)),
        ("twins", "star40", complete_bipartite(1, 40)),
        ("twins", "C7[4K1]", blowup(&cycle(7), 4, false)),
        ("twins", "C7[K4]", blowup(&cycle(7), 4, true)),
        ("twins", "Petersen[3K1]", blowup(&petersen(), 3, false)),
        ("twins", "C10+4leaves", pendant(&cycle(10), 4)),
        ("twins", "G16+3leaves", pendant(&random_gnp(16, 50, 7), 3)),
        ("cograph", "cograph32", random_cograph(32, 11)),
        ("cograph", "cograph64", random_cograph(64, 12)),
        ("cograph", "cograph128", random_cograph(128, 13)),
        ("tree", "tree64", random_tree(64, 21)),
        ("tree", "tree128", random_tree(128, 22)),
        ("tree", "binary127", binary_tree(6)),
        (
            "tree",
            "coloured-leaf-pairs",
            G {
                n: 6,
                edges: vec![(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)],
                colors: vec![0, 1, 2, 0, 1, 2],
            },
        ),
        ("control", "gnp32", random_gnp(32, 50, 31)),
        ("control", "gnp64", random_gnp(64, 50, 32)),
        ("control", "gnp128-sparse", random_gnp(128, 5, 33)),
        ("control", "cubic32", random_regular(32, 3, 41)),
        ("control", "cubic64", random_regular(64, 3, 42)),
        ("control", "4regular48", random_regular(48, 4, 43)),
        ("control", "Petersen", petersen()),
        ("control", "Q5", hypercube(5)),
        ("control", "Paley29", paley(29)),
        ("control", "grid6x6", grid(6, 6, false)),
        ("control", "torus5x5", grid(5, 5, true)),
        ("control", "cycle20", cycle(20)),
        ("control", "cycle96", cycle(96)),
        ("threshold", "thr400", threshold(400, 2)),
        ("threshold", "thr1000", threshold(1000, 2)),
        ("threshold", "thr2000", threshold(2000, 2)),
        ("threshold", "thr400-p4", threshold(400, 4)),
        ("threshold", "thr1000-p4", threshold(1000, 4)),
        (
            "modules",
            "Petersen[C5]",
            substitute(&petersen(), &vec![cycle(5); 10]),
        ),
        ("modules", "C5[P4[P4]]", {
            let inner = substitute(&path(4), &vec![path(4); 4]);
            substitute(&cycle(5), &vec![inner; 5])
        }),
        (
            "modules",
            "P4[Petersen]",
            substitute(&path(4), &vec![petersen(); 4]),
        ),
        (
            "modules",
            "G12[gnp8]",
            substitute(&random_gnp(12, 50, 61), &vec![random_gnp(8, 50, 62); 12]),
        ),
        ("modules", "G12[mixed]", {
            let modules: Vec<G> = (0..12)
                .map(|i| random_gnp(3 + i % 5, 50, 70 + i as u64))
                .collect();
            substitute(&random_gnp(12, 50, 63), &modules)
        }),
        // Larger prime nodes (module search with two and four words, and
        // above 256 vertices with partition refinement).
        ("modules", "C7[P4[P4]]", {
            let inner = substitute(&path(4), &vec![path(4); 4]);
            substitute(&cycle(7), &vec![inner; 7])
        }),
        ("modules", "Petersen[P4[C5]]", {
            let inner = substitute(&path(4), &vec![cycle(5); 4]);
            substitute(&petersen(), &vec![inner; 10])
        }),
        (
            "modules",
            "G24[gnp12]",
            substitute(&random_gnp(24, 50, 64), &vec![random_gnp(12, 50, 65); 24]),
        ),
        ("modules", "C5[C5[C5[C5]]]", {
            let c25 = substitute(&cycle(5), &vec![cycle(5); 5]);
            let c125 = substitute(&cycle(5), &vec![c25; 5]);
            substitute(&cycle(5), &vec![c125; 5])
        }),
        ("shell", "shell300-8xC5", shell(&copies(&cycle(5), 8), 300)),
        (
            "shell",
            "shell300-cubic32",
            shell(&random_regular(32, 3, 41), 300),
        ),
    ]
}

#[cfg(feature = "allocation-counting")]
mod allocations;

#[cfg(all(windows, not(feature = "allocation-counting")))]
fn memory() -> (u64, u64) {
    use windows_sys::Win32::System::{
        ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS_EX},
        Threading::GetCurrentProcess,
    };
    // SAFETY: the output POD is aligned/initialized and its EX size is supplied.
    unsafe {
        let mut counters: PROCESS_MEMORY_COUNTERS_EX = std::mem::zeroed();
        counters.cb = std::mem::size_of_val(&counters) as u32;
        assert_ne!(
            K32GetProcessMemoryInfo(
                GetCurrentProcess(),
                (&mut counters as *mut PROCESS_MEMORY_COUNTERS_EX).cast(),
                counters.cb
            ),
            0
        );
        (
            counters.PeakPagefileUsage as u64,
            counters.PeakWorkingSetSize as u64,
        )
    }
}
#[cfg(all(not(windows), not(feature = "allocation-counting")))]
fn memory() -> (u64, u64) {
    (0, 0)
}

/// What one operation returned, and the counters describing it.
#[derive(Default)]
struct Outcome {
    /// Group order, isomorphism verdict or another exact answer. Every build
    /// must report the same string for the same case and mode.
    answer: String,
    nodes: u64,
    leaves: u64,
    /// generic searches, largest generic piece, decomposition nodes,
    /// recognition ns, generic ns, group ns (structural mode only).
    structure: [u64; 6],
}
type Operation = Box<dyn FnMut() -> Outcome>;

fn config() -> SearchConfig {
    SearchConfig {
        node_limit: 20_000_000,
        depth_limit: 4096,
        time_limit_ms: Some(60_000),
        ..SearchConfig::default()
    }
}
fn build(graph: &G) -> Graph {
    Graph::new(graph.colors.clone(), &graph.edges).unwrap()
}

fn fixture_code(graph: &Graph) -> Vec<u64> {
    #[cfg(feature = "new-api")]
    let code = graph.analyze_structural(config()).unwrap().canonical_code;
    #[cfg(not(feature = "new-api"))]
    let code = graph.analyze(config()).unwrap().canonical_code;
    code
}
/// Exchange the far ends of two disjoint edges. Degrees are preserved, so
/// the pair is never separated by a trivial invariant.
fn switched(graph: &G, seed: u64) -> Option<G> {
    let mut rng = Rng(seed);
    let present: std::collections::HashSet<(u32, u32)> = graph
        .edges
        .iter()
        .map(|&(a, b)| (a.min(b), a.max(b)))
        .collect();
    if graph.edges.len() < 2 {
        return None;
    }
    for _ in 0..200 {
        let (i, j) = (rng.below(graph.edges.len()), rng.below(graph.edges.len()));
        let ((a, b), (c, d)) = (graph.edges[i], graph.edges[j]);
        if i == j || a == c || a == d || b == c || b == d {
            continue;
        }
        let (x, y) = ((a.min(d), a.max(d)), (c.min(b), c.max(b)));
        if present.contains(&x) || present.contains(&y) {
            continue;
        }
        let mut out = graph.clone();
        out.edges[i] = x;
        out.edges[j] = y;
        return Some(out);
    }
    None
}
fn graph_operation(graph: &G, mode: &str) -> Option<Operation> {
    let shuffled = graph.shuffled(0xC0FFEE ^ graph.n as u64);
    let built = build(&shuffled);
    match mode {
        "generic" => Some(Box::new(move || {
            let result = built.analyze(config()).unwrap();
            Outcome {
                answer: result.automorphisms.order().to_string(),
                nodes: result.stats.nodes,
                leaves: result.stats.leaves,
                ..Outcome::default()
            }
        })),
        #[cfg(feature = "new-api")]
        "structural" => Some(Box::new(move || {
            let result = built.analyze_structural(config()).unwrap();
            let s = &result.structure;
            Outcome {
                answer: result.automorphisms.order().to_string(),
                nodes: result.stats.nodes,
                leaves: result.stats.leaves,
                structure: [
                    s.generic_searches,
                    s.largest_generic_search as u64,
                    s.union_nodes + s.join_nodes + s.twin_nodes,
                    s.recognition_ns,
                    s.generic_ns,
                    s.group_ns,
                ],
            }
        })),
        #[cfg(feature = "new-api")]
        "chain-structural" | "chain-generic" => {
            // The tree's own analysis supplies base, generators and order.
            let (group, base) = if mode == "chain-structural" {
                let group = built.analyze_structural(config()).unwrap().automorphisms;
                let base = group.base().to_vec();
                (group, base)
            } else {
                let result = built.analyze(config()).unwrap();
                (result.automorphisms, result.rbase.points)
            };
            let generators: Vec<Permutation> = group.input_generators().cloned().collect();
            let order = group.order();
            let n = built.degree();
            Some(Box::new(move || {
                let chain = PermutationGroup::with_base_and_exact_order(
                    n,
                    generators.clone(),
                    &base,
                    Some(&order),
                )
                .unwrap();
                Outcome {
                    answer: chain.order().to_string(),
                    ..Outcome::default()
                }
            }))
        }
        #[cfg(feature = "new-api")]
        "member" => {
            let group = built.analyze_structural(config()).unwrap().automorphisms;
            let n = built.degree();
            let generators: Vec<Permutation> = group.generators().cloned().collect();
            if generators.is_empty() {
                return None;
            }
            // Deterministic random words, and the same words times a
            // transposition (in the group or not: the answer records which).
            let mut rng = Rng(0x5EED ^ n as u64);
            let mut queries = vec![];
            for i in 0..256 {
                let mut p = Permutation::identity(n).unwrap();
                for _ in 0..1 + rng.below(24) {
                    p = p.compose(&generators[rng.below(generators.len())]).unwrap();
                }
                if i % 2 == 1 {
                    let (a, b) = (rng.below(n) as u32, rng.below(n) as u32);
                    if a != b {
                        p = p.compose(&perm(n, &[vec![a, b]])).unwrap();
                    }
                }
                queries.push(p);
            }
            let mut workspace = caylex::MembershipWorkspace::default();
            Some(Box::new(move || {
                let members = queries
                    .iter()
                    .filter(|p| group.contains_with_workspace(p, &mut workspace).unwrap())
                    .count();
                Outcome {
                    answer: format!("{members}/256"),
                    ..Outcome::default()
                }
            }))
        }
        "iso" | "noniso" => {
            let other = if mode == "iso" {
                graph.shuffled(0xFACADE ^ graph.n as u64)
            } else {
                // The first degree-preserving switch that changes the class.
                let reference = fixture_code(&built);
                (0..20).find_map(|seed| {
                    let candidate =
                        switched(graph, 0xD1FF + seed)?.shuffled(0xFACADE ^ graph.n as u64);
                    (fixture_code(&build(&candidate)) != reference).then_some(candidate)
                })?
            };
            let other = build(&other);
            Some(Box::new(move || Outcome {
                answer: built
                    .isomorphism_to(&other, config())
                    .unwrap()
                    .is_some()
                    .to_string(),
                ..Outcome::default()
            }))
        }
        "realize" => {
            if graph.n > 64 || graph.colors.iter().any(|&c| c != 0) {
                return None;
            }
            let probe = Graph::new(vec![0; 2], &[(0, 1)]).unwrap();
            Some(Box::new(move || {
                let analysis = caylex::realization::analyze(&probe, &built, config()).unwrap();
                Outcome {
                    answer: format!(
                        "aut={} copies={} transitive={}",
                        analysis.automorphisms.order(),
                        analysis.result.ncopies,
                        analysis.result.t
                    ),
                    ..Outcome::default()
                }
            }))
        }
        _ => None,
    }
}

fn perm(n: usize, cycles: &[Vec<u32>]) -> Permutation {
    let slices: Vec<&[u32]> = cycles.iter().map(Vec::as_slice).collect();
    Permutation::from_cycles(n, &slices).unwrap()
}
/// S_width wr S_blocks on blocks*width points, and its base group.
fn wreath(blocks: u32, width: u32) -> (PermutationGroup, PermutationGroup) {
    let n = (blocks * width) as usize;
    let mut base = vec![];
    for b in 0..blocks {
        base.push(perm(n, &[(b * width..(b + 1) * width).collect()]));
        base.push(perm(n, &[vec![b * width, b * width + 1]]));
    }
    let mut all = base.clone();
    all.push(perm(
        n,
        &(0..width)
            .map(|i| (0..blocks).map(|b| b * width + i).collect())
            .collect::<Vec<_>>(),
    ));
    all.push(perm(
        n,
        &(0..width).map(|i| vec![i, width + i]).collect::<Vec<_>>(),
    ));
    (
        PermutationGroup::new(n, all).unwrap(),
        PermutationGroup::new(n, base).unwrap(),
    )
}
fn symmetric(n: usize) -> PermutationGroup {
    PermutationGroup::new(
        n,
        vec![perm(n, &[(0..n as u32).collect()]), perm(n, &[vec![0, 1]])],
    )
    .unwrap()
}
fn search_outcome(result: caylex::SubgroupResult) -> Outcome {
    Outcome {
        answer: result.group.order().to_string(),
        nodes: result.stats.nodes,
        leaves: result.stats.leaves,
        ..Outcome::default()
    }
}
const GROUP_CASES: [&str; 21] = [
    "intersect-nested",
    "intersect-crossing",
    "normalizer-normal",
    "normalizer-C3xC3",
    "centralizer-central",
    "centralizer-search",
    "blocks-AGL1.31",
    "blocks-S4wrS8",
    "blocks-C60",
    "factor-S200",
    // Construction of large groups (randomized Schreier–Sims and the giant
    // test, 0.6.6): natural and random generators of giants, a giant on all
    // but two points, a non-giant, and a non-giant with its order supplied.
    "build-S200",
    "build-A200",
    "build-random2-100",
    "build-random2-200",
    "build-random2-fixed2-200",
    "build-S4wrS25",
    "build-S4wrS25-order",
    // Deep searches and base changes (0.6.6): set stabilizers of half the
    // points in large symmetric groups, base changes one point at a time,
    // and a normalizer of a wreath product.
    "setstab-S300-half",
    "setstab-S500-half",
    "rebase-S300",
    "normalizer-S96-S6wrS16",
];
/// Two pseudo-random permutations of degree `n` moving only `0..n - fixed`.
fn random_pair(n: usize, fixed: usize, seed: u64) -> Vec<Permutation> {
    let mut rng = Rng(seed);
    (0..2)
        .map(|_| {
            let mut images: Vec<u32> = (0..n as u32).collect();
            for i in (1..n - fixed).rev() {
                images.swap(i, rng.below(i + 1));
            }
            Permutation::new(images).unwrap()
        })
        .collect()
}
/// `S_k wr S_m` on `k * m` points: a transposition and a `k`-cycle in the
/// first block, a cyclic shift and a transposition of the blocks.
fn wreath_generators(k: usize, m: usize) -> Vec<Permutation> {
    let n = k * m;
    let mut shift = vec![0u32; n];
    let mut swap = vec![0u32; n];
    for b in 0..m {
        for i in 0..k {
            shift[b * k + i] = (((b + 1) % m) * k + i) as u32;
            let c = match b {
                0 => 1,
                1 => 0,
                _ => b,
            };
            swap[b * k + i] = (c * k + i) as u32;
        }
    }
    vec![
        perm(n, &[vec![0, 1]]),
        perm(n, &[(0..k as u32).collect()]),
        Permutation::new(shift).unwrap(),
        Permutation::new(swap).unwrap(),
    ]
}
fn build_outcome(group: &PermutationGroup) -> Outcome {
    Outcome {
        answer: group.order().to_string(),
        ..Outcome::default()
    }
}
fn group_operation(name: &str) -> Operation {
    match name {
        "intersect-nested" => {
            let (g, h) = wreath(4, 8);
            Box::new(move || search_outcome(caylex::intersection(&g, &h, config()).unwrap()))
        }
        "intersect-crossing" => {
            let (g, _) = wreath(4, 8);
            let h = PermutationGroup::new(
                32,
                vec![
                    perm(32, &[(0..32).collect()]),
                    Permutation::new((0..32u32).map(|v| (32 - v) % 32).collect()).unwrap(),
                ],
            )
            .unwrap();
            Box::new(move || search_outcome(caylex::intersection(&g, &h, config()).unwrap()))
        }
        "normalizer-normal" => {
            let (g, h) = wreath(4, 8);
            Box::new(move || search_outcome(caylex::normalizer(&g, &h, config()).unwrap()))
        }
        "normalizer-C3xC3" => {
            // Regular elementary abelian 3^2 in S9: the normalizer is AGL(2,3).
            let g = symmetric(9);
            let h = PermutationGroup::new(
                9,
                vec![
                    perm(9, &[vec![0, 1, 2], vec![3, 4, 5], vec![6, 7, 8]]),
                    perm(9, &[vec![0, 3, 6], vec![1, 4, 7], vec![2, 5, 8]]),
                ],
            )
            .unwrap();
            Box::new(move || search_outcome(caylex::normalizer(&g, &h, config()).unwrap()))
        }
        "centralizer-central" => {
            let n = 30;
            let g = PermutationGroup::new(
                n,
                (0..6u32)
                    .map(|b| perm(n, &[(5 * b..5 * b + 5).collect()]))
                    .collect(),
            )
            .unwrap();
            let h = g.clone();
            Box::new(move || search_outcome(caylex::centralizer(&g, &h, config()).unwrap()))
        }
        "centralizer-search" => {
            let g = symmetric(10);
            let h =
                PermutationGroup::new(10, vec![perm(10, &[vec![0, 1, 2], vec![3, 4, 5]])]).unwrap();
            Box::new(move || search_outcome(caylex::centralizer(&g, &h, config()).unwrap()))
        }
        "blocks-AGL1.31" | "blocks-S4wrS8" | "blocks-C60" => {
            let g = match name {
                "blocks-AGL1.31" => PermutationGroup::new(
                    31,
                    vec![
                        perm(31, &[(0..31).collect()]),
                        Permutation::new((0..31u32).map(|v| 3 * v % 31).collect()).unwrap(),
                    ],
                )
                .unwrap(),
                "blocks-S4wrS8" => wreath(8, 4).0,
                _ => PermutationGroup::new(60, vec![perm(60, &[(0..60).collect()])]).unwrap(),
            };
            Box::new(move || Outcome {
                answer: format!("{} systems", g.minimal_block_systems().unwrap().len()),
                ..Outcome::default()
            })
        }
        "build-S200" | "build-A200" => {
            let n = 200;
            let generators = if name == "build-S200" {
                vec![perm(n, &[vec![0, 1]]), perm(n, &[(0..n as u32).collect()])]
            } else {
                vec![
                    perm(n, &[vec![0, 1, 2]]),
                    perm(n, &[(1..n as u32).collect()]),
                ]
            };
            Box::new(move || build_outcome(&PermutationGroup::new(n, generators.clone()).unwrap()))
        }
        "build-random2-100" | "build-random2-200" | "build-random2-fixed2-200" => {
            let (n, fixed) = match name {
                "build-random2-100" => (100, 0),
                "build-random2-200" => (200, 0),
                _ => (200, 2),
            };
            let generators = random_pair(n, fixed, 0xB51D ^ n as u64);
            Box::new(move || build_outcome(&PermutationGroup::new(n, generators.clone()).unwrap()))
        }
        "build-S4wrS25" | "build-S4wrS25-order" => {
            let generators = wreath_generators(4, 25);
            // |S4 wr S25| = 24^25 * 25!
            let mut order = caylex::GroupOrder::one();
            for _ in 0..25 {
                order.multiply(24);
            }
            for k in 2..=25 {
                order.multiply(k);
            }
            let supplied = name == "build-S4wrS25-order";
            Box::new(move || {
                let group = if supplied {
                    PermutationGroup::with_base_and_exact_order(
                        100,
                        generators.clone(),
                        &[],
                        Some(&order),
                    )
                } else {
                    PermutationGroup::new(100, generators.clone())
                };
                build_outcome(&group.unwrap())
            })
        }
        "setstab-S300-half" | "setstab-S500-half" => {
            let n = if name == "setstab-S300-half" {
                300
            } else {
                500
            };
            let g = symmetric(n);
            let half: Vec<u32> = (0..n as u32 / 2).collect();
            Box::new(move || search_outcome(caylex::set_stabilizer(&g, &half, config()).unwrap()))
        }
        "rebase-S300" => {
            let n = 300;
            let g = symmetric(n);
            let order: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % n as u32).collect();
            Box::new(move || {
                let mut aligned = g.clone();
                for d in 1..n / 2 {
                    if !aligned.base().starts_with(&order[..d]) {
                        aligned = aligned.rebased(&order[..d]).unwrap();
                    }
                }
                build_outcome(&aligned)
            })
        }
        "normalizer-S96-S6wrS16" => {
            let g = symmetric(96);
            let h = PermutationGroup::new(96, wreath_generators(6, 16)).unwrap();
            Box::new(move || search_outcome(caylex::normalizer(&g, &h, config()).unwrap()))
        }
        "factor-S200" => {
            let g = symmetric(200);
            Box::new(move || {
                #[cfg(feature = "new-api")]
                let factors: Vec<(String, u32)> = g
                    .order_factorization()
                    .into_iter()
                    .map(|(p, e)| (p.to_string(), e))
                    .collect();
                #[cfg(not(feature = "new-api"))]
                let factors: Vec<(String, u32)> = g
                    .order()
                    .factorize()
                    .into_iter()
                    .map(|(p, e)| (p.to_string(), e))
                    .collect();
                Outcome {
                    answer: format!("{factors:?}").replace(['"', ' '], ""),
                    ..Outcome::default()
                }
            })
        }
        _ => panic!("unknown group case {name}"),
    }
}
type Arcs = Vec<(u32, u32, u32)>;
/// Vertices, arcs and vertex colours of one digraph case.
type Digraph = (usize, Arcs, Vec<u32>);
/// `k` copies of the directed cycle of length `len` with arc colour `color`.
fn directed_cycles(parts: &[(u32, u32, u32)]) -> Digraph {
    let mut arcs = vec![];
    let mut n = 0u32;
    for &(copies, len, color) in parts {
        for _ in 0..copies {
            arcs.extend((0..len).map(|v| (n + v, n + (v + 1) % len, color)));
            n += len;
        }
    }
    (n as usize, arcs, vec![0; n as usize])
}
/// Substitute a class of `size` vertices for each vertex of a random
/// digraph on `k` vertices; classes carry a symmetric colour inside or none.
fn digraph_blowup(k: usize, size: u32, seed: u64) -> Digraph {
    let mut rng = Rng(seed);
    let mut arcs = vec![];
    for a in 0..k as u32 {
        for b in 0..k as u32 {
            if a != b && rng.below(100) < 30 {
                let c = rng.below(3) as u32;
                for x in 0..size {
                    for y in 0..size {
                        arcs.push((a * size + x, b * size + y, c));
                    }
                }
            }
        }
        if rng.below(2) == 0 {
            for x in 0..size {
                for y in 0..size {
                    if x != y {
                        arcs.push((a * size + x, a * size + y, 9));
                    }
                }
            }
        }
    }
    let n = k * size as usize;
    (n, arcs, vec![0; n])
}
fn random_digraph(n: usize, percent: usize, seed: u64) -> Digraph {
    let mut rng = Rng(seed);
    let mut arcs = vec![];
    for a in 0..n as u32 {
        for b in 0..n as u32 {
            if a != b && rng.below(100) < percent {
                arcs.push((a, b, rng.below(2) as u32));
            }
        }
    }
    (n, arcs, vec![0; n])
}
/// Paley tournament on `p` vertices (p = 3 mod 4 prime), each vertex blown
/// up into an independent class of `size`.
fn paley_tournament_blowup(p: u32, size: u32) -> Digraph {
    let residues: Vec<u32> = (1..p).map(|x| x * x % p).collect();
    let mut arcs = vec![];
    for a in 0..p {
        for b in 0..p {
            if a != b && residues.contains(&((b + p - a) % p)) {
                for x in 0..size {
                    for y in 0..size {
                        arcs.push((a * size + x, b * size + y, 0));
                    }
                }
            }
        }
    }
    let n = (p * size) as usize;
    (n, arcs, vec![0; n])
}
/// Substitute `modules[i]` for vertex `i` of `quotient`: an arc `a -> b`
/// of the quotient joins every vertex of module `a` to every vertex of `b`.
fn digraph_substitute(quotient: &Digraph, modules: &[Digraph]) -> Digraph {
    let mut start = vec![0u32];
    for (n, _, _) in modules {
        start.push(start.last().unwrap() + *n as u32);
    }
    let mut arcs = vec![];
    let mut colors = vec![];
    for (i, (_, inner, c)) in modules.iter().enumerate() {
        arcs.extend(
            inner
                .iter()
                .map(|&(a, b, col)| (a + start[i], b + start[i], col)),
        );
        colors.extend_from_slice(c);
    }
    for &(a, b, col) in &quotient.1 {
        for x in start[a as usize]..start[a as usize + 1] {
            for y in start[b as usize]..start[b as usize + 1] {
                arcs.push((x, y, col));
            }
        }
    }
    (*start.last().unwrap() as usize, arcs, colors)
}
/// `k` vertices joined by colour `color`: one way in index order (a
/// transitive tournament) or both ways (a complete symmetric digraph).
fn digraph_order(k: u32, color: u32, both: bool) -> Digraph {
    let mut arcs = vec![];
    for a in 0..k {
        for b in a + 1..k {
            arcs.push((a, b, color));
            if both {
                arcs.push((b, a, color));
            }
        }
    }
    (k as usize, arcs, vec![0; k as usize])
}
/// A directed 5-cycle, then `n` vertices, the `i`-th joined to every earlier
/// vertex by the label `kinds[i % kinds.len()]`: 0 none, 1 colour 0 both
/// ways, 2 colour 1 outwards, 3 colour 1 inwards (chains of universal
/// vertices, peeled in version 5).
fn digraph_chain(n: usize, kinds: &[u32]) -> Digraph {
    let (mut size, mut arcs, _) = directed_cycles(&[(1, 5, 2)]);
    for i in 0..n {
        let v = size as u32;
        for w in 0..v {
            match kinds[i % kinds.len()] {
                1 => arcs.extend([(v, w, 0), (w, v, 0)]),
                2 => arcs.push((v, w, 1)),
                3 => arcs.push((w, v, 1)),
                _ => {}
            }
        }
        size += 1;
    }
    (size, arcs, vec![0; size])
}
fn digraph_cases() -> Vec<(&'static str, Digraph)> {
    vec![
        ("d-16xC5", directed_cycles(&[(16, 5, 0)])),
        ("d-8xC5+8xC5'", directed_cycles(&[(8, 5, 0), (8, 5, 1)])),
        ("d-C4..C11", {
            let parts: Vec<(u32, u32, u32)> = (4..12).map(|len| (1, len, 0)).collect();
            directed_cycles(&parts)
        }),
        ("d-blowup12x4", digraph_blowup(12, 4, 51)),
        ("d-blowup8x8", digraph_blowup(8, 8, 52)),
        ("d-paley7x3", paley_tournament_blowup(7, 3)),
        ("d-random48", random_digraph(48, 10, 53)),
        ("d-random96", random_digraph(96, 5, 54)),
        // Maximal strong modules (0.6.6): an ordered chain and a complete
        // join of directed cycles, and prime quotients with modules.
        ("d-T12[C5]", {
            let cycle = directed_cycles(&[(1, 5, 0)]);
            digraph_substitute(&digraph_order(12, 1, false), &vec![cycle; 12])
        }),
        ("d-K8[C7]", {
            let cycle = directed_cycles(&[(1, 7, 0)]);
            digraph_substitute(&digraph_order(8, 1, true), &vec![cycle; 8])
        }),
        ("d-paley7[C5]", {
            let cycle = directed_cycles(&[(1, 5, 0)]);
            digraph_substitute(&paley_tournament_blowup(7, 1), &vec![cycle; 7])
        }),
        ("d-C9[T3[C5]]", {
            let cycle = directed_cycles(&[(1, 5, 0)]);
            let chain = digraph_substitute(&digraph_order(3, 1, false), &vec![cycle; 3]);
            digraph_substitute(&directed_cycles(&[(1, 9, 2)]), &vec![chain; 9])
        }),
        ("d-random24[C6]", {
            let cycle = directed_cycles(&[(1, 6, 0)]);
            let (_, mut quotient, _) = random_digraph(24, 15, 55);
            for arc in &mut quotient {
                arc.2 += 1;
            }
            digraph_substitute(&(24, quotient, vec![0; 24]), &vec![cycle; 24])
        }),
        // Chains of universal vertices around a directed 5-cycle.
        ("d-chain400-isodom", digraph_chain(400, &[0, 1])),
        ("d-chain800-isodom", digraph_chain(800, &[0, 1])),
        ("d-chain400-outin", digraph_chain(400, &[2, 3])),
        ("d-chain400-mixed", digraph_chain(400, &[0, 1, 2, 3])),
    ]
}
/// Random nested substitutions (depth up to three) of directed cycles,
/// transitive tournaments, complete symmetric digraphs, the Paley
/// tournament on 7 vertices and small random digraphs, with arc colours
/// varying by level, for comparing structural codes across trees.
#[cfg(feature = "digraph-api")]
fn nested_digraphs() -> Vec<(String, Digraph)> {
    fn quotient(rng: &mut Rng, level: u32) -> Digraph {
        let color = level + rng.below(2) as u32;
        match rng.below(5) {
            0 => directed_cycles(&[(1, 3 + rng.below(4) as u32, color)]),
            1 => digraph_order(2 + rng.below(3) as u32, color, false),
            2 => digraph_order(2 + rng.below(3) as u32, color, true),
            3 => {
                let mut d = paley_tournament_blowup(7, 1);
                for arc in &mut d.1 {
                    arc.2 = color;
                }
                d
            }
            _ => {
                let k = 3 + rng.below(4);
                let mut arcs = vec![];
                for a in 0..k as u32 {
                    for b in 0..k as u32 {
                        if a != b && rng.below(100) < 40 {
                            arcs.push((a, b, color + rng.below(2) as u32));
                        }
                    }
                }
                (k, arcs, vec![0; k])
            }
        }
    }
    fn nested(rng: &mut Rng, depth: u32) -> Digraph {
        let top = quotient(rng, 3 * depth);
        if depth == 0 {
            return top;
        }
        // One or two kinds of module, so isomorphic children repeat.
        let kinds: Vec<Digraph> = (0..1 + rng.below(2))
            .map(|_| nested(rng, depth - 1))
            .collect();
        let modules: Vec<Digraph> = (0..top.0)
            .map(|_| kinds[rng.below(kinds.len())].clone())
            .collect();
        digraph_substitute(&top, &modules)
    }
    let mut rng = Rng(0x0D16_C0DE);
    (0..60)
        .map(|i| {
            let depth = 1 + rng.below(3) as u32;
            (format!("nested{i}"), nested(&mut rng, depth))
        })
        .filter(|(_, d)| d.0 <= 400)
        .collect()
}
#[cfg(feature = "digraph-api")]
/// The digraph of a case with its vertices permuted by a seeded shuffle.
fn relabelled((n, arcs, colors): &Digraph, seed: u64) -> ColoredDigraph {
    let mut rng = Rng(seed ^ *n as u64);
    let mut map: Vec<u32> = (0..*n as u32).collect();
    for i in (1..*n).rev() {
        map.swap(i, rng.below(i + 1));
    }
    let mut mapped_colors = vec![0; *n];
    for (v, &c) in colors.iter().enumerate() {
        mapped_colors[map[v] as usize] = c;
    }
    let arcs: Arcs = arcs
        .iter()
        .map(|&(a, b, c)| (map[a as usize], map[b as usize], c))
        .collect();
    ColoredDigraph::new(mapped_colors, &arcs).unwrap()
}
fn digraph_operation(name: &str, mode: &str) -> Option<(usize, usize, Operation)> {
    let (_, (n, arcs, colors)) = digraph_cases()
        .into_iter()
        .find(|(case, _)| *case == name)?;
    // The same fixed relabelling for every tree.
    let mut rng = Rng(0xD16A ^ n as u64);
    let mut map: Vec<u32> = (0..n as u32).collect();
    for i in (1..n).rev() {
        map.swap(i, rng.below(i + 1));
    }
    let arcs: Arcs = arcs
        .iter()
        .map(|&(a, b, c)| (map[a as usize], map[b as usize], c))
        .collect();
    let m = arcs.len();
    let digraph = ColoredDigraph::new(colors, &arcs).unwrap();
    let run: Operation = match mode {
        "digraph-generic" => Box::new(move || {
            let result = digraph.analyze(config()).unwrap();
            Outcome {
                answer: result.automorphisms.order().to_string(),
                nodes: result.stats.nodes,
                leaves: result.stats.leaves,
                ..Outcome::default()
            }
        }),
        #[cfg(feature = "digraph-api")]
        "digraph-structural" => Box::new(move || {
            let result = digraph.analyze_structural(config()).unwrap();
            let s = &result.structure;
            Outcome {
                answer: result.automorphisms.order().to_string(),
                nodes: result.stats.nodes,
                leaves: result.stats.leaves,
                structure: [
                    s.generic_searches,
                    s.largest_generic_search as u64,
                    s.union_nodes + s.join_nodes + s.twin_nodes,
                    s.recognition_ns,
                    s.generic_ns,
                    s.group_ns,
                ],
            }
        }),
        _ => return None,
    };
    Some((n, m, run))
}
/// `(vertices or degree, edges, operation)`, or `None` if the mode does not
/// apply to the case.
fn operation(name: &str, mode: &str) -> Option<(usize, usize, Operation)> {
    if mode.starts_with("digraph") {
        return digraph_operation(name, mode);
    }
    if mode == "op" {
        return GROUP_CASES
            .contains(&name)
            .then(|| (0, 0, group_operation(name)));
    }
    let (_, _, graph) = cases().into_iter().find(|(_, case, _)| *case == name)?;
    Some((graph.n, graph.edges.len(), graph_operation(&graph, mode)?))
}

/// `<case> <iterations> <mode>` prints one JSON sample (`null` if the mode
/// does not apply); `--list` prints the cases; no arguments prints a quick
/// table (optionally filtered by CAYLEX_BENCH_FILTER).
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--list") {
        for (family, name, graph) in cases() {
            println!("{family},{name},{},{}", graph.n, graph.edges.len());
        }
        for name in GROUP_CASES {
            println!("group,{name},0,0");
        }
        for (name, (n, arcs, _)) in digraph_cases() {
            println!("digraph,{name},{n},{}", arcs.len());
        }
        return;
    }
    #[cfg(feature = "digraph-api")]
    if args.first().is_some_and(|a| a == "--digraph-codes") {
        let named = digraph_cases()
            .into_iter()
            .map(|(name, d)| (name.to_string(), d))
            .chain(nested_digraphs());
        for (name, digraph) in named {
            let mut expected = None;
            let mut fallbacks = 0;
            for seed in [0xC0FFEE, 0xA11CE] {
                let result = relabelled(&digraph, seed)
                    .analyze_structural(config())
                    .unwrap();
                fallbacks = result.structure.depth_fallbacks;
                let answer = (result.canonical_code, result.automorphisms.order());
                if let Some(previous) = &expected {
                    assert_eq!(previous, &answer, "relabelled {name}");
                } else {
                    expected = Some(answer);
                }
            }
            let (code, order) = expected.unwrap();
            println!("{name},{},{order},{fallbacks},{code:?}", digraph.0);
        }
        return;
    }
    #[cfg(feature = "new-api")]
    if args.first().is_some_and(|a| a == "--structural-codes") {
        for (_, name, graph) in cases() {
            let mut expected = None;
            for seed in [0xC0FFEE, 0xA11CE] {
                let result = build(&graph.shuffled(seed ^ graph.n as u64))
                    .analyze_structural(config())
                    .unwrap();
                let answer = (result.canonical_code, result.automorphisms.order());
                if let Some(previous) = &expected {
                    assert_eq!(previous, &answer, "relabelled {name}");
                } else {
                    expected = Some(answer);
                }
            }
            let (code, order) = expected.unwrap();
            println!("{name},{order},{code:?}");
        }
        return;
    }
    if args.len() == 3 {
        let iterations: usize = args[1].parse().unwrap();
        assert!(iterations > 0);
        let Some((vertices, edges, mut run)) = operation(&args[0], &args[2]) else {
            println!("null");
            return;
        };
        let probe = run(); // same untimed warmup everywhere
        #[cfg(feature = "allocation-counting")]
        {
            let _ = (vertices, edges, iterations);
            allocations::start();
            black_box(run());
            let (calls, reallocs, bytes) = allocations::stop();
            println!(
                "{{\"answer\":\"{}\",\"allocation_calls\":{calls},\"reallocation_calls\":{reallocs},\"requested_bytes\":{bytes}}}",
                probe.answer
            );
        }
        #[cfg(not(feature = "allocation-counting"))]
        {
            let start = Instant::now();
            for _ in 0..iterations {
                black_box(run());
            }
            let elapsed = start.elapsed().as_nanos() as u64;
            let (commit, working_set) = memory();
            let s = probe.structure;
            println!(
                "{{\"iterations\":{iterations},\"elapsed_ns\":{elapsed},\"ns_per_op\":{},\"answer\":\"{}\",\"nodes\":{},\"leaves\":{},\"vertices\":{vertices},\"edges\":{edges},\"generic_searches\":{},\"largest_generic_search\":{},\"decomposition_nodes\":{},\"recognition_ns\":{},\"generic_ns\":{},\"group_ns\":{},\"peak_private_commit_bytes\":{commit},\"peak_working_set_bytes\":{working_set},\"engine\":{}}}",
                elapsed as f64 / iterations as f64,
                probe.answer,
                probe.nodes,
                probe.leaves,
                s[0],
                s[1],
                s[2],
                s[3],
                s[4],
                s[5],
                caylex::ENGINE_VERSION
            );
        }
        return;
    }
    let repeats = std::env::var("CAYLEX_BENCH_REPEATS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(7)
        .max(1);
    let filter = std::env::var("CAYLEX_BENCH_FILTER").ok();
    let modes: &[&str] = if cfg!(feature = "new-api") {
        &[
            "generic",
            "structural",
            "chain-structural",
            "chain-generic",
            "member",
        ]
    } else {
        &["generic"]
    };
    println!(
        "family,case,vertices,edges,mode,median_ns,min_ns,answer,nodes,leaves,generic_searches,largest_generic_search,decomposition_nodes,recognition_ns,generic_ns,group_ns,status"
    );
    let mut names: Vec<(String, String, &str)> = vec![];
    for (family, name, _) in cases() {
        for mode in modes {
            names.push((family.to_string(), name.to_string(), mode));
        }
    }
    for name in GROUP_CASES {
        names.push(("group".into(), name.to_string(), "op"));
    }
    let digraph_modes: &[&str] = if cfg!(feature = "digraph-api") {
        &["digraph-generic", "digraph-structural"]
    } else {
        &["digraph-generic"]
    };
    for (name, _) in digraph_cases() {
        for mode in digraph_modes {
            names.push(("digraph".into(), name.to_string(), mode));
        }
    }
    let mut answers: std::collections::HashMap<String, String> = Default::default();
    for (family, name, mode) in names {
        if filter
            .as_ref()
            .is_some_and(|f| !family.contains(f.as_str()) && !name.contains(f.as_str()))
        {
            continue;
        }
        let Some((vertices, edges, mut run)) = operation(&name, mode) else {
            continue;
        };
        let first = run();
        let mut samples = vec![];
        for _ in 0..repeats {
            let start = Instant::now();
            let outcome = run();
            samples.push(start.elapsed().as_nanos());
            assert_eq!(outcome.answer, first.answer);
            black_box(outcome);
        }
        samples.sort_unstable();
        let s = first.structure;
        println!(
            "{family},{name},{vertices},{edges},{mode},{},{},{},{},{},{},{},{},{},{},{},ok",
            samples[samples.len() / 2],
            samples[0],
            first.answer.replace(',', ";"),
            first.nodes,
            first.leaves,
            s[0],
            s[1],
            s[2],
            s[3],
            s[4],
            s[5]
        );
        // Every mode but `member` reports the automorphism group order.
        let key = format!("{name}/{}", mode == "member");
        let previous = answers.entry(key).or_insert(first.answer.clone());
        assert_eq!(*previous, first.answer, "{name}");
    }
}
