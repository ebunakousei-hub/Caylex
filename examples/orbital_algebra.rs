//! Research prototype (not used by any production path): how much can the
//! intersection numbers of the orbital configuration of `H` tell a normalizer
//! search about which orbitals may be exchanged?
//!
//! For `x` in `N_Sym(H)` the map `R_i -> R_i^x` permutes the orbitals of `H`
//! and preserves sizes, diagonals, transposition and the intersection numbers
//! `p_ij^k`. Starting from colours that every such permutation preserves and
//! refining an orbital's colour by the multiset of `(colour i, colour j,
//! p_ij^k)` therefore yields a partition of the orbitals that every
//! normalizing permutation respects: a necessary condition, never a
//! sufficient one.
//!
//! The table compares three partitions of the orbitals: by the invariants the
//! current refiner uses (size, diagonal, self-paired), by the refined
//! algebraic colours, and the true orbits of `N_Sym(H)` on orbitals.
use caylex::{Permutation, PermutationGroup, SearchConfig, normalizer};
use std::collections::BTreeMap;
use std::time::Instant;

struct Orbitals {
    n: usize,
    label: Vec<u32>,
    count: usize,
    size: Vec<u32>,
}
impl Orbitals {
    fn new(group: &PermutationGroup) -> Self {
        let n = group.degree();
        fn root(parent: &mut [u32], mut i: u32) -> u32 {
            while parent[i as usize] != i {
                parent[i as usize] = parent[parent[i as usize] as usize];
                i = parent[i as usize];
            }
            i
        }
        let mut parent: Vec<u32> = (0..(n * n) as u32).collect();
        for g in group.generators() {
            let images = g.images();
            for a in 0..n {
                for b in 0..n {
                    let x = root(&mut parent, (a * n + b) as u32);
                    let y = root(&mut parent, images[a] * n as u32 + images[b]);
                    if x != y {
                        parent[x.max(y) as usize] = x.min(y);
                    }
                }
            }
        }
        let mut names = vec![u32::MAX; n * n];
        let mut size = vec![];
        let label: Vec<u32> = (0..n * n)
            .map(|i| {
                let r = root(&mut parent, i as u32) as usize;
                if names[r] == u32::MAX {
                    names[r] = size.len() as u32;
                    size.push(0);
                }
                size[names[r] as usize] += 1;
                names[r]
            })
            .collect();
        Self {
            n,
            label,
            count: size.len(),
            size,
        }
    }
    fn at(&self, a: usize, b: usize) -> u32 {
        self.label[a * self.n + b]
    }
    /// A representative pair of every orbital.
    fn representatives(&self) -> Vec<(usize, usize)> {
        let mut out = vec![(usize::MAX, 0); self.count];
        for a in 0..self.n {
            for b in 0..self.n {
                let k = self.at(a, b) as usize;
                if out[k].0 == usize::MAX {
                    out[k] = (a, b);
                }
            }
        }
        out
    }
    /// Sparse intersection numbers: for every k the list of ((i, j), p_ij^k).
    fn intersection_numbers(&self) -> Vec<Vec<((u32, u32), u32)>> {
        self.representatives()
            .iter()
            .map(|&(x, y)| {
                let mut counts: BTreeMap<(u32, u32), u32> = BTreeMap::new();
                for z in 0..self.n {
                    *counts.entry((self.at(x, z), self.at(z, y))).or_default() += 1;
                }
                counts.into_iter().collect()
            })
            .collect()
    }
}

fn classes(colors: &[u32]) -> usize {
    let mut distinct = colors.to_vec();
    distinct.sort_unstable();
    distinct.dedup();
    distinct.len()
}
fn rank<T: Ord + Clone>(keys: &[T]) -> Vec<u32> {
    let mut sorted = keys.to_vec();
    sorted.sort();
    sorted.dedup();
    keys.iter()
        .map(|k| sorted.binary_search(k).unwrap() as u32)
        .collect()
}

fn perm(n: usize, cycles: &[Vec<u32>]) -> Permutation {
    let slices: Vec<&[u32]> = cycles.iter().map(Vec::as_slice).collect();
    Permutation::from_cycles(n, &slices).unwrap()
}
/// Right regular representation from a multiplication on 0..n.
fn regular(
    n: usize,
    generators: &[usize],
    multiply: &dyn Fn(usize, usize) -> usize,
) -> Vec<Permutation> {
    generators
        .iter()
        .map(|&g| Permutation::new((0..n).map(|x| multiply(x, g) as u32).collect()).unwrap())
        .collect()
}

fn main() {
    let mut rng = 0x0B17_A15Eu64;
    let mut next = move || {
        rng = rng.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut random = |n: usize| {
        let mut images: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            images.swap(i, (next() % (i as u64 + 1)) as usize);
        }
        Permutation::new(images).unwrap()
    };
    let mut cases: Vec<(String, usize, Vec<Permutation>)> = vec![];
    // Dihedral groups of order 2m acting regularly: (rotation r, flip f) -> 2r+f.
    for m in [4usize, 6, 9] {
        let multiply = move |x: usize, y: usize| {
            let (r1, f1, r2, f2) = (x / 2, x % 2, y / 2, y % 2);
            let r = if f1 == 0 {
                (r1 + r2) % m
            } else {
                (r1 + m - r2) % m
            };
            2 * r + (f1 ^ f2)
        };
        cases.push((
            format!("D{m} regular"),
            2 * m,
            regular(2 * m, &[2, 1], &multiply),
        ));
    }
    // C4 x C2 and C6 x C2, regular and abelian but not elementary abelian.
    for (a, b) in [(4usize, 2usize), (6, 2), (4, 4)] {
        let multiply = move |x: usize, y: usize| ((x / b + y / b) % a) * b + (x % b + y % b) % b;
        cases.push((
            format!("C{a}xC{b} regular"),
            a * b,
            regular(a * b, &[b, 1], &multiply),
        ));
    }
    // Natural dihedral actions and intransitive products.
    for m in [8u32, 12, 15] {
        cases.push((
            format!("D{m} natural"),
            m as usize,
            vec![
                perm(m as usize, &[(0..m).collect()]),
                Permutation::new((0..m).map(|v| (m - v) % m).collect()).unwrap(),
            ],
        ));
    }
    cases.push((
        "C3 x C4 x C5".into(),
        12,
        vec![
            perm(12, &[vec![0, 1, 2]]),
            perm(12, &[vec![3, 4, 5, 6]]),
            perm(12, &[vec![7, 8, 9, 10, 11]]),
        ],
    ));
    cases.push((
        "S3 x S3 x S3".into(),
        9,
        (0..3u32)
            .flat_map(|b| {
                [
                    perm(9, &[vec![3 * b, 3 * b + 1, 3 * b + 2]]),
                    perm(9, &[vec![3 * b, 3 * b + 1]]),
                ]
            })
            .collect(),
    ));
    cases.push((
        "C3 wr C3".into(),
        9,
        vec![
            perm(9, &[vec![0, 1, 2]]),
            perm(9, &[vec![0, 3, 6], vec![1, 4, 7], vec![2, 5, 8]]),
        ],
    ));
    cases.push((
        "PSL(2,7) on 7".into(),
        7,
        vec![
            perm(7, &[vec![0, 1, 2, 3, 4, 5, 6]]),
            perm(7, &[vec![1, 2], vec![3, 6]]),
        ],
    ));
    cases.push((
        "C7:C3 on 7".into(),
        7,
        vec![
            perm(7, &[vec![0, 1, 2, 3, 4, 5, 6]]),
            perm(7, &[vec![1, 2, 4], vec![3, 6, 5]]),
        ],
    ));
    for (n, count) in [(9usize, 1usize), (10, 1), (10, 2), (12, 1), (12, 2)] {
        for round in 0..3 {
            let generators: Vec<_> = (0..count)
                .map(|_| {
                    // Small powers keep the groups from being Sym or Alt.
                    let p = random(n);
                    if count == 2 { p.pow(2) } else { p }
                })
                .collect();
            cases.push((format!("random {count}-gen n={n} #{round}"), n, generators));
        }
    }
    println!(
        "{:<24} {:>3} {:>12} {:>5} {:>7} {:>9} {:>6} {:>10} {:>10} {:>6}",
        "group",
        "n",
        "|H|",
        "rank",
        "current",
        "algebraic",
        "true",
        "algebra_ns",
        "search_ns",
        "nodes"
    );
    let config = SearchConfig {
        node_limit: 5_000_000,
        depth_limit: 4096,
        time_limit_ms: Some(20_000),
        ..SearchConfig::default()
    };
    for (name, n, generators) in cases {
        let h = PermutationGroup::new(n, generators).unwrap();
        let started = Instant::now();
        let orbitals = Orbitals::new(&h);
        let representatives = orbitals.representatives();
        let transpose: Vec<u32> = representatives
            .iter()
            .map(|&(a, b)| orbitals.at(b, a))
            .collect();
        // What the current refiner distinguishes without any correspondence.
        let current = rank(
            &(0..orbitals.count)
                .map(|k| {
                    let (a, b) = representatives[k];
                    (orbitals.size[k], a == b, transpose[k] == k as u32)
                })
                .collect::<Vec<_>>(),
        );
        let numbers = orbitals.intersection_numbers();
        let mut colors = current.clone();
        loop {
            let signatures: Vec<_> = (0..orbitals.count)
                .map(|k| {
                    let mut entries: BTreeMap<(u32, u32), u32> = BTreeMap::new();
                    for &((i, j), p) in &numbers[k] {
                        *entries
                            .entry((colors[i as usize], colors[j as usize]))
                            .or_default() += p;
                    }
                    (
                        colors[k],
                        colors[transpose[k] as usize],
                        entries.into_iter().collect::<Vec<_>>(),
                    )
                })
                .collect();
            let refined = rank(&signatures);
            if classes(&refined) == classes(&colors) {
                break;
            }
            colors = refined;
        }
        let algebra_ns = started.elapsed().as_nanos();
        // Truth: orbits on orbitals of the normalizer in Sym(n).
        let symmetric = PermutationGroup::new(
            n,
            vec![perm(n, &[(0..n as u32).collect()]), perm(n, &[vec![0, 1]])],
        )
        .unwrap();
        let full = normalizer(&symmetric, &h, config).unwrap();
        // Median of repeated runs of the production normalizer.
        let mut samples: Vec<u128> = (0..25)
            .map(|_| {
                let started = Instant::now();
                std::hint::black_box(normalizer(&symmetric, &h, config).unwrap());
                started.elapsed().as_nanos()
            })
            .collect();
        samples.sort_unstable();
        let search_ns = samples[samples.len() / 2];
        let mut orbit: Vec<u32> = (0..orbitals.count as u32).collect();
        fn root(orbit: &mut [u32], mut c: u32) -> u32 {
            while orbit[c as usize] != c {
                orbit[c as usize] = orbit[orbit[c as usize] as usize];
                c = orbit[c as usize];
            }
            c
        }
        for x in full.group.generators() {
            for (k, &(a, b)) in representatives.iter().enumerate() {
                let image = orbitals.at(x.images()[a] as usize, x.images()[b] as usize);
                let (p, q) = (root(&mut orbit, k as u32), root(&mut orbit, image));
                if p != q {
                    orbit[p.max(q) as usize] = p.min(q);
                }
                // The lemma itself: normalizing elements preserve the colours.
                assert_eq!(colors[k], colors[image as usize], "{name}");
                assert_eq!(current[k], current[image as usize], "{name}");
            }
        }
        let truth: Vec<u32> = (0..orbitals.count as u32)
            .map(|k| root(&mut orbit, k))
            .collect();
        assert!(classes(&colors) <= classes(&truth));
        println!(
            "{:<24} {:>3} {:>12} {:>5} {:>7} {:>9} {:>6} {:>10} {:>10} {:>6}",
            name,
            n,
            h.order().to_string(),
            orbitals.count,
            classes(&current),
            classes(&colors),
            classes(&truth),
            algebra_ns,
            search_ns,
            full.stats.nodes
        );
    }
}
