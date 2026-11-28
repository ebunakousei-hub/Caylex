//! Independent brute-force checks of the homomorphism search, its symmetry
//! reduction (`homomorphisms_up_to`) and the rewriting semantics on schemas
//! other than graphs: an idempotent, a cyclic group, a non-trivial
//! composite, the reflexive graphs (a section and loops), graphs with an
//! idempotent on the vertices, the walking isomorphism, twelve discrete
//! objects and eleven parallel arrows. The expected answers come from
//! code that shares nothing with the library but the data types: every
//! assignment of values checked for naturality at every morphism (not only
//! the generators), the automorphism groups listed as all bijections that
//! commute with every morphism, the orbits listed from those groups, and
//! the sub-`C`-sets listed as all subsets closed under every morphism.
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::rewriting::{self, MatchOptions, Rule, Semantics};
use caylex_cap::{CSet, Category, Copresheaves, Error, HasPushouts, IsomorphismTests, NaturalMap};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::HashSet;
use std::sync::Arc;

const LIMIT: usize = 1 << 20;

/// Debug builds run fewer random cases (the brute force is slow there).
const ROUNDS: usize = if cfg!(debug_assertions) { 60 } else { 300 };

/// SplitMix64.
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
    fn permutation(&mut self, n: usize) -> Vec<u32> {
        let mut p: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            p.swap(i, self.below(i + 1));
        }
        p
    }
}

/// A finite category from the ends `(dom, cod)` of its morphisms, its
/// identities and the composites `(f, g, f ; g)` of the composable pairs of
/// non-identities.
fn category(
    objects: usize,
    ends: &[(u32, u32)],
    identities: &[u32],
    composites: &[(u32, u32, u32)],
) -> Arc<ValidatedFinCat> {
    let ids = identities.to_vec();
    let table = composites.to_vec();
    Arc::new(
        ValidatedFinCat::from_fn(
            objects,
            ends.iter().map(|e| e.0).collect(),
            ends.iter().map(|e| e.1).collect(),
            identities.to_vec(),
            move |f, g| {
                if ids.contains(&f) {
                    return Some(g);
                }
                if ids.contains(&g) {
                    return Some(f);
                }
                table.iter().find(|t| t.0 == f && t.1 == g).map(|t| t.2)
            },
        )
        .unwrap(),
    )
}

fn monoid(table: &[Vec<u32>]) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::monoid(table, 0).unwrap())
}

/// A random `C`-set: random sizes up to `max` and random maps at the
/// generators, extended to composites; tried until the relations hold.
fn random_cset(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let generators = c.generating_set().to_vec();
    loop {
        let sizes: Vec<usize> = (0..c.object_count()).map(|_| rng.below(max + 1)).collect();
        let mut maps = Vec::new();
        let mut possible = true;
        for &s in &generators {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            if sizes[a] > 0 && sizes[b] == 0 {
                possible = false;
                break;
            }
            maps.push((0..sizes[a]).map(|_| rng.below(sizes[b]) as u32).collect());
        }
        if !possible {
            continue;
        }
        if let Ok(x) = Copresheaf::extend(Arc::clone(c), sizes, &generators, maps) {
            return Arc::new(x);
        }
    }
}

/// The reflexive graphs: objects `E = 0`, `V = 1`; `s, t: E → V`, `r: V →
/// E` with `r ; s = r ; t = id_V`.
fn reflexive() -> Arc<ValidatedFinCat> {
    category(
        2,
        &[(0, 0), (1, 1), (0, 1), (0, 1), (1, 0), (0, 0), (0, 0)],
        &[0, 1],
        &[
            (2, 4, 5),
            (3, 4, 6),
            (4, 2, 1),
            (4, 3, 1),
            (4, 5, 4),
            (4, 6, 4),
            (5, 2, 2),
            (5, 3, 2),
            (6, 2, 3),
            (6, 3, 3),
            (5, 5, 5),
            (5, 6, 5),
            (6, 5, 6),
            (6, 6, 6),
        ],
    )
}

/// A random reflexive graph: `v` vertices with their loops, and extra
/// edges, the edges numbered by a random permutation.
fn random_reflexive(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let v = rng.below(max.min(3) + 1);
    let extra = if v == 0 { 0 } else { rng.below(3) };
    let e = v + extra;
    let p = rng.permutation(e);
    let (mut s, mut t, mut r) = (vec![0; e], vec![0; e], vec![0; v]);
    for i in 0..e {
        let (a, b) = if i < v {
            (i as u32, i as u32)
        } else {
            (rng.below(v) as u32, rng.below(v) as u32)
        };
        s[p[i] as usize] = a;
        t[p[i] as usize] = b;
        if i < v {
            r[i] = p[i];
        }
    }
    let generators = c.generating_set().to_vec();
    let maps = generators
        .iter()
        .map(|&g| match g {
            2 => s.clone(),
            3 => t.clone(),
            4 => r.clone(),
            _ => panic!("generator {g} of the reflexive graphs"),
        })
        .collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![e, v], &generators, maps).unwrap())
}

/// The walking isomorphism `f: 0 ⇄ 1: g`.
fn walking_iso() -> Arc<ValidatedFinCat> {
    category(
        2,
        &[(0, 0), (1, 1), (0, 1), (1, 0)],
        &[0, 1],
        &[(2, 3, 0), (3, 2, 1)],
    )
}

fn random_iso(c: &Arc<ValidatedFinCat>, rng: &mut Rng, max: usize) -> CSet {
    let n = rng.below(max + 1);
    let f = rng.permutation(n);
    let mut g = vec![0; n];
    for (i, &j) in f.iter().enumerate() {
        g[j as usize] = i as u32;
    }
    let generators = c.generating_set().to_vec();
    let maps = generators
        .iter()
        .map(|&s| if s == 2 { f.clone() } else { g.clone() })
        .collect();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![n, n], &generators, maps).unwrap())
}

type Generator = fn(&Arc<ValidatedFinCat>, &mut Rng, usize) -> CSet;

/// The schemas of the checks, with a generator of their `C`-sets.
fn schemas() -> Vec<(&'static str, Arc<ValidatedFinCat>, Generator)> {
    let graphs = category(2, &[(0, 0), (1, 1), (0, 1), (0, 1)], &[0, 1], &[]);
    let idempotent = monoid(&[vec![0, 1], vec![1, 1]]);
    let cyclic = monoid(&[vec![0, 1, 2], vec![1, 2, 0], vec![2, 0, 1]]);
    // `f: 0 → 1`, `g: 1 → 2` and their composite `h = f ; g`.
    let composite = category(
        3,
        &[(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (0, 2)],
        &[0, 1, 2],
        &[(3, 4, 5)],
    );
    // Graphs with an idempotent `e` on the vertices: `s, t: E → V`, `e: V →
    // V`, and `s ; e`, `t ; e`.
    let idempotent_graphs = category(
        2,
        &[(0, 0), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (0, 1)],
        &[0, 1],
        &[(2, 4, 5), (3, 4, 6), (4, 4, 4), (5, 4, 5), (6, 4, 6)],
    );
    let discrete = {
        let ends: Vec<(u32, u32)> = (0..12).map(|i| (i, i)).collect();
        let ids: Vec<u32> = (0..12).collect();
        category(12, &ends, &ids, &[])
    };
    let parallel = {
        let mut ends = vec![(0, 0), (1, 1)];
        ends.extend(std::iter::repeat_n((0, 1), 11));
        category(2, &ends, &[0, 1], &[])
    };
    vec![
        ("graphs", graphs, random_cset as Generator),
        ("idempotent", idempotent, random_cset),
        ("Z/3", cyclic, random_cset),
        ("composite", composite, random_cset),
        ("reflexive graphs", reflexive(), random_reflexive),
        ("idempotent graphs", idempotent_graphs, random_cset),
        ("walking iso", walking_iso(), random_iso),
        ("12 discrete objects", discrete, random_cset),
        ("11 parallel arrows", parallel, random_cset),
        ("successor", successor(4), random_cset),
    ]
}

/// The monoid `{1, s, …, s^k}` with `s^{k+1} = s^k`: its `C`-sets are the
/// sets with a map whose only cycles are fixed points, reached in at most
/// `k` steps (long paths of one generator).
fn successor(k: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..=k)
        .map(|i| (0..=k).map(|j| (i + j).min(k)).collect())
        .collect();
    monoid(&table)
}

/// Naturality at every morphism.
fn natural(x: &CSet, y: &CSet, h: &[Vec<u32>]) -> bool {
    let c = x.category();
    (0..c.morphism_count() as u32).all(|f| {
        let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
        x.map(f)
            .iter()
            .enumerate()
            .all(|(e, &t)| h[b][t as usize] == y.map(f)[h[a][e] as usize])
    })
}

/// Every assignment of values (`Π |Y(c)|^{|X(c)|}` of them), if there are at
/// most `bound`.
fn assignments(x: &CSet, y: &CSet, bound: usize) -> Option<Vec<Vec<Vec<u32>>>> {
    let objects = x.sizes().len();
    let mut count: usize = 1;
    for a in 0..objects {
        for _ in 0..x.size(a as u32) {
            count = count.checked_mul(y.size(a as u32))?;
            if count > bound {
                return None;
            }
        }
    }
    if count == 0 {
        return Some(Vec::new());
    }
    let mut h: Vec<Vec<u32>> = (0..objects).map(|a| vec![0; x.size(a as u32)]).collect();
    let mut out = Vec::with_capacity(count);
    loop {
        out.push(h.clone());
        let mut carried = true;
        'next: for (a, values) in h.iter_mut().enumerate() {
            for v in values.iter_mut() {
                *v += 1;
                if (*v as usize) < y.size(a as u32) {
                    carried = false;
                    break 'next;
                }
                *v = 0;
            }
        }
        if carried {
            return Some(out);
        }
    }
}

fn injective(values: &[u32]) -> bool {
    let set: HashSet<u32> = values.iter().copied().collect();
    set.len() == values.len()
}

fn surjective(values: &[u32], size: usize) -> bool {
    let set: HashSet<u32> = values.iter().copied().collect();
    set.len() == size
}

fn satisfies(h: &[Vec<u32>], y: &CSet, options: &SearchOptions) -> bool {
    let monic = options.monic || options.iso;
    let epic = options.epic || options.iso;
    (0..h.len())
        .all(|a| (!monic || injective(&h[a])) && (!epic || surjective(&h[a], y.size(a as u32))))
        && options
            .initial
            .iter()
            .all(|&(a, e, v)| h[a as usize][e as usize] == v)
}

/// The values of `h` in the search order.
fn key(order: &[(u32, u32)], h: &[Vec<u32>]) -> Vec<u32> {
    order
        .iter()
        .map(|&(a, e)| h[a as usize][e as usize])
        .collect()
}

/// The solutions by brute force, in increasing order of their values in the
/// search order.
fn solutions(
    cs: &Copresheaves,
    x: &CSet,
    y: &CSet,
    options: &SearchOptions,
    bound: usize,
) -> Option<Vec<Vec<Vec<u32>>>> {
    let order = homsearch::search_order(cs, x).unwrap();
    let mut out: Vec<Vec<Vec<u32>>> = assignments(x, y, bound)?
        .into_iter()
        .filter(|h| natural(x, y, h) && satisfies(h, y, options))
        .collect();
    out.sort_by_key(|h| key(&order, h));
    Some(out)
}

/// Every automorphism of `x` (one permutation per object, commuting with
/// every morphism), if the bijections are at most `bound`.
fn automorphisms(x: &CSet, bound: usize) -> Option<Vec<Vec<Vec<u32>>>> {
    fn permutations(n: usize) -> Vec<Vec<u32>> {
        if n == 0 {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for p in permutations(n - 1) {
            for i in 0..n {
                let mut q = p.clone();
                q.insert(i, (n - 1) as u32);
                out.push(q);
            }
        }
        out
    }
    let objects = x.sizes().len();
    let mut count: usize = 1;
    for a in 0..objects {
        for k in 1..=x.size(a as u32) {
            count = count.checked_mul(k)?;
            if count > bound {
                return None;
            }
        }
    }
    let per: Vec<Vec<Vec<u32>>> = (0..objects)
        .map(|a| permutations(x.size(a as u32)))
        .collect();
    let mut index = vec![0usize; objects];
    let mut out = Vec::new();
    loop {
        let p: Vec<Vec<u32>> = (0..objects).map(|a| per[a][index[a]].clone()).collect();
        if natural(x, x, &p) {
            out.push(p);
        }
        let mut carried = true;
        for a in 0..objects {
            index[a] += 1;
            if index[a] < per[a].len() {
                carried = false;
                break;
            }
            index[a] = 0;
        }
        if carried {
            return Some(out);
        }
    }
}

fn inverse(p: &[u32]) -> Vec<u32> {
    let mut q = vec![0; p.len()];
    for (i, &j) in p.iter().enumerate() {
        q[j as usize] = i as u32;
    }
    q
}

/// `α⁻¹ ; h ; β`.
fn act(alpha: &[Vec<u32>], h: &[Vec<u32>], beta: &[Vec<u32>]) -> Vec<Vec<u32>> {
    (0..h.len())
        .map(|c| {
            let inv = inverse(&alpha[c]);
            (0..h[c].len())
                .map(|x| beta[c][h[c][inv[x] as usize] as usize])
                .collect()
        })
        .collect()
}

fn identity(x: &CSet) -> Vec<Vec<u32>> {
    x.sizes().iter().map(|&n| (0..n as u32).collect()).collect()
}

/// The first member of each orbit of `all` (in its order) under `domain ×
/// range`; also checks that the group keeps the solutions.
fn first_of_orbits(
    all: &[Vec<Vec<u32>>],
    domain: &[Vec<Vec<u32>>],
    range: &[Vec<Vec<u32>>],
) -> Vec<Vec<Vec<u32>>> {
    let solutions: HashSet<&Vec<Vec<u32>>> = all.iter().collect();
    let mut seen: HashSet<Vec<Vec<u32>>> = HashSet::new();
    let mut out = Vec::new();
    for h in all {
        if seen.contains(h) {
            continue;
        }
        out.push(h.clone());
        for alpha in domain {
            for beta in range {
                let image = act(alpha, h, beta);
                assert!(
                    solutions.contains(&image),
                    "the group does not keep the solutions"
                );
                seen.insert(image);
            }
        }
    }
    out
}

fn fixing(group: &[Vec<Vec<u32>>], marked: &[(u32, u32)]) -> Vec<Vec<Vec<u32>>> {
    group
        .iter()
        .filter(|g| marked.iter().all(|&(c, e)| g[c as usize][e as usize] == e))
        .cloned()
        .collect()
}

fn components(maps: &[NaturalMap]) -> Vec<Vec<Vec<u32>>> {
    maps.iter().map(|m| m.components().to_vec()).collect()
}

/// Checks `homomorphisms` and `homomorphisms_up_to` (each symmetry) on one
/// case against the brute force; `false` if the case is too large for it.
fn check_case(cs: &Copresheaves, x: &CSet, y: &CSet, options: &SearchOptions) -> bool {
    let bound = if cfg!(debug_assertions) { 4096 } else { 20_000 };
    let Some(all) = solutions(cs, x, y, options, bound) else {
        return false;
    };
    let (Some(aut_x), Some(aut_y)) = (automorphisms(x, 2000), automorphisms(y, 2000)) else {
        return false;
    };
    let found = homsearch::homomorphisms(cs, x, y, options, LIMIT).unwrap();
    assert_eq!(components(&found), all, "homomorphisms, {options:?}");
    let marked_x: Vec<(u32, u32)> = options.initial.iter().map(|&(a, e, _)| (a, e)).collect();
    let marked_y: Vec<(u32, u32)> = options.initial.iter().map(|&(a, _, v)| (a, v)).collect();
    let (aut_x, aut_y) = (fixing(&aut_x, &marked_x), fixing(&aut_y, &marked_y));
    let budget = Budget::default();
    for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
        let (domain, range) = match symmetry {
            Symmetry::Domain => (aut_x.clone(), vec![identity(y)]),
            Symmetry::Range => (vec![identity(x)], aut_y.clone()),
            Symmetry::Both => (aut_x.clone(), aut_y.clone()),
        };
        let expected = first_of_orbits(&all, &domain, &range);
        let found =
            homsearch::homomorphisms_up_to(cs, x, y, options, symmetry, &budget, LIMIT).unwrap();
        assert_eq!(
            components(&found),
            expected,
            "{symmetry:?}, {options:?}, {:?} {:?} → {:?} {:?}",
            x.sizes(),
            (0..x.category().morphism_count() as u32)
                .map(|f| x.map(f).to_vec())
                .collect::<Vec<_>>(),
            y.sizes(),
            (0..y.category().morphism_count() as u32)
                .map(|f| y.map(f).to_vec())
                .collect::<Vec<_>>(),
        );
    }
    true
}

/// Random options: the constraints, and up to three initial values (some
/// repeated or contradictory).
fn random_options(rng: &mut Rng, x: &CSet, y: &CSet) -> SearchOptions {
    let mut options = SearchOptions {
        monic: rng.below(3) == 0,
        epic: rng.below(3) == 0,
        iso: rng.below(8) == 0,
        initial: Vec::new(),
    };
    let candidates: Vec<u32> = (0..x.sizes().len() as u32)
        .filter(|&a| x.size(a) > 0 && y.size(a) > 0)
        .collect();
    if !candidates.is_empty() {
        for _ in 0..rng.below(4) {
            let a = candidates[rng.below(candidates.len())];
            let e = rng.below(x.size(a)) as u32;
            let v = rng.below(y.size(a)) as u32;
            options.initial.push((a, e, v));
            if rng.below(4) == 0 {
                options.initial.push((a, e, v));
            }
        }
    }
    options
}

#[test]
fn search_and_symmetry_against_brute_force_on_many_schemas() {
    let mut rng = Rng(0x5EED_0001);
    for (name, c, generate) in schemas() {
        let cs = Copresheaves::new(Arc::clone(&c));
        let mut checked = 0;
        for round in 0..ROUNDS {
            let max = if c.object_count() > 2 { 2 } else { 4 };
            let x = generate(&c, &mut rng, max);
            let y = generate(&c, &mut rng, max);
            let options = if round % 3 == 0 {
                SearchOptions::default()
            } else {
                random_options(&mut rng, &x, &y)
            };
            if check_case(&cs, &x, &y, &options) {
                checked += 1;
            }
            // `x` into itself: automorphisms with `iso`, and `epic` with
            // equal sizes.
            if round % 5 == 0 {
                let options = random_options(&mut rng, &x, &x);
                if check_case(&cs, &x, &x, &options) {
                    checked += 1;
                }
            }
        }
        assert!(
            checked >= ROUNDS / 2,
            "{name}: only {checked} cases checked"
        );
    }
}

/// Discrete `C`-sets on one object: the counts are known in closed form.
#[test]
fn large_symmetric_groups_on_sets() {
    let one = monoid(&[vec![0]]);
    let cs = Copresheaves::new(Arc::clone(&one));
    let set = |n: usize| -> CSet {
        Arc::new(Copresheaf::new(Arc::clone(&one), vec![n], vec![(0..n as u32).collect()]).unwrap())
    };
    let budget = Budget::default();
    let count = |x: &CSet, y: &CSet, options: SearchOptions, symmetry| {
        homsearch::homomorphisms_up_to(&cs, x, y, &options, symmetry, &budget, LIMIT)
            .unwrap()
            .len()
    };
    let (six, four) = (set(6), set(4));
    // Maps from 6 points to 4 points: up to `Sym(4)` the set partitions into
    // at most 4 blocks (1 + 31 + 90 + 65); up to `Sym(6)` the multisets of
    // size 6 from 4 values (`C(9, 6)`); up to both, the partitions of 6 into
    // at most 4 parts.
    assert_eq!(
        count(&six, &four, SearchOptions::default(), Symmetry::Range),
        187
    );
    assert_eq!(
        count(&six, &four, SearchOptions::default(), Symmetry::Domain),
        84
    );
    assert_eq!(
        count(&six, &four, SearchOptions::default(), Symmetry::Both),
        9
    );
    // Surjections: `S(6, 4)`, the multisets using every value (`C(5, 3)`),
    // the partitions of 6 into exactly 4 parts (3111, 2211).
    assert_eq!(
        count(&six, &four, SearchOptions::epic(), Symmetry::Range),
        65
    );
    assert_eq!(
        count(&six, &four, SearchOptions::epic(), Symmetry::Domain),
        10
    );
    assert_eq!(count(&six, &four, SearchOptions::epic(), Symmetry::Both), 2);
    // Injections from 4 points to 6: one up to `Sym(6)`, the 4-subsets up to
    // `Sym(4)`.
    assert_eq!(
        count(&four, &six, SearchOptions::monic(), Symmetry::Range),
        1
    );
    assert_eq!(
        count(&four, &six, SearchOptions::monic(), Symmetry::Domain),
        15
    );
    assert_eq!(
        count(&four, &six, SearchOptions::monic(), Symmetry::Both),
        1
    );
    // Bijections of 6 points: one orbit under each side.
    for symmetry in [Symmetry::Range, Symmetry::Domain, Symmetry::Both] {
        assert_eq!(count(&six, &six, SearchOptions::iso(), symmetry), 1);
    }
    // With `h(0) = 0` the groups are the stabilizers (`Sym(5)` on the other
    // points of each side): checked against the brute force.
    let options = SearchOptions::default().with_initial(0, 0, 0);
    assert!(check_case(&cs, &six, &four, &options) || cfg!(debug_assertions));
    // `Sym(7)` (5040 elements) on the domain: the orbit keys rather than
    // the elements. Maps from 7 points to 3: `S(7, 1) + S(7, 2) + S(7, 3)`
    // up to `Sym(3)`, the multisets `C(9, 2)` up to `Sym(7)`, the partitions
    // of 7 into at most 3 parts up to both.
    let (seven, three) = (set(7), set(3));
    for (symmetry, expected) in [
        (Symmetry::Range, 1 + 63 + 301),
        (Symmetry::Domain, 36),
        (Symmetry::Both, 8),
    ] {
        assert_eq!(
            count(&seven, &three, SearchOptions::default(), symmetry),
            expected
        );
    }
}

/// Empty `C`-sets, objects with no element, and unsatisfiable initial
/// values.
#[test]
fn empty_sets_and_unsatisfiable_problems() {
    let budget = Budget::default();
    for (_, c, _) in schemas() {
        let cs = Copresheaves::new(Arc::clone(&c));
        let objects = c.object_count();
        let empty: CSet = Arc::new(
            Copresheaf::extend(
                Arc::clone(&c),
                vec![0; objects],
                c.generating_set(),
                vec![Vec::new(); c.generating_set().len()],
            )
            .unwrap(),
        );
        let mut rng = Rng(7);
        let y = loop {
            let y = random_cset(&c, &mut rng, 2);
            if y.sizes().iter().any(|&n| n > 0) {
                break y;
            }
        };
        for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
            for options in [
                SearchOptions::default(),
                SearchOptions::monic(),
                SearchOptions::epic(),
                SearchOptions::iso(),
            ] {
                // The empty map out of the empty `C`-set: one, unless
                // surjectivity onto a non-empty one is asked.
                let up_to =
                    homsearch::homomorphisms_up_to(&cs, &empty, &y, &options, symmetry, &budget, 8)
                        .unwrap();
                let all = homsearch::homomorphisms(&cs, &empty, &y, &options, 8).unwrap();
                let expected = usize::from(!(options.epic || options.iso));
                assert_eq!((up_to.len(), all.len()), (expected, expected));
                // Into the empty `C`-set: none from a non-empty one.
                let into =
                    homsearch::homomorphisms_up_to(&cs, &y, &empty, &options, symmetry, &budget, 8)
                        .unwrap();
                assert!(into.is_empty());
                // Empty to empty: the empty map, the only one.
                let both = homsearch::homomorphisms_up_to(
                    &cs, &empty, &empty, &options, symmetry, &budget, 8,
                )
                .unwrap();
                assert_eq!(both.len(), 1);
            }
            // Contradictory initial values, and out-of-range ones.
            let (a, _) = y.sizes().iter().enumerate().find(|&(_, &n)| n > 0).unwrap();
            let options = SearchOptions::default()
                .with_initial(a as u32, 0, 0)
                .with_initial(a as u32, 0, y.size(a as u32) as u32 - 1);
            let found =
                homsearch::homomorphisms_up_to(&cs, &y, &y, &options, symmetry, &budget, LIMIT)
                    .unwrap();
            if y.size(a as u32) > 1 {
                assert!(found.is_empty());
            } else {
                assert!(!found.is_empty());
            }
            let options = SearchOptions::default().with_initial(a as u32, 0, 99);
            assert!(matches!(
                homsearch::homomorphisms_up_to(&cs, &y, &y, &options, symmetry, &budget, LIMIT),
                Err(Error::OutOfRange { .. })
            ));
            let options = SearchOptions::default().with_initial(objects as u32, 0, 0);
            assert!(matches!(
                homsearch::homomorphisms_up_to(&cs, &y, &y, &options, symmetry, &budget, LIMIT),
                Err(Error::OutOfRange { .. })
            ));
        }
    }
}

/// The category with no object: one `C`-set, with one map to itself.
#[test]
fn the_empty_category() {
    let Ok(c) = ValidatedFinCat::from_fn(0, vec![], vec![], vec![], |_, _| None) else {
        return;
    };
    let c = Arc::new(c);
    let cs = Copresheaves::new(Arc::clone(&c));
    let x: CSet = Arc::new(Copresheaf::new(Arc::clone(&c), vec![], vec![]).unwrap());
    let budget = Budget::default();
    for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
        let found = homsearch::homomorphisms_up_to(
            &cs,
            &x,
            &x,
            &SearchOptions::iso(),
            symmetry,
            &budget,
            LIMIT,
        )
        .unwrap();
        assert_eq!(found.len(), 1);
    }
    assert_eq!(homsearch::search_order(&cs, &x).unwrap(), vec![]);
}

// ---------------------------------------------------------------------
// Rewriting.

/// Every sub-`C`-set of `x` (closed under every morphism), as marks.
fn sub_csets(x: &CSet) -> Vec<Vec<Vec<bool>>> {
    let c = x.category();
    let sizes = x.sizes();
    let total: usize = sizes.iter().sum();
    assert!(total <= 16);
    let mut out = Vec::new();
    for mask in 0u32..1 << total {
        let mut marks = Vec::new();
        let mut bit = 0;
        for &n in sizes {
            marks.push(
                (0..n)
                    .map(|i| mask >> (bit + i) & 1 == 1)
                    .collect::<Vec<bool>>(),
            );
            bit += n;
        }
        if closed(x, &marks, c) {
            out.push(marks);
        }
    }
    out
}

fn closed(x: &CSet, marks: &[Vec<bool>], c: &ValidatedFinCat) -> bool {
    (0..c.morphism_count() as u32).all(|f| {
        let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
        x.map(f)
            .iter()
            .enumerate()
            .all(|(e, &t)| !marks[a][e] || marks[b][t as usize])
    })
}

/// The sub-`C`-set on closed marks, with its inclusion (built here, not by
/// the library).
fn part(x: &CSet, marks: &[Vec<bool>]) -> NaturalMap {
    let c = x.category();
    let elements: Vec<Vec<u32>> = marks
        .iter()
        .map(|m| (0..m.len() as u32).filter(|&e| m[e as usize]).collect())
        .collect();
    let position = |a: usize, e: u32| elements[a].iter().position(|&g| g == e).unwrap() as u32;
    let maps = (0..c.morphism_count() as u32)
        .map(|f| {
            let (a, b) = (c.dom(f) as usize, c.cod(f) as usize);
            elements[a]
                .iter()
                .map(|&e| position(b, x.map(f)[e as usize]))
                .collect()
        })
        .collect();
    let sizes = elements.iter().map(Vec::len).collect();
    let sub: CSet = Arc::new(Copresheaf::new(Arc::clone(c), sizes, maps).unwrap());
    NaturalMap::new(sub, Arc::clone(x), elements).unwrap()
}

fn image(f: &NaturalMap) -> Vec<Vec<bool>> {
    f.components()
        .iter()
        .enumerate()
        .map(|(a, images)| {
            let mut out = vec![false; f.range().size(a as u32)];
            for &g in images {
                out[g as usize] = true;
            }
            out
        })
        .collect()
}

fn inside(a: &[Vec<bool>], b: &[Vec<bool>]) -> bool {
    a.iter()
        .zip(b)
        .all(|(a, b)| a.iter().zip(b).all(|(&x, &y)| !x || y))
}

/// The preimage of marks under a natural map.
fn preimage(f: &NaturalMap, marks: &[Vec<bool>]) -> Vec<Vec<bool>> {
    f.components()
        .iter()
        .enumerate()
        .map(|(a, images)| images.iter().map(|&g| marks[a][g as usize]).collect())
        .collect()
}

/// A random rule: a random `L`, `K` a random sub-`C`-set of it, `R` a random
/// `C`-set with a random natural map from `K` (or `K` itself).
fn random_rule(cs: &Copresheaves, generate: Generator, rng: &mut Rng, max: usize) -> Option<Rule> {
    let c = cs.category();
    let l = generate(c, rng, max);
    let subs = sub_csets(&l);
    let k = part(&l, &subs[rng.below(subs.len())]);
    let kk = Arc::clone(k.source());
    let r = if rng.below(3) == 0 {
        cs.identity_morphism(&kk)
    } else {
        let target = generate(c, rng, max);
        let maps = solutions(cs, &kk, &target, &SearchOptions::default(), 4096)?;
        if maps.is_empty() {
            return None;
        }
        let h = maps[rng.below(maps.len())].clone();
        NaturalMap::new(kk, target, h).unwrap()
    };
    Some(Rule::new(cs, k, r).unwrap())
}

fn deleted(rule: &Rule) -> Vec<Vec<bool>> {
    image(rule.left())
        .into_iter()
        .map(|m| m.into_iter().map(|kept| !kept).collect())
        .collect()
}

/// The gluing conditions by definition: identification, and `G ∖ m(L ∖
/// l(K))` closed under every morphism.
fn gluing(rule: &Rule, m: &NaturalMap) -> bool {
    let gone = deleted(rule);
    let h = m.components();
    let identification = (0..h.len()).all(|a| {
        (0..h[a].len()).all(|x| {
            (0..h[a].len()).all(|y| x == y || h[a][x] != h[a][y] || (!gone[a][x] && !gone[a][y]))
        })
    });
    let g = m.range();
    let rest: Vec<Vec<bool>> = (0..h.len())
        .map(|a| {
            (0..g.size(a as u32))
                .map(|e| !(0..h[a].len()).any(|x| gone[a][x] && h[a][x] == e as u32))
                .collect()
        })
        .collect();
    identification && closed(g, &rest, g.category())
}

fn conflict(rule: &Rule, m: &NaturalMap) -> bool {
    let gone = deleted(rule);
    let h = m.components();
    (0..h.len()).any(|a| {
        (0..h[a].len())
            .any(|x| (0..h[a].len()).any(|y| h[a][x] == h[a][y] && gone[a][x] && !gone[a][y]))
    })
}

/// Whether some sub-`C`-set `S` of `G` containing `m(l(K))` makes `K → S ↪
/// G`, `K → L → G` a pushout (the pushout of `S ← K → L` maps onto `G`
/// isomorphically), by the library's pushouts.
fn has_pushout_complement(cs: &Copresheaves, rule: &Rule, m: &NaturalMap) -> bool {
    let lm = cs.pre_compose(rule.left(), m).unwrap();
    let kept = image(&lm);
    for s in sub_csets(m.range()) {
        if !inside(&kept, &s) {
            continue;
        }
        let d = part(m.range(), &s);
        // `k`: the factorization of `l ; m` through `S`.
        let k_components = lm
            .components()
            .iter()
            .enumerate()
            .map(|(a, images)| {
                images
                    .iter()
                    .map(|&g| d.components()[a].iter().position(|&e| e == g).unwrap() as u32)
                    .collect()
            })
            .collect();
        let k = NaturalMap::new(
            Arc::clone(rule.interface()),
            Arc::clone(d.source()),
            k_components,
        )
        .unwrap();
        let span = [k, rule.left().clone()];
        let cone = cs.pushout(&span).unwrap();
        let u = cs
            .universal_morphism_from_pushout(&span, &cone, &[d, m.clone()])
            .unwrap();
        if cs.is_isomorphism(&u).unwrap() {
            return true;
        }
    }
    false
}

/// The classes of `D ⊔ R₀` under `m(l κ) ~ r κ` (`κ ∈ K₀`), per object.
fn class_counts(rule: &Rule, m: &NaturalMap, d: &[Vec<bool>], r0: &[Vec<bool>]) -> Vec<usize> {
    let lm = m.components();
    let l = rule.left().components();
    let r = rule.right().components();
    (0..l.len())
        .map(|a| {
            let gn = d[a].len();
            let mut parent: Vec<usize> = (0..gn + r0[a].len()).collect();
            fn find(p: &mut [usize], mut x: usize) -> usize {
                while p[x] != x {
                    x = p[x];
                }
                x
            }
            for (kappa, &x) in l[a].iter().enumerate() {
                let g = lm[a][x as usize] as usize;
                let y = r[a][kappa] as usize;
                if d[a][g] && r0[a][y] {
                    let (u, v) = (find(&mut parent, g), find(&mut parent, gn + y));
                    parent[u] = v;
                }
            }
            (0..gn + r0[a].len())
                .filter(|&i| if i < gn { d[a][i] } else { r0[a][i - gn] })
                .filter(|&i| find(&mut parent, i) == i)
                .count()
        })
        .collect()
}

fn check_rewriting(cs: &Copresheaves, rule: &Rule, g: &CSet) -> usize {
    let pattern = rule.pattern();
    let Some(all) = solutions(cs, pattern, g, &SearchOptions::default(), 4096) else {
        return 0;
    };
    let all: Vec<NaturalMap> = all
        .into_iter()
        .map(|h| NaturalMap::new(Arc::clone(pattern), Arc::clone(g), h).unwrap())
        .collect();
    let monic_all: Vec<NaturalMap> = all
        .iter()
        .filter(|m| cs.is_monomorphism(m).unwrap())
        .cloned()
        .collect();
    for (monic, candidates) in [(false, &all), (true, &monic_all)] {
        for semantics in [Semantics::Dpo, Semantics::Sqpo, Semantics::Spo] {
            let expected: Vec<NaturalMap> = candidates
                .iter()
                .filter(|m| match semantics {
                    Semantics::Dpo => gluing(rule, m),
                    Semantics::Sqpo => !conflict(rule, m),
                    Semantics::Spo => true,
                })
                .cloned()
                .collect();
            let options = MatchOptions::new(semantics, monic);
            let found = rewriting::matches_with(cs, rule, g, &options, LIMIT).unwrap();
            assert_eq!(found, expected, "{semantics:?}, monic {monic}");
            let first = rewriting::rewrite_with(cs, rule, g, &options).unwrap();
            assert_eq!(first.map(|f| f.0), expected.first().cloned());
        }
    }
    let gone = deleted(rule);
    let kept = image(rule.left());
    for m in &all {
        // DPO: the gluing conditions are the existence of a pushout
        // complement.
        let glue = gluing(rule, m);
        assert_eq!(
            rewriting::gluing_conditions(cs, rule.left(), m)
                .unwrap()
                .is_none(),
            glue
        );
        assert_eq!(has_pushout_complement(cs, rule, m), glue);
        let lm = cs.pre_compose(rule.left(), m).unwrap();
        let mut results = Vec::new();
        if glue {
            let out = rewriting::rewrite_match(cs, rule, m).unwrap();
            check_square(cs, rule, m, &out);
            results.push(out);
        }
        // SqPO: the context is the largest sub-`C`-set avoiding the deleted
        // images, and the square is a pullback; with a conflict no
        // pullback complement among the sub-`C`-sets exists.
        let fpbc = rewriting::final_pullback_complement(cs, rule.left(), m);
        let subs = sub_csets(g);
        if conflict(rule, m) {
            assert!(matches!(fpbc, Err(Error::NotWellDefined(_))));
            assert!(subs.iter().all(|s| preimage(m, s) != kept));
        } else {
            let (k, d) = fpbc.unwrap();
            assert_eq!(cs.pre_compose(&k, &d).unwrap(), lm);
            let context = image(&d);
            assert_eq!(preimage(m, &context), kept);
            for s in &subs {
                if inside(&preimage(m, s), &kept) {
                    assert!(inside(s, &context));
                }
            }
            let out = rewriting::rewrite_match_with(cs, rule, m, Semantics::Sqpo).unwrap();
            check_square(cs, rule, m, &out);
            if let Some(dpo) = results.first() {
                assert_eq!(dpo.context_into_target, out.context_into_target);
                assert_eq!(dpo.result, out.result);
                assert_eq!(dpo.comatch, out.comatch);
            }
            results.push(out);
        }
        // SPO: the largest valid pair, `K₀` its preimage, the classes, the
        // square of partial maps.
        let spo = rewriting::rewrite_match_with(cs, rule, m, Semantics::Spo).unwrap();
        check_square(cs, rule, m, &spo);
        let d = image(&spo.context_into_target);
        let r0 = image(&spo.kept_replacement);
        let r = rule.right();
        let valid = |d: &[Vec<bool>], r0: &[Vec<bool>]| -> bool {
            let avoids = (0..gone.len()).all(|a| {
                m.components()[a]
                    .iter()
                    .enumerate()
                    .all(|(x, &e)| !gone[a][x] || !d[a][e as usize])
            });
            let agree = (0..gone.len()).all(|a| {
                lm.components()[a]
                    .iter()
                    .zip(&r.components()[a])
                    .all(|(&e, &y)| d[a][e as usize] == r0[a][y as usize])
            });
            avoids && agree
        };
        assert!(valid(&d, &r0));
        let subs_r = sub_csets(rule.replacement());
        for s in &subs {
            for t in &subs_r {
                if valid(s, t) {
                    assert!(inside(s, &d) && inside(t, &r0));
                }
            }
        }
        assert_eq!(image(&spo.kept_interface), preimage(&lm, &d));
        assert_eq!(spo.result.sizes(), class_counts(rule, m, &d, &r0));
        // The square of partial maps `m ; (G ⇀ H) = p ; (R ⇀ H)`: both are
        // defined at `x ∈ L` exactly when `x = l κ` with `κ ∈ K₀`, with
        // equal values.
        let k0 = spo.kept_interface.components();
        for a in 0..gone.len() {
            for (x, &e) in m.components()[a].iter().enumerate() {
                let left = d[a][e as usize];
                let kappa = rule.left().components()[a]
                    .iter()
                    .position(|&lx| lx == x as u32);
                let right = kappa.is_some_and(|kappa| r0[a][r.components()[a][kappa] as usize]);
                assert_eq!(left, right);
                if let Some(kappa) = kappa.filter(|_| left) {
                    let in_d = spo.context_into_target.components()[a]
                        .iter()
                        .position(|&g| g == e)
                        .unwrap();
                    let y = r.components()[a][kappa];
                    let in_r0 = spo.kept_replacement.components()[a]
                        .iter()
                        .position(|&z| z == y)
                        .unwrap();
                    assert_eq!(
                        spo.context_into_result.components()[a][in_d],
                        spo.comatch.components()[a][in_r0]
                    );
                    assert!(k0[a].contains(&(kappa as u32)));
                }
            }
        }
        if let Some(sqpo) = results.last().filter(|_| !conflict(rule, m)) {
            assert_eq!(spo.context_into_target, sqpo.context_into_target);
            assert_eq!(spo.result, sqpo.result);
            assert_eq!(spo.comatch, sqpo.comatch);
        }
    }
    all.len()
}

/// The squares of a rewrite commute, the inclusions are monic, and the
/// pushout leg and comatch cover the result.
fn check_square(cs: &Copresheaves, rule: &Rule, m: &NaturalMap, out: &rewriting::Rewrite) {
    let k0 = &out.kept_interface;
    assert!(cs.is_monomorphism(k0).unwrap());
    assert!(cs.is_monomorphism(&out.kept_replacement).unwrap());
    assert!(cs.is_monomorphism(&out.context_into_target).unwrap());
    // Left: `k ; d = k0 ; l ; m`.
    let lm = cs.pre_compose(rule.left(), m).unwrap();
    assert_eq!(
        cs.pre_compose(&out.interface_into_context, &out.context_into_target)
            .unwrap(),
        cs.pre_compose(k0, &lm).unwrap()
    );
    // Right: `k ; (D → H) = k0 ; r restricted ; comatch`.
    let r = cs.pre_compose(k0, rule.right()).unwrap();
    let r_into = NaturalMap::new(
        Arc::clone(k0.source()),
        Arc::clone(out.kept_replacement.source()),
        r.components()
            .iter()
            .enumerate()
            .map(|(a, images)| {
                images
                    .iter()
                    .map(|&y| {
                        out.kept_replacement.components()[a]
                            .iter()
                            .position(|&z| z == y)
                            .unwrap() as u32
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    assert_eq!(
        cs.pre_compose(&out.interface_into_context, &out.context_into_result)
            .unwrap(),
        cs.pre_compose(&r_into, &out.comatch).unwrap()
    );
    // The result is covered by the context and the comatch.
    for a in 0..out.result.sizes().len() {
        let mut hit = vec![false; out.result.size(a as u32)];
        for &e in out.context_into_result.components()[a]
            .iter()
            .chain(&out.comatch.components()[a])
        {
            hit[e as usize] = true;
        }
        assert!(hit.into_iter().all(|h| h));
    }
}

#[test]
fn rewriting_against_brute_force_on_many_schemas() {
    let mut rng = Rng(0x5EED_0002);
    let rounds = if cfg!(debug_assertions) { 20 } else { 80 };
    for (name, c, generate) in schemas() {
        let cs = Copresheaves::new(Arc::clone(&c));
        let max = if c.object_count() > 2 { 1 } else { 3 };
        let mut matches = 0;
        for round in 0..rounds {
            let Some(rule) = random_rule(&cs, generate, &mut rng, max) else {
                continue;
            };
            // Every third target is the pattern itself (so some matches
            // exist, the identity among them).
            let g = if round % 3 == 0 {
                Arc::clone(rule.pattern())
            } else {
                generate(&c, &mut rng, max)
            };
            matches += check_rewriting(&cs, &rule, &g);
        }
        assert!(matches > 0, "{name}: no match checked");
    }
}

/// A budget too small for the automorphism groups or the orbit keys is an
/// error, not a panic, and so are `C`-sets of another category.
#[test]
fn budgets_and_foreign_sets() {
    let one = monoid(&[vec![0]]);
    let cs = Copresheaves::new(Arc::clone(&one));
    let set = |n: usize| -> CSet {
        Arc::new(Copresheaf::new(Arc::clone(&one), vec![n], vec![(0..n as u32).collect()]).unwrap())
    };
    let (x, y) = (set(5), set(5));
    for budget in [
        Budget::default().with_node_limit(0),
        Budget::default().with_node_limit(1),
        Budget::default().with_time_limit_ms(0),
    ] {
        for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
            let out = homsearch::homomorphisms_up_to(
                &cs,
                &x,
                &y,
                &SearchOptions::default(),
                symmetry,
                &budget,
                LIMIT,
            );
            if let Ok(found) = out {
                // Within the budget: the right answer (partitions of 5).
                let expected = match symmetry {
                    Symmetry::Domain => 126,
                    Symmetry::Range => 52,
                    Symmetry::Both => 7,
                };
                assert_eq!(found.len(), expected);
            }
        }
    }
    let other = monoid(&[vec![0, 1], vec![1, 0]]);
    let foreign: CSet = Arc::new(
        Copresheaf::new(Arc::clone(&other), vec![2], vec![vec![0, 1], vec![1, 0]]).unwrap(),
    );
    for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
        for (a, b) in [(&foreign, &y), (&x, &foreign)] {
            assert_eq!(
                homsearch::homomorphisms_up_to(
                    &cs,
                    a,
                    b,
                    &SearchOptions::default(),
                    symmetry,
                    &Budget::default(),
                    LIMIT
                ),
                Err(Error::CategoryMismatch)
            );
        }
    }
}

/// Long paths of generators: the dangling elements of a deletion are
/// removed one per round when the paths are numbered upward, which makes
/// the shrinking of SqPO and SPO finish by its worklist.
#[test]
fn long_dangling_paths() {
    let n = 24u32;
    let c = successor(2 * n);
    let cs = Copresheaves::new(Arc::clone(&c));
    // Two paths `0 → 1 → … → n−1` and `n → … → 2n−1`, each ending at a
    // fixed point.
    let next: Vec<u32> = (0..2 * n)
        .map(|i| {
            if i == n - 1 || i == 2 * n - 1 {
                i
            } else {
                i + 1
            }
        })
        .collect();
    let g: CSet = Arc::new(
        Copresheaf::extend(
            Arc::clone(&c),
            vec![2 * n as usize],
            c.generating_set(),
            vec![next],
        )
        .unwrap(),
    );
    // Delete a fixed point (`K = R = ∅`), matched at the end of the first
    // path: everything on it dangles.
    let point: CSet = Arc::new(
        Copresheaf::extend(Arc::clone(&c), vec![1], c.generating_set(), vec![vec![0]]).unwrap(),
    );
    let empty: CSet = Arc::new(
        Copresheaf::extend(Arc::clone(&c), vec![0], c.generating_set(), vec![vec![]]).unwrap(),
    );
    let rule = Rule::new(
        &cs,
        NaturalMap::new(Arc::clone(&empty), Arc::clone(&point), vec![vec![]]).unwrap(),
        cs.identity_morphism(&empty),
    )
    .unwrap();
    let m = NaturalMap::new(Arc::clone(&point), Arc::clone(&g), vec![vec![n - 1]]).unwrap();
    let second: Vec<u32> = (n..2 * n).collect();
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let out = rewriting::rewrite_match_with(&cs, &rule, &m, semantics).unwrap();
        assert_eq!(out.context_into_target.components()[0], second);
        assert_eq!(out.result.sizes(), &[n as usize]);
    }
    // A rule that keeps the end of the second path and adds a loop-free
    // element mapping to it in `R`, with the conflict at the first path's
    // end: SPO deletes the first path, and `R` keeps its new element.
    let kept: CSet = point.clone();
    let two: CSet = Arc::new(
        Copresheaf::extend(
            Arc::clone(&c),
            vec![2],
            c.generating_set(),
            vec![vec![0, 0]],
        )
        .unwrap(),
    );
    let both: CSet = Arc::new(
        Copresheaf::extend(
            Arc::clone(&c),
            vec![2],
            c.generating_set(),
            vec![vec![0, 1]],
        )
        .unwrap(),
    );
    let rule = Rule::new(
        &cs,
        NaturalMap::new(Arc::clone(&kept), Arc::clone(&both), vec![vec![0]]).unwrap(),
        NaturalMap::new(Arc::clone(&kept), Arc::clone(&two), vec![vec![0]]).unwrap(),
    )
    .unwrap();
    // Both fixed points of `L` onto the end of the first path: a conflict.
    let m = NaturalMap::new(Arc::clone(&both), Arc::clone(&g), vec![vec![n - 1, n - 1]]).unwrap();
    let spo = rewriting::rewrite_match_with(&cs, &rule, &m, Semantics::Spo).unwrap();
    assert_eq!(spo.context_into_target.components()[0], second);
    assert_eq!(spo.kept_replacement.source().sizes(), &[0]);
    assert_eq!(spo.result.sizes(), &[n as usize]);
    // Without the conflict (the kept point at the second path's end, the
    // deleted one at the first's): the second path survives with the new
    // element of `R` glued to its end.
    let m = NaturalMap::new(
        Arc::clone(&both),
        Arc::clone(&g),
        vec![vec![2 * n - 1, n - 1]],
    )
    .unwrap();
    for semantics in [Semantics::Sqpo, Semantics::Spo] {
        let out = rewriting::rewrite_match_with(&cs, &rule, &m, semantics).unwrap();
        assert_eq!(out.context_into_target.components()[0], second);
        assert_eq!(out.result.sizes(), &[n as usize + 1]);
    }
}

/// A conflict whose deletion travels back and forth through `K` (by
/// elements that `r` and `m` identify), against the order in which `K` is
/// read: SPO deletes everything.
#[test]
fn spo_deletion_through_the_interface() {
    let c = successor(1);
    let cs = Copresheaves::new(Arc::clone(&c));
    let points = |n: usize| -> CSet {
        Arc::new(
            Copresheaf::extend(
                Arc::clone(&c),
                vec![n],
                c.generating_set(),
                vec![(0..n as u32).collect()],
            )
            .unwrap(),
        )
    };
    let (k, l, r, g) = (points(4), points(5), points(2), points(3));
    let rule = Rule::new(
        &cs,
        NaturalMap::new(Arc::clone(&k), Arc::clone(&l), vec![vec![0, 1, 2, 3]]).unwrap(),
        NaturalMap::new(Arc::clone(&k), Arc::clone(&r), vec![vec![0, 0, 1, 1]]).unwrap(),
    )
    .unwrap();
    // `m(l κ3) = m(x)` (the conflict), `m(l κ1) = m(l κ2)`, while `r κ0 =
    // r κ1` and `r κ2 = r κ3`: κ3 → κ2 → κ1 → κ0 lose their images in turn.
    let m = NaturalMap::new(Arc::clone(&l), Arc::clone(&g), vec![vec![0, 1, 1, 2, 2]]).unwrap();
    let spo = rewriting::rewrite_match_with(&cs, &rule, &m, Semantics::Spo).unwrap();
    assert_eq!(spo.context.sizes(), &[0]);
    assert_eq!(spo.kept_interface.source().sizes(), &[0]);
    assert_eq!(spo.kept_replacement.source().sizes(), &[0]);
    assert_eq!(spo.result.sizes(), &[0]);
    // Without the conflict (`x` alone at a new point), only `x` goes, and
    // the pushout glues the three points of `D` and the two of `R` into one
    // (`0 ~ r κ0 = r κ1 ~ 1 ~ r κ2 = r κ3 ~ 2`).
    let g = points(4);
    let m = NaturalMap::new(Arc::clone(&l), Arc::clone(&g), vec![vec![0, 1, 1, 2, 3]]).unwrap();
    let spo = rewriting::rewrite_match_with(&cs, &rule, &m, Semantics::Spo).unwrap();
    assert_eq!(spo.context.sizes(), &[3]);
    assert_eq!(spo.result.sizes(), &[1]);
}
