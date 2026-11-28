//! The symmetry reduction of the homomorphism search against an independent
//! answer: the automorphism groups of small graphs listed by brute force
//! (every pair of permutations of the edges and vertices that commutes with
//! source and target), the orbits of the solutions computed from those
//! lists, and the first member of each orbit in the list of
//! `homomorphisms`. Every symmetry, the constraints and initial values.
use caylex_cap::homsearch::{self, Budget, SearchOptions, Symmetry};
use caylex_cap::{CSet, Copresheaves, Error};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::HashSet;
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

/// `E ⇉ V`: objects `0 = E`, `1 = V`; morphisms `0 = id_E`, `1 = id_V`, `2
/// = src`, `3 = tgt`.
fn schema() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

fn graph(c: &Arc<ValidatedFinCat>, v: usize, edges: &[(u32, u32)]) -> CSet {
    let (s, t): (Vec<u32>, Vec<u32>) = edges.iter().copied().unzip();
    let e = edges.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(c), vec![e, v], maps).unwrap())
}

/// Every permutation of `0..n`.
fn permutations(n: usize) -> Vec<Vec<u32>> {
    fn go(prefix: &mut Vec<u32>, used: &mut Vec<bool>, out: &mut Vec<Vec<u32>>) {
        if prefix.len() == used.len() {
            out.push(prefix.clone());
            return;
        }
        for i in 0..used.len() {
            if !used[i] {
                used[i] = true;
                prefix.push(i as u32);
                go(prefix, used, out);
                prefix.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    go(&mut Vec::new(), &mut vec![false; n], &mut out);
    out
}

/// The automorphisms of a graph as `[edge permutation, vertex permutation]`,
/// by brute force.
fn automorphisms(x: &CSet) -> Vec<[Vec<u32>; 2]> {
    let (src, tgt) = (x.map(2), x.map(3));
    let mut out = Vec::new();
    for pe in permutations(x.size(0)) {
        for pv in permutations(x.size(1)) {
            let commutes = (0..x.size(0)).all(|e| {
                src[pe[e] as usize] == pv[src[e] as usize]
                    && tgt[pe[e] as usize] == pv[tgt[e] as usize]
            });
            if commutes {
                out.push([pe.clone(), pv.clone()]);
            }
        }
    }
    out
}

fn identity(x: &CSet) -> [Vec<u32>; 2] {
    [
        (0..x.size(0) as u32).collect(),
        (0..x.size(1) as u32).collect(),
    ]
}

fn inverse(p: &[u32]) -> Vec<u32> {
    let mut q = vec![0; p.len()];
    for (i, &j) in p.iter().enumerate() {
        q[j as usize] = i as u32;
    }
    q
}

/// The members of a group (pairs of permutations) fixing the marked
/// elements.
fn fixing(group: Vec<[Vec<u32>; 2]>, marked: &[(usize, u32)]) -> Vec<[Vec<u32>; 2]> {
    group
        .into_iter()
        .filter(|g| marked.iter().all(|&(c, e)| g[c][e as usize] == e))
        .collect()
}

/// The first member of each orbit, in the order of `all`, under the pairs
/// `(α, β)` acting by `h ↦ α⁻¹ ; h ; β`.
fn first_of_orbits(
    all: &[Vec<Vec<u32>>],
    domain: &[[Vec<u32>; 2]],
    range: &[[Vec<u32>; 2]],
) -> Vec<Vec<Vec<u32>>> {
    let mut seen: HashSet<Vec<Vec<u32>>> = HashSet::new();
    let mut out = Vec::new();
    for h in all {
        if seen.contains(h) {
            continue;
        }
        out.push(h.clone());
        for alpha in domain {
            for beta in range {
                let inv: Vec<Vec<u32>> = alpha.iter().map(|p| inverse(p)).collect();
                // (α⁻¹ ; h ; β)(x) = β(h(α⁻¹(x))).
                let image: Vec<Vec<u32>> = (0..2)
                    .map(|c| {
                        (0..h[c].len())
                            .map(|x| beta[c][h[c][inv[c][x] as usize] as usize])
                            .collect()
                    })
                    .collect();
                seen.insert(image);
            }
        }
    }
    out
}

fn shapes(c: &Arc<ValidatedFinCat>) -> Vec<CSet> {
    vec![
        graph(c, 2, &[(0, 1)]),
        graph(c, 3, &[(0, 1), (1, 2)]),
        graph(c, 3, &[(0, 1), (1, 2), (2, 0)]),
        graph(c, 2, &[(0, 1), (1, 0)]),
        graph(c, 3, &[]),
        graph(c, 2, &[(0, 0), (1, 1)]),
        graph(c, 3, &[(0, 1), (0, 2)]),
        graph(c, 2, &[(0, 1), (0, 1)]),
        graph(c, 4, &[(0, 1), (1, 0), (2, 3), (3, 2)]),
    ]
}

fn components(maps: &[caylex_cap::NaturalMap]) -> Vec<Vec<Vec<u32>>> {
    maps.iter().map(|m| m.components().to_vec()).collect()
}

fn check_case(graphs: &Copresheaves, x: &CSet, y: &CSet, options: &SearchOptions) {
    let all = components(&homsearch::homomorphisms(graphs, x, y, options, LIMIT).unwrap());
    let mut marked_x = Vec::new();
    let mut marked_y = Vec::new();
    for &(c, e, v) in &options.initial {
        marked_x.push((c as usize, e));
        marked_y.push((c as usize, v));
    }
    let aut_x = fixing(automorphisms(x), &marked_x);
    let aut_y = fixing(automorphisms(y), &marked_y);
    let budget = Budget::default();
    for symmetry in [Symmetry::Domain, Symmetry::Range, Symmetry::Both] {
        let (domain, range) = match symmetry {
            Symmetry::Domain => (aut_x.clone(), vec![identity(y)]),
            Symmetry::Range => (vec![identity(x)], aut_y.clone()),
            Symmetry::Both => (aut_x.clone(), aut_y.clone()),
        };
        let expected = first_of_orbits(&all, &domain, &range);
        let found = homsearch::homomorphisms_up_to(graphs, x, y, options, symmetry, &budget, LIMIT)
            .unwrap();
        assert_eq!(
            components(&found),
            expected,
            "{symmetry:?}, {options:?}, {x:?} → {y:?}"
        );
    }
}

#[test]
fn representatives_are_the_first_member_of_each_orbit() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let shapes = shapes(&c);
    let mut cases = 0;
    for x in &shapes {
        for y in &shapes {
            for options in [
                SearchOptions::default(),
                SearchOptions::monic(),
                SearchOptions::epic(),
            ] {
                check_case(&graphs, x, y, &options);
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 243);
}

#[test]
fn initial_values_restrict_the_group_to_their_stabilizer() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let shapes = shapes(&c);
    for x in &shapes {
        for y in &shapes {
            if x.size(1) == 0 || y.size(1) == 0 {
                continue;
            }
            for v in 0..y.size(1) as u32 {
                let options = SearchOptions::default().with_initial(1, 0, v);
                check_case(&graphs, x, y, &options);
            }
        }
    }
}

#[test]
fn larger_symmetric_targets() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    // Walks of length 3 in the complete symmetric digraph on 5 vertices,
    // up to its automorphisms (`Sym(5)`): the walk is determined up to the
    // symmetry by which of its four vertices coincide (consecutive ones
    // never do), and the brute-force answer counts those patterns.
    let mut both = Vec::new();
    for a in 0..5u32 {
        for b in 0..5u32 {
            if a != b {
                both.push((a, b));
            }
        }
    }
    let k5 = graph(&c, 5, &both);
    let path = graph(&c, 4, &[(0, 1), (1, 2), (2, 3)]);
    let budget = Budget::default();
    let all =
        homsearch::homomorphisms(&graphs, &path, &k5, &SearchOptions::default(), LIMIT).unwrap();
    assert_eq!(all.len(), 5 * 4 * 4 * 4);
    let reps = homsearch::homomorphisms_up_to(
        &graphs,
        &path,
        &k5,
        &SearchOptions::default(),
        Symmetry::Range,
        &budget,
        LIMIT,
    )
    .unwrap();
    // Set partitions of {0, 1, 2, 3} into blocks with no two consecutive
    // points in one block: {0}{1}{2}{3}, {02}{1}{3}, {03}{1}{2}, {0}{13}{2},
    // {02}{13}.
    assert_eq!(reps.len(), 5);
    // Up to the reversal of the path too.
    let both_ways = homsearch::homomorphisms_up_to(
        &graphs,
        &path,
        &k5,
        &SearchOptions::default(),
        Symmetry::Both,
        &budget,
        LIMIT,
    )
    .unwrap();
    assert!(both_ways.len() <= reps.len());
    // The path has no non-trivial automorphism (it is directed), so the
    // domain changes nothing.
    assert_eq!(both_ways.len(), reps.len());
}

#[test]
fn the_search_order_lists_every_element_once() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    for x in shapes(&c) {
        let order = homsearch::search_order(&graphs, &x).unwrap();
        let mut seen: Vec<(u32, u32)> = order.clone();
        seen.sort_unstable();
        let mut expected = Vec::new();
        for c in 0..2u32 {
            for e in 0..x.size(c) as u32 {
                expected.push((c, e));
            }
        }
        expected.sort_unstable();
        assert_eq!(seen, expected);
    }
}

#[test]
fn limits_and_foreign_sets_are_errors() {
    let c = schema();
    let graphs = Copresheaves::new(Arc::clone(&c));
    let x = graph(&c, 3, &[]);
    let y = graph(&c, 3, &[]);
    let budget = Budget::default();
    // `Sym(3)` on both sides: the maps from 3 points to 3 points up to
    // renaming both are the partitions of 3 points into at most 3 blocks.
    let reps = homsearch::homomorphisms_up_to(
        &graphs,
        &x,
        &y,
        &SearchOptions::default(),
        Symmetry::Both,
        &budget,
        LIMIT,
    )
    .unwrap();
    assert_eq!(reps.len(), 3);
    assert_eq!(
        homsearch::homomorphisms_up_to(
            &graphs,
            &x,
            &y,
            &SearchOptions::default(),
            Symmetry::Both,
            &budget,
            2
        ),
        Err(Error::LimitExceeded { limit: 2 })
    );
    let other =
        Arc::new(ValidatedFinCat::from_fn(1, vec![0], vec![0], vec![0], |_, _| Some(0)).unwrap());
    let foreign: CSet = Arc::new(Copresheaf::new(other, vec![2], vec![vec![0, 1]]).unwrap());
    assert!(
        homsearch::homomorphisms_up_to(
            &graphs,
            &foreign,
            &y,
            &SearchOptions::default(),
            Symmetry::Range,
            &budget,
            LIMIT
        )
        .is_err()
    );
}
