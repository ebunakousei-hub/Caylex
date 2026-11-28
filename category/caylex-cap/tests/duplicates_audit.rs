//! The audit of the removal of duplicated code (2026-11-28, record §11):
//! the shared code checked against the code it replaced (8f408c8), written
//! here on the public API, element by element, in order, and error by
//! error.
//!
//! - **The search for compatible families** (`caylex_fincat::families`):
//!   8f408c8 had its own search in `Copresheaf` (every value of `0..size`
//!   at each branching node), now shared with `homsearch` and trying only
//!   the preimages of an assigned neighbour. The natural transformations
//!   (`Copresheaf::homomorphisms`, hence `Copresheaves::morphisms`), the
//!   limits and the right Kan extensions must come out as before, in the
//!   same order, at every limit around their count. (`homsearch` itself is
//!   checked against fa69d4b in `catlab_audit.rs`, in order.)
//! - **The action check** (`DeloopedGroup::extends_to_homomorphism`): the
//!   graph test of `GSets` in 8f408c8 (`|⟨(g_i, σ_i)⟩| = |G|` from the base
//!   of `G`), and the errors of `GSets::gset`, which must be those of
//!   `DeloopedGroup::action`.
//!
//! The homology of chain complexes (now `derived::homology_of_complex` in
//! release builds, and one map of classes for `H(f)` and `δ`) is checked
//! against fa69d4b by `complexes_audit.rs`.
use caylex_bsgs::PermutationGroup;
use caylex_cap::{
    CSet, Copresheaves, Error, FiniteHomSets, GSets, HasCoequalizers, HasInitialObject, NaturalMap,
};
use caylex_fincat::{Copresheaf, FinFunctor, ValidatedFinCat};
use caylex_permutation::Permutation;
use std::collections::HashMap;
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
}

// ---------------------------------------------------------------------
// The search of 8f408c8 (`caylex_fincat::copresheaf::FamilySearch`).

/// An arc: `maps[map][v_from] = v_to`.
struct Arc3 {
    from: usize,
    to: usize,
    map: usize,
}

fn old_for_each_family(
    sizes: &[usize],
    arcs: &[Arc3],
    maps: &[&[u32]],
    visit: &mut dyn FnMut(&[u32]) -> bool,
) {
    let n = sizes.len();
    let mut incident: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, arc) in arcs.iter().enumerate() {
        incident[arc.from].push(i);
        if arc.to != arc.from {
            incident[arc.to].push(i);
        }
    }
    let mut value = vec![u32::MAX; n];
    let mut trail: Vec<usize> = Vec::new();
    let assign = |value: &mut Vec<u32>, trail: &mut Vec<usize>, node: usize, v: u32| -> bool {
        let mut queue = vec![(node, v)];
        while let Some((u, v)) = queue.pop() {
            match value[u] {
                x if x == v => continue,
                u32::MAX => {
                    value[u] = v;
                    trail.push(u);
                }
                _ => return false,
            }
            for &k in &incident[u] {
                let arc = &arcs[k];
                let map = maps[arc.map];
                if arc.from == u {
                    let forced = map[v as usize];
                    if arc.to == u {
                        if forced != v {
                            return false;
                        }
                    } else {
                        queue.push((arc.to, forced));
                    }
                } else if value[arc.from] != u32::MAX && map[value[arc.from] as usize] != v {
                    return false;
                }
            }
        }
        true
    };
    let undo = |value: &mut Vec<u32>, trail: &mut Vec<usize>, mark: usize| {
        while trail.len() > mark {
            let u = trail.pop().unwrap();
            value[u] = u32::MAX;
        }
    };
    let mut stack: Vec<(usize, u32, usize)> = Vec::new();
    let mut start = 0;
    loop {
        match (start..n).find(|&u| value[u] == u32::MAX) {
            None => {
                if !visit(&value) {
                    return;
                }
            }
            Some(node) => stack.push((node, 0, trail.len())),
        }
        loop {
            let Some(&mut (node, ref mut next, mark)) = stack.last_mut() else {
                return;
            };
            let v = *next;
            if v as usize == sizes[node] {
                undo(&mut value, &mut trail, mark);
                stack.pop();
                continue;
            }
            *next += 1;
            undo(&mut value, &mut trail, mark);
            if assign(&mut value, &mut trail, node, v) {
                start = node + 1;
                break;
            }
        }
    }
}

fn old_families(sizes: &[usize], arcs: &[Arc3], maps: &[&[u32]]) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    old_for_each_family(sizes, arcs, maps, &mut |values| {
        out.push(values.to_vec());
        true
    });
    out
}

fn all_maps(x: &Copresheaf) -> Vec<&[u32]> {
    (0..x.category().morphism_count() as u32)
        .map(|f| x.map(f))
        .collect()
}

/// `Copresheaf::homomorphisms` of 8f408c8.
fn old_homomorphisms(x: &Copresheaf, y: &Copresheaf) -> Vec<Vec<Vec<u32>>> {
    let c = &**x.category();
    let objects = c.object_count();
    let mut offsets = vec![0usize];
    for a in 0..objects as u32 {
        offsets.push(offsets.last().unwrap() + x.size(a));
    }
    let nodes: Vec<usize> = (0..objects as u32)
        .flat_map(|a| std::iter::repeat_n(y.size(a), x.size(a)))
        .collect();
    let mut arcs = Vec::new();
    for &s in c.generating_set() {
        let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
        for (e, &t) in x.map(s).iter().enumerate() {
            arcs.push(Arc3 {
                from: offsets[a] + e,
                to: offsets[b] + t as usize,
                map: s as usize,
            });
        }
    }
    old_families(&nodes, &arcs, &all_maps(y))
        .into_iter()
        .map(|values| {
            (0..objects)
                .map(|a| values[offsets[a]..offsets[a + 1]].to_vec())
                .collect()
        })
        .collect()
}

/// `Copresheaf::limit` of 8f408c8.
fn old_limit(x: &Copresheaf) -> Vec<Vec<u32>> {
    let c = &**x.category();
    let arcs: Vec<Arc3> = c
        .generating_set()
        .iter()
        .map(|&s| Arc3 {
            from: c.dom(s) as usize,
            to: c.cod(s) as usize,
            map: s as usize,
        })
        .collect();
    old_families(x.sizes(), &arcs, &all_maps(x))
}

/// `Copresheaf::right_kan` of 8f408c8: the sizes, the maps and the counit.
type Kan = (Vec<usize>, Vec<Vec<u32>>, Vec<Vec<u32>>);

fn old_right_kan(x: &Copresheaf, along: &FinFunctor) -> Kan {
    let (c, d) = (&**x.category(), &**along.target());
    // The nodes `(a, g: e → F a)` of each `(e ↓ F)`, ordered by `a`, then
    // by the position of `g` in `leaving(e)`.
    let nodes: Vec<Vec<(u32, u32)>> = (0..d.object_count() as u32)
        .map(|e| {
            let mut keyed = Vec::new();
            for (slot, &g) in d.leaving(e).iter().enumerate() {
                for a in 0..c.object_count() as u32 {
                    if along.object(a) == d.cod(g) {
                        keyed.push((a, slot, g));
                    }
                }
            }
            keyed.sort_unstable();
            keyed.into_iter().map(|(a, _, g)| (a, g)).collect()
        })
        .collect();
    let index: Vec<HashMap<(u32, u32), usize>> = nodes
        .iter()
        .map(|list| list.iter().enumerate().map(|(i, &n)| (n, i)).collect())
        .collect();
    let families_of: Vec<Vec<Vec<u32>>> = (0..d.object_count())
        .map(|e| {
            let sizes: Vec<usize> = nodes[e].iter().map(|&(a, _)| x.size(a)).collect();
            let mut arcs = Vec::new();
            for (from, &(a, g)) in nodes[e].iter().enumerate() {
                for &s in c.generators_leaving(a) {
                    let next = d.then(g, along.morphism(s)).unwrap();
                    arcs.push(Arc3 {
                        from,
                        to: index[e][&(c.cod(s), next)],
                        map: s as usize,
                    });
                }
            }
            old_families(&sizes, &arcs, &all_maps(x))
        })
        .collect();
    let maps = (0..d.morphism_count() as u32)
        .map(|h| {
            let (e, e2) = (d.dom(h) as usize, d.cod(h) as usize);
            let pull: Vec<usize> = nodes[e2]
                .iter()
                .map(|&(a, g2)| index[e][&(a, d.then(h, g2).unwrap())])
                .collect();
            families_of[e]
                .iter()
                .map(|family| {
                    let y: Vec<u32> = pull.iter().map(|&i| family[i]).collect();
                    families_of[e2].binary_search(&y).unwrap() as u32
                })
                .collect()
        })
        .collect();
    let counit = (0..c.object_count() as u32)
        .map(|a| {
            let e = along.object(a) as usize;
            let node = index[e][&(a, d.identity(e as u32))];
            families_of[e].iter().map(|f| f[node]).collect()
        })
        .collect();
    (families_of.iter().map(Vec::len).collect(), maps, counit)
}

// ---------------------------------------------------------------------
// Schemas and random `C`-sets (as in `catlab_audit.rs`).

/// `E ⇉ V`: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`.
fn graphs() -> Arc<ValidatedFinCat> {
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

/// Reflexive graphs: `0 = id_E`, `1 = id_V`, `2 = src`, `3 = tgt`, `4 =
/// refl`, `5 = src ; refl`, `6 = tgt ; refl`, with `refl ; src = refl ; tgt
/// = id_V`.
fn reflexive_graphs() -> Arc<ValidatedFinCat> {
    let (dom, cod) = (vec![0, 1, 0, 0, 1, 0, 0], vec![0, 1, 1, 1, 0, 0, 0]);
    let (d, k) = (dom.clone(), cod.clone());
    Arc::new(
        ValidatedFinCat::from_fn(2, dom, cod, vec![0, 1], move |f, g| {
            if k[f as usize] != d[g as usize] {
                return None;
            }
            Some(match (f, g) {
                (0 | 1, g) => g,
                (f, 0 | 1) => f,
                (2, 4) => 5,
                (3, 4) => 6,
                (4, 2 | 3) => 1,
                (4, 5 | 6) => 4,
                (5, 2 | 3) => 2,
                (6, 2 | 3) => 3,
                (5, _) => 5,
                (6, _) => 6,
                _ => unreachable!("not composable"),
            })
        })
        .unwrap(),
    )
}

/// `B(Z/n)`.
fn cyclic(n: u32) -> Arc<ValidatedFinCat> {
    let table: Vec<Vec<u32>> = (0..n)
        .map(|a| (0..n).map(|b| (a + b) % n).collect())
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 0).unwrap())
}

/// The monoid `T_2` of all maps `{0, 1} → {0, 1}`.
fn t2() -> Arc<ValidatedFinCat> {
    let decode = |a: u32| [a / 2, a % 2];
    let table: Vec<Vec<u32>> = (0..4)
        .map(|a| {
            (0..4)
                .map(|b| {
                    let (phi, psi) = (decode(a), decode(b));
                    2 * psi[phi[0] as usize] + psi[phi[1] as usize]
                })
                .collect()
        })
        .collect();
    Arc::new(ValidatedFinCat::monoid(&table, 1).unwrap())
}

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a <= b).unwrap())
}

fn discrete(n: usize) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, |a, b| a == b).unwrap())
}

fn schemas() -> Vec<(&'static str, Arc<ValidatedFinCat>)> {
    vec![
        ("graphs", graphs()),
        ("reflexive graphs", reflexive_graphs()),
        ("Z/3", cyclic(3)),
        ("Z/4", cyclic(4)),
        ("T_2", t2()),
        ("chain", chain(3)),
        ("discrete", discrete(2)),
    ]
}

/// `C(a, d)` for every `a`, `d`, in increasing order.
fn homs(c: &ValidatedFinCat) -> Vec<Vec<Vec<u32>>> {
    let o = c.object_count();
    let mut hom = vec![vec![Vec::new(); o]; o];
    for a in 0..o as u32 {
        for &g in c.leaving(a) {
            hom[a as usize][c.cod(g) as usize].push(g);
        }
    }
    hom
}

/// The free `C`-set on `counts[a]` generators at each `a`.
fn free(c: &Arc<ValidatedFinCat>, counts: &[usize]) -> CSet {
    let hom = homs(c);
    let o = c.object_count();
    let mut position = vec![0u32; c.morphism_count()];
    for row in &hom {
        for list in row {
            for (i, &g) in list.iter().enumerate() {
                position[g as usize] = i as u32;
            }
        }
    }
    let mut offset = vec![vec![0usize; o]; o];
    let mut sizes = vec![0usize; o];
    for (a, &count) in counts.iter().enumerate() {
        offset[a].copy_from_slice(&sizes);
        for (size, list) in sizes.iter_mut().zip(&hom[a]) {
            *size += count * list.len();
        }
    }
    let maps = (0..c.morphism_count() as u32)
        .map(|f| {
            let (d, e) = (c.dom(f) as usize, c.cod(f) as usize);
            let mut images = Vec::with_capacity(sizes[d]);
            for a in 0..o {
                let m = hom[a][e].len();
                for j in 0..counts[a] {
                    for &g in &hom[a][d] {
                        let h = c.then(g, f).unwrap();
                        images.push((offset[a][e] + j * m + position[h as usize] as usize) as u32);
                    }
                }
            }
            images
        })
        .collect();
    Arc::new(Copresheaf::new(Arc::clone(c), sizes, maps).unwrap())
}

/// The natural map `free(counts) → y` sending the `j`-th generator at `a`
/// to `choice[a][j]`.
fn from_free(
    c: &Arc<ValidatedFinCat>,
    counts: &[usize],
    y: &CSet,
    choice: &[Vec<u32>],
) -> NaturalMap {
    let hom = homs(c);
    let x = free(c, counts);
    let components = (0..c.object_count())
        .map(|d| {
            let mut component = Vec::new();
            for (a, generators) in choice.iter().enumerate() {
                for &image in &generators[..counts[a]] {
                    for &g in &hom[a][d] {
                        component.push(y.map(g)[image as usize]);
                    }
                }
            }
            component
        })
        .collect();
    NaturalMap::new(x, Arc::clone(y), components).unwrap()
}

/// A free `C`-set on a few generators, divided by a few random relations.
fn random_cset(
    c: &Arc<ValidatedFinCat>,
    rng: &mut Rng,
    generators: usize,
    relations: usize,
) -> CSet {
    let o = c.object_count();
    let mut counts = vec![0usize; o];
    for _ in 0..generators {
        counts[rng.below(o) as usize] += 1;
    }
    let f = free(c, &counts);
    let mut rel_counts = vec![0usize; o];
    let mut left = vec![Vec::new(); o];
    let mut right = vec![Vec::new(); o];
    for _ in 0..relations {
        let a = rng.below(o) as usize;
        if f.size(a as u32) == 0 {
            continue;
        }
        rel_counts[a] += 1;
        left[a].push(rng.below(f.size(a as u32)));
        right[a].push(rng.below(f.size(a as u32)));
    }
    let cat = Copresheaves::new(Arc::clone(c));
    let p = from_free(c, &rel_counts, &f, &left);
    let q = from_free(c, &rel_counts, &f, &right);
    cat.coequalizer(&[p, q]).unwrap().vertex
}

/// `count` random `C`-sets, the first empty, each with at most `most`
/// elements.
fn samples(c: &Arc<ValidatedFinCat>, rng: &mut Rng, count: usize, most: usize) -> Vec<CSet> {
    let cat = Copresheaves::new(Arc::clone(c));
    let mut out = vec![cat.initial_object().unwrap()];
    while out.len() < count {
        let generators = 1 + rng.below(4) as usize;
        let relations = rng.below(4) as usize;
        let x = random_cset(c, rng, generators, relations);
        if x.sizes().iter().sum::<usize>() <= most {
            out.push(x);
        }
    }
    out
}

// ---------------------------------------------------------------------
// The searches.

/// Natural transformations: `Copresheaf::homomorphisms` and
/// `Copresheaves::morphisms` as in 8f408c8, in order, and the limit error
/// exactly above the count.
#[test]
fn homomorphisms_agree_with_8f408c8() {
    let mut rng = Rng(0x5eed_0011);
    let mut compared = 0usize;
    let mut maps = 0usize;
    for (name, c) in schemas() {
        let cat = Copresheaves::new(Arc::clone(&c));
        let xs = samples(&c, &mut rng, 7, 7);
        for x in &xs {
            for y in &xs {
                let old = old_homomorphisms(x, y);
                assert_eq!(x.homomorphisms(y, LIMIT).unwrap(), old, "{name}");
                let listed: Vec<Vec<Vec<u32>>> = cat
                    .morphisms(x, y, LIMIT)
                    .unwrap()
                    .iter()
                    .map(|m| m.components().to_vec())
                    .collect();
                assert_eq!(listed, old, "{name}: Copresheaves::morphisms");
                let count = old.len();
                assert_eq!(x.homomorphisms(y, count).unwrap(), old, "{name}");
                if count > 0 {
                    assert_eq!(
                        x.homomorphisms(y, count - 1).unwrap_err(),
                        caylex_fincat::Error::LimitExceeded {
                            what: "natural transformations",
                            limit: count - 1,
                        },
                        "{name}"
                    );
                    assert_eq!(
                        cat.morphisms(x, y, count - 1).unwrap_err(),
                        Error::LimitExceeded { limit: count - 1 },
                        "{name}"
                    );
                }
                compared += 1;
                maps += count;
            }
        }
    }
    assert!(
        compared > 300 && maps > 600,
        "{compared} pairs, {maps} maps"
    );
}

/// A random graph (`E ⇉ V`) with `e` edges on `v ≥ 1` vertices.
fn random_graph(c: &Arc<ValidatedFinCat>, rng: &mut Rng, e: usize, v: usize) -> CSet {
    let (s, t) = (0..e).map(|_| (rng.below(v), rng.below(v))).unzip();
    Arc::new(Copresheaf::extend(Arc::clone(c), vec![e, v], &[2, 3], vec![s, t]).unwrap())
}

/// The same on larger graphs, where the order of the elements matters: the
/// edges are not in the order a search from the first edge along shared
/// vertices would meet them, so a search in another order of the elements
/// lists the maps in another order.
#[test]
fn homomorphisms_of_larger_graphs_agree_with_8f408c8() {
    let mut rng = Rng(0x5eed_0015);
    let c = graphs();
    let mut maps = 0usize;
    for _ in 0..40 {
        let (e, v) = (2 + rng.below(4) as usize, 1 + rng.below(5) as usize);
        let x = random_graph(&c, &mut rng, e, v);
        let (e, v) = (1 + rng.below(6) as usize, 1 + rng.below(4) as usize);
        let y = random_graph(&c, &mut rng, e, v);
        let old = old_homomorphisms(&x, &y);
        assert_eq!(x.homomorphisms(&y, LIMIT).unwrap(), old);
        maps += old.len();
    }
    assert!(maps > 1000, "{maps} maps");
}

/// Limits: `Copresheaf::limit` as in 8f408c8, in order (increasing
/// lexicographic order), and the limit error.
#[test]
fn limits_agree_with_8f408c8() {
    let mut rng = Rng(0x5eed_0012);
    for (name, c) in schemas() {
        for x in samples(&c, &mut rng, 12, 10) {
            let old = old_limit(&x);
            assert!(old.windows(2).all(|w| w[0] < w[1]), "{name}: sorted");
            assert_eq!(x.limit(LIMIT).unwrap(), old, "{name}");
            if let Some(below) = old.len().checked_sub(1) {
                assert_eq!(
                    x.limit(below).unwrap_err(),
                    caylex_fincat::Error::LimitExceeded {
                        what: "compatible families",
                        limit: below,
                    },
                    "{name}"
                );
            }
        }
    }
}

/// `Π_F`: the sets, the maps and the counit of `Copresheaf::right_kan` as
/// in 8f408c8.
#[test]
fn right_kan_extensions_agree_with_8f408c8() {
    let mut rng = Rng(0x5eed_0013);
    let g = graphs();
    let r = reflexive_graphs();
    let point = discrete(1);
    let vertex = FinFunctor::new(Arc::clone(&point), Arc::clone(&g), vec![1], vec![1]).unwrap();
    let bang = FinFunctor::new(Arc::clone(&g), Arc::clone(&point), vec![0, 0], vec![0; 4]).unwrap();
    let forget =
        FinFunctor::new(Arc::clone(&g), Arc::clone(&r), vec![0, 1], vec![0, 1, 2, 3]).unwrap();
    let mod2 = FinFunctor::new(cyclic(4), cyclic(2), vec![0], vec![0, 1, 0, 1]).unwrap();
    let (c2, c3) = (chain(2), chain(3));
    let ends = (0..c2.morphism_count() as u32)
        .map(|f| {
            let (a, b) = ([0, 2][c2.dom(f) as usize], [0, 2][c2.cod(f) as usize]);
            *c3.leaving(a).iter().find(|&&h| c3.cod(h) == b).unwrap()
        })
        .collect();
    let chain_end = FinFunctor::new(c2, c3, vec![0, 2], ends).unwrap();
    let mut compared = 0;
    for (name, f) in [
        ("V", vertex),
        ("!", bang),
        ("forget", forget),
        ("mod 2", mod2),
        ("chain", chain_end),
    ] {
        for x in samples(f.source(), &mut rng, 8, 6) {
            let (sizes, maps, counit) = old_right_kan(&x, &f);
            let (pi, new_counit) = x.right_kan(&f, LIMIT).unwrap();
            assert_eq!(pi.sizes(), &sizes[..], "{name}");
            for (h, map) in maps.iter().enumerate() {
                assert_eq!(pi.map(h as u32), &map[..], "{name}: map {h}");
            }
            assert_eq!(new_counit, counit, "{name}");
            if let Some(&most) = sizes.iter().max() {
                if most > 0 {
                    assert!(matches!(
                        x.right_kan(&f, most - 1),
                        Err(caylex_fincat::Error::LimitExceeded { .. })
                    ));
                }
            }
            compared += 1;
        }
    }
    assert_eq!(compared, 40);
}

// ---------------------------------------------------------------------
// The action check.

/// The test of `GSets::gset` in 8f408c8: `|⟨(g_i, σ_i)⟩| = |G|`, the graph
/// from the base of `G`.
fn old_is_action(g: &GSets, size: usize, images: &[Permutation]) -> bool {
    let group = g.group();
    let n = group.degree();
    let pairs = group
        .generators()
        .iter()
        .zip(images)
        .map(|(p, x)| {
            let mut joined = p.images().to_vec();
            joined.extend(x.images().iter().map(|&y| y + n as u32));
            Permutation::new(joined).unwrap()
        })
        .collect();
    let graph = PermutationGroup::with_base(n + size, pairs, group.group().base()).unwrap();
    graph.order() == group.group().order()
}

fn random_permutation(rng: &mut Rng, size: usize) -> Permutation {
    let mut images: Vec<u32> = (0..size as u32).collect();
    for i in (1..size).rev() {
        images.swap(i, rng.below(i + 1) as usize);
    }
    Permutation::new(images).unwrap()
}

/// `extends_to_homomorphism` decides as the graph test of 8f408c8 did, and
/// `GSets::gset` fails exactly as `DeloopedGroup::action` does: on actions
/// (products of the natural action, permutation actions on cosets), on
/// random images, and on images of the wrong number or degree.
#[test]
fn action_check_agrees_with_8f408c8_and_action() {
    let cycle = |n: usize, c: &[u32]| Permutation::from_cycles(n, &[c]).unwrap();
    let groups = [
        GSets::new(3, vec![cycle(3, &[0, 1, 2]), cycle(3, &[0, 1])]).unwrap(),
        GSets::new(4, vec![cycle(4, &[0, 1, 2, 3]), cycle(4, &[0, 2])]).unwrap(),
        GSets::new(4, vec![cycle(4, &[0, 1, 2]), cycle(4, &[1, 2, 3])]).unwrap(),
        GSets::new(5, vec![cycle(5, &[0, 1, 2, 3, 4])]).unwrap(),
        GSets::new(2, vec![]).unwrap(),
    ];
    let mut rng = Rng(0x5eed_0014);
    let (mut actions, mut others) = (0, 0);
    for g in &groups {
        let k = g.group().generators().len();
        let natural = g.natural();
        let square = {
            use caylex_cap::HasDirectProducts;
            g.direct_product(&[natural.clone(), natural.clone()])
                .unwrap()
                .vertex
        };
        let mut inputs: Vec<(usize, Vec<Permutation>)> = vec![
            (natural.size(), natural.generator_images().to_vec()),
            (square.size(), square.generator_images().to_vec()),
        ];
        for size in 0..6 {
            for _ in 0..12 {
                inputs.push((
                    size,
                    (0..k).map(|_| random_permutation(&mut rng, size)).collect(),
                ));
            }
            inputs.push((size, vec![Permutation::identity(size).unwrap(); k]));
        }
        // The wrong number of images, and an image of another degree.
        inputs.push((3, vec![Permutation::identity(3).unwrap(); k + 1]));
        if k > 0 {
            let mut images = vec![Permutation::identity(3).unwrap(); k];
            images[k - 1] = Permutation::identity(4).unwrap();
            inputs.push((3, images));
        }
        for (size, images) in inputs {
            let action = g.group().action(size, images.clone());
            let gset = g.gset(size, images.clone());
            match (&action, &gset) {
                (Ok(a), Ok(b)) => {
                    assert_eq!(a.generator_images(), b.generator_images());
                    assert_eq!(a.size(), b.size());
                }
                (Err(e), Err(f)) => assert_eq!(&Error::FinCat(e.clone()), f),
                _ => panic!("action {action:?} but gset {gset:?}"),
            }
            let well_formed = images.len() == k && images.iter().all(|p| p.degree() == size);
            let decided = g.group().extends_to_homomorphism(size, &images);
            if well_formed {
                let old = old_is_action(g, size, &images);
                assert_eq!(decided.unwrap(), old);
                assert_eq!(action.is_ok(), old);
                if old {
                    actions += 1;
                } else {
                    others += 1;
                }
            } else {
                assert_eq!(decided.map(|_| ()), action.map(|_| ()));
            }
        }
    }
    assert!(
        actions > 60 && others > 60,
        "{actions} actions, {others} other images"
    );
}
