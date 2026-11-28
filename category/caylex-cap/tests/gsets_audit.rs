//! The audit of the category of `G`-sets (round 5): independent answers,
//! the reference algorithms of fa69d4b, and regressions.
//!
//! - **Brute force.** For small groups every element is listed, and the
//!   action of each element is found by walking the Cayley graph alongside
//!   the generators' images (`Brute`), which also checks independently that
//!   the images define a homomorphism: every edge `g → g ; g_i` must give
//!   `σ_{g;g_i} = σ_g ; σ_i`. The hom-sets (all maps tested against every
//!   element), orbits, stabilizers, fixed points, Burnside's count, the
//!   exponential's action and isomorphism (by the marks of all subgroups)
//!   are compared with the category.
//! - **Reference algorithms.** The algorithms of fa69d4b that this round
//!   replaced (the coset enumeration with a base change per coset, the orbit
//!   map through the stabilizer, lifts and colifts by listing hom-sets, the
//!   counit by straight-line programs, one graph per stabilizer), written on
//!   the public API, must give the same results, element for element.
//! - **The action check** of `gset` accepts what `DeloopedGroup::action`
//!   accepts, with the same errors, on random generator images; and the
//!   vertex of every construction (unchecked in release builds) passes it,
//!   the engine's check and the walk of `Brute`.
//! - **Adjunctions.** `Ind_K^G(1) ≅ K\G`, Frobenius reciprocity, and the
//!   transitivity of restriction (equal) and induction (isomorphic).
//! - **Regressions**, each failing (or panicking) at fa69d4b: `G`-sets of
//!   another group, lifts through huge hom-sets, a trivial subgroup of
//!   another degree, mismatched unit and counit, an index beyond `u32`.
use caylex_bsgs::PermutationGroup;
use caylex_cap::gsets::{Induction, InductionCounit, InductionUnit, Restriction};
use caylex_cap::{
    CartesianClosed, Category, Cone, Equivariant, Error, FiniteHomSets, Functor, GSet, GSets,
    HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts, HasImages,
    HasInitialObject, HasLifts, HasPushouts, HasSubobjectClassifier, HasSubobjectLattice,
    HasTerminalObject, IsomorphismTests, NaturalTransformation,
};
use caylex_permutation::Permutation;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

fn cycle(n: usize, c: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[c]).unwrap()
}

fn cycles(n: usize, cs: &[&[u32]]) -> Permutation {
    Permutation::from_cycles(n, cs).unwrap()
}

fn symmetric(n: usize) -> Vec<Permutation> {
    let all: Vec<u32> = (0..n as u32).collect();
    vec![cycle(n, &[0, 1]), cycle(n, &all)]
}

/// The quaternion group, acting on itself by right multiplication: the
/// element `s · u` (`s = ±1`, `u ∈ {1, i, j, k}`) is the point `2 u + (s <
/// 0)`.
fn quaternion() -> Vec<Permutation> {
    // `u · v = sign · w` on the units 1, i, j, k.
    let unit = |u: usize, v: usize| -> (bool, usize) {
        match (u, v) {
            (0, v) => (false, v),
            (u, 0) => (false, u),
            (u, v) if u == v => (true, 0),
            (1, 2) => (false, 3),
            (2, 3) => (false, 1),
            (3, 1) => (false, 2),
            (2, 1) => (true, 3),
            (3, 2) => (true, 1),
            (1, 3) => (true, 2),
            _ => unreachable!(),
        }
    };
    let right = |v: usize| {
        let images = (0..8u32)
            .map(|p| {
                let (u, negative) = (p as usize / 2, p % 2 == 1);
                let (sign, w) = unit(u, v);
                2 * w as u32 + u32::from(negative != sign)
            })
            .collect();
        Permutation::new(images).unwrap()
    };
    vec![right(1), right(2)]
}

/// Small groups, listed in full by the brute force: their degree and
/// generators (with a duplicate and an identity in one, and none in
/// another).
fn small_groups() -> Vec<(&'static str, usize, Vec<Permutation>)> {
    vec![
        ("S_3", 3, symmetric(3)),
        (
            "S_3, redundant generators",
            3,
            vec![
                cycle(3, &[0, 1]),
                cycle(3, &[0, 1]),
                Permutation::identity(3).unwrap(),
                cycle(3, &[0, 1, 2]),
            ],
        ),
        ("trivial, no generators", 2, vec![]),
        ("C_4", 4, vec![cycle(4, &[0, 1, 2, 3])]),
        (
            "V_4",
            4,
            vec![
                cycles(4, &[&[0, 1], &[2, 3]]),
                cycles(4, &[&[0, 2], &[1, 3]]),
            ],
        ),
        ("D_4", 4, vec![cycle(4, &[0, 1, 2, 3]), cycle(4, &[0, 2])]),
        ("A_4", 4, vec![cycle(4, &[0, 1, 2]), cycle(4, &[1, 2, 3])]),
        (
            "C_6 on 5 points",
            5,
            vec![cycles(5, &[&[0, 1, 2], &[3, 4]])],
        ),
        ("Q_8", 8, quaternion()),
        ("S_4", 4, symmetric(4)),
    ]
}

/// The elements of `G` and the action of each on a `G`-set, by a walk on
/// the Cayley graph: `σ_1 = id` and `σ_{g ; g_i} = σ_g ; σ_i`. Each edge is
/// checked, so a `Brute` exists only for images that define an action.
struct Brute {
    /// `(g, σ_g)`, in the order of the walk (which depends on `G` alone).
    elements: Vec<(Permutation, Vec<u32>)>,
    index: HashMap<Permutation, usize>,
}

impl Brute {
    fn new(g: &GSets, a: &GSet) -> Self {
        let n = g.group().degree();
        let identity = Permutation::identity(n).unwrap();
        let mut index = HashMap::from([(identity.clone(), 0usize)]);
        let mut elements = vec![(identity, (0..a.size() as u32).collect::<Vec<u32>>())];
        let mut at = 0;
        while at < elements.len() {
            for (s, sigma) in g.group().generators().iter().zip(a.generator_images()) {
                let t = elements[at].0.compose(s).unwrap();
                let tau: Vec<u32> = elements[at]
                    .1
                    .iter()
                    .map(|&x| sigma.images()[x as usize])
                    .collect();
                match index.get(&t) {
                    Some(&j) => assert_eq!(elements[j].1, tau, "not a homomorphism"),
                    None => {
                        index.insert(t.clone(), elements.len());
                        elements.push((t, tau));
                    }
                }
            }
            at += 1;
        }
        assert_eq!(
            elements.len() as u128,
            g.group().group().order().to_u128().unwrap()
        );
        Self { elements, index }
    }
    fn of(&self, g: &Permutation) -> &[u32] {
        &self.elements[self.index[g]].1
    }
    fn orbits(&self, size: usize) -> Vec<Vec<u32>> {
        let mut seen = vec![false; size];
        let mut out = Vec::new();
        for x in 0..size {
            if seen[x] {
                continue;
            }
            let orbit: BTreeSet<u32> = self.elements.iter().map(|(_, s)| s[x]).collect();
            for &y in &orbit {
                seen[y as usize] = true;
            }
            out.push(orbit.into_iter().collect());
        }
        out
    }
    fn stabilizer(&self, x: u32) -> Vec<Permutation> {
        self.elements
            .iter()
            .filter(|(_, s)| s[x as usize] == x)
            .map(|(g, _)| g.clone())
            .collect()
    }
    /// The points fixed by every element of `h` (listed in full).
    fn fixed_points(&self, h: &PermutationGroup, size: usize) -> Vec<u32> {
        let elements = h.elements(LIMIT).unwrap().unwrap();
        let actions: Vec<&[u32]> = elements.iter().map(|e| self.of(e)).collect();
        (0..size as u32)
            .filter(|&x| actions.iter().all(|s| s[x as usize] == x))
            .collect()
    }
}

/// At most this many maps are tried by [`brute_morphisms`].
const BRUTE_MAPS: u128 = 1 << 15;

/// Every map `a → b` that commutes with every element of `G` (not only the
/// generators), when there are at most `BRUTE_MAPS` maps.
fn brute_morphisms(a: &GSet, b: &GSet, ba: &Brute, bb: &Brute) -> Option<Vec<Vec<u32>>> {
    let (m, n) = (a.size(), b.size());
    let count = (n as u128).checked_pow(m as u32)?;
    if count > BRUTE_MAPS {
        return None;
    }
    let mut out = Vec::new();
    let mut f = vec![0u32; m];
    'maps: for _ in 0..count {
        let ok = ba
            .elements
            .iter()
            .zip(&bb.elements)
            .all(|((g, s), (h, t))| {
                assert_eq!(g, h);
                (0..m).all(|x| f[s[x] as usize] == t[f[x] as usize])
            });
        if ok {
            out.push(f.clone());
        }
        for d in f.iter_mut().rev() {
            *d += 1;
            if (*d as usize) < n {
                continue 'maps;
            }
            *d = 0;
        }
    }
    Some(out)
}

/// The subgroups generated by at most two elements of `G` (all subgroups
/// of the small groups here), without repeats.
fn subgroups(g: &GSets) -> Vec<PermutationGroup> {
    let n = g.group().degree();
    let elements = g.group().group().elements(LIMIT).unwrap().unwrap();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (i, x) in elements.iter().enumerate() {
        for y in &elements[i..] {
            let h = PermutationGroup::new(n, vec![x.clone(), y.clone()]).unwrap();
            let mut key: Vec<Vec<u32>> = h
                .elements(LIMIT)
                .unwrap()
                .unwrap()
                .iter()
                .map(|e| e.images().to_vec())
                .collect();
            key.sort();
            if seen.insert(key) {
                out.push(h);
            }
        }
    }
    out
}

/// Some `G`-sets of a small group: the natural one, points, the coset
/// spaces of its subgroups, and a product and a coproduct.
fn objects(g: &GSets) -> Vec<GSet> {
    let mut out = vec![g.natural(), g.trivial(1).unwrap(), g.trivial(2).unwrap()];
    for h in subgroups(g) {
        out.push(g.coset_space(&h, LIMIT).unwrap().0);
    }
    out.push(
        g.direct_product(&[g.natural(), g.natural()])
            .unwrap()
            .vertex,
    );
    out.push(
        g.coproduct(&[g.natural(), g.trivial(1).unwrap()])
            .unwrap()
            .vertex,
    );
    out
}

/// The images define an action by three independent checks: the category's
/// own (`gset`), the engine's `DeloopedGroup::action`, and the walk of
/// [`Brute`] (for small groups).
fn assert_action(g: &GSets, a: &GSet, walk: bool) {
    assert!(g.is_well_defined_object(a));
    let again = g.gset(a.size(), a.generator_images().to_vec()).unwrap();
    assert_eq!(&again, a);
    g.group()
        .action(a.size(), a.generator_images().to_vec())
        .unwrap();
    if walk {
        Brute::new(g, a);
    }
}

#[test]
fn brute_force_on_small_groups() {
    // Pairs of `G`-sets whose hom-sets were listed by brute force, the maps
    // found, and the isomorphic pairs.
    let (mut pairs, mut found, mut isomorphic) = (0, 0, 0);
    for (name, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let objects = objects(&g);
        let brutes: Vec<Brute> = objects.iter().map(|a| Brute::new(&g, a)).collect();
        let subgroups = subgroups(&g);
        for (a, ba) in objects.iter().zip(&brutes) {
            assert_action(&g, a, false);
            // Orbits.
            assert_eq!(g.orbits(a).unwrap(), ba.orbits(a.size()), "{name}");
            assert_eq!(
                g.burnside_orbit_count(a, LIMIT).unwrap(),
                ba.orbits(a.size()).len(),
                "{name}"
            );
            // Burnside's count by brute force.
            let fixed: usize = ba
                .elements
                .iter()
                .map(|(_, s)| {
                    s.iter()
                        .enumerate()
                        .filter(|&(x, &y)| y as usize == x)
                        .count()
                })
                .sum();
            assert_eq!(fixed % ba.elements.len(), 0);
            assert_eq!(fixed / ba.elements.len(), ba.orbits(a.size()).len());
            // Stabilizers: the same subgroup, and the orbit–stabilizer
            // theorem.
            for x in 0..a.size() as u32 {
                let stab = g.stabilizer(a, x).unwrap();
                let brute = ba.stabilizer(x);
                assert_eq!(stab.order().to_u128().unwrap(), brute.len() as u128);
                assert!(brute.iter().all(|e| stab.contains(e).unwrap()));
            }
            // Fixed points of every subgroup.
            for h in &subgroups {
                assert_eq!(
                    g.fixed_points(a, h).unwrap(),
                    ba.fixed_points(h, a.size()),
                    "{name}"
                );
            }
            // The action of every element.
            for (e, s) in &ba.elements {
                assert_eq!(g.act(a, e).unwrap().images(), &s[..]);
            }
        }
        // Hom-sets: the same maps, in the documented order (the values on
        // the least points of the orbits, lexicographically). Isomorphism,
        // against the marks of all subgroups (two finite `G`-sets are
        // isomorphic iff their marks agree, Burnside; from my knowledge of
        // it).
        let marks: Vec<Vec<usize>> = objects
            .iter()
            .zip(&brutes)
            .map(|(x, bx)| {
                subgroups
                    .iter()
                    .map(|h| bx.fixed_points(h, x.size()).len())
                    .collect()
            })
            .collect();
        for ((a, ba), marks_a) in objects.iter().zip(&brutes).zip(&marks) {
            for ((b, bb), marks_b) in objects.iter().zip(&brutes).zip(&marks) {
                let iso = g.isomorphism(a, b).unwrap();
                assert_eq!(iso.is_some(), marks_a == marks_b, "{name}");
                if let Some(f) = &iso {
                    assert!(g.is_isomorphism(f).unwrap());
                }
                isomorphic += usize::from(iso.is_some());
                let Some(brute) = brute_morphisms(a, b, ba, bb) else {
                    continue;
                };
                pairs += 1;
                found += brute.len();
                let maps: Vec<Vec<u32>> = g
                    .morphisms(a, b, LIMIT)
                    .unwrap()
                    .iter()
                    .map(|f| f.images().to_vec())
                    .collect();
                let as_set = |v: &[Vec<u32>]| v.iter().cloned().collect::<BTreeSet<_>>();
                assert_eq!(as_set(&maps), as_set(&brute), "{name}");
                assert_eq!(maps.len(), brute.len());
                let least: Vec<u32> = g.orbits(a).unwrap().iter().map(|o| o[0]).collect();
                let keys: Vec<Vec<u32>> = maps
                    .iter()
                    .map(|f| least.iter().map(|&x| f[x as usize]).collect())
                    .collect();
                assert!(keys.windows(2).all(|w| w[0] < w[1]));
                if let Some(f) = iso {
                    assert!(brute.contains(&f.images().to_vec()));
                }
            }
        }
        // `|Hom(H\G, X)| = |X^H|` for every subgroup.
        for h in &subgroups {
            let (space, _) = g.coset_space(h, LIMIT).unwrap();
            for (x, bx) in objects.iter().zip(&brutes) {
                assert_eq!(
                    g.morphisms(&space, x, LIMIT).unwrap().len(),
                    bx.fixed_points(h, x.size()).len()
                );
            }
        }
    }
    eprintln!("brute force: {pairs} hom-sets, {found} maps, {isomorphic} isomorphic pairs");
    assert!(pairs > 1000 && found > 1000 && isomorphic > 100);
}

/// `(φ · g)(x) = φ(x · g⁻¹) · g` for every element and every map, with `φ`
/// numbered as by `FinSets` (digits in base `|B|`, the first most
/// significant); and the subobjects are the unions of orbits.
#[test]
fn the_exponential_and_the_subobject_classifier_by_brute_force() {
    for (name, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let natural = g.natural();
        let two = g.trivial(2).unwrap();
        let pairs = [
            (natural.clone(), natural.clone()),
            (natural.clone(), two.clone()),
            (two.clone(), natural.clone()),
        ];
        for (a, b) in pairs {
            if (b.size() as u128).pow(a.size() as u32) > 4096 {
                continue;
            }
            let exp = g.exponential(&a, &b).unwrap();
            assert_action(&g, &exp, true);
            let (ba, bb, be) = (Brute::new(&g, &a), Brute::new(&g, &b), Brute::new(&g, &exp));
            let (m, k) = (a.size(), b.size());
            let digits = |e: usize| -> Vec<usize> {
                (0..m)
                    .map(|i| (e / k.pow((m - 1 - i) as u32)) % k)
                    .collect()
            };
            for (((ga, _), (_, sb)), (_, se)) in
                ba.elements.iter().zip(&bb.elements).zip(&be.elements)
            {
                let inverse = ba.of(&ga.inverse()).to_vec();
                for (e, &image) in se.iter().enumerate() {
                    let (phi, moved) = (digits(e), digits(image as usize));
                    for (x, &y) in moved.iter().enumerate() {
                        assert_eq!(y, sb[phi[inverse[x] as usize]] as usize, "{name}");
                    }
                }
            }
        }
        // The subobjects of `natural ⊔ 2`: `2^{orbits}`, each a union of
        // orbits.
        let sum = g.coproduct(&[natural.clone(), two]).unwrap().vertex;
        let omega = g.subobject_classifier().unwrap();
        let orbits = g.orbits(&sum).unwrap();
        let chis = g.morphisms(&sum, &omega, LIMIT).unwrap();
        assert_eq!(chis.len(), 1 << orbits.len());
        for chi in &chis {
            for orbit in &orbits {
                assert!(
                    orbit
                        .iter()
                        .all(|&x| chi.images()[x as usize] == chi.images()[orbit[0] as usize])
                );
            }
            let m = g.subobject(chi).unwrap();
            assert_action(&g, m.source(), true);
            assert_eq!(g.classifying_morphism(&m).unwrap(), *chi);
        }
    }
}

/// The vertices of every construction define actions, by the three checks
/// of [`assert_action`] (release builds do not check them when they are
/// built).
#[test]
fn every_construction_is_an_action() {
    for (_, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let natural = g.natural();
        let pairs = g
            .direct_product(&[natural.clone(), natural.clone()])
            .unwrap();
        let legs = pairs.legs.clone();
        let mut vertices = vec![
            pairs.vertex.clone(),
            g.coproduct(&[natural.clone(), pairs.vertex.clone()])
                .unwrap()
                .vertex,
            g.equalizer(&legs).unwrap().vertex,
            g.coequalizer(&legs).unwrap().vertex,
            g.fiber_product(&[legs[0].clone(), legs[1].clone()])
                .unwrap()
                .vertex,
            g.pushout(&legs).unwrap().vertex,
            g.image_factorization(&legs[0]).unwrap().image,
            g.exponential(&natural, &g.trivial(2).unwrap()).unwrap(),
            g.exponential(&g.trivial(2).unwrap(), &natural).unwrap(),
            g.orbit_map(&pairs.vertex, 1, LIMIT)
                .unwrap()
                .source()
                .clone(),
        ];
        let id = g.identity_morphism(&natural);
        vertices.push(g.bottom_subobject(&natural).unwrap().source().clone());
        vertices.push(g.union_subobject(&id, &id).unwrap().source().clone());
        for h in subgroups(&g) {
            vertices.push(g.coset_space(&h, LIMIT).unwrap().0);
            let k = GSets::new(n, h.generators().cloned().collect()).unwrap();
            let ind = Induction::new(&k, &g, LIMIT).unwrap();
            let res = Restriction::new(&g, &k).unwrap();
            for x in [k.natural(), k.trivial(1).unwrap()] {
                vertices.push(ind.apply_object(&x).unwrap());
            }
            let r = res.apply_object(&pairs.vertex).unwrap();
            assert_action(&k, &r, true);
        }
        for v in &vertices {
            assert_action(&g, v, true);
        }
    }
}

/// The coset enumeration of fa69d4b: a breadth-first search keyed by
/// `H.right_coset(r)` (a base change of `H` per coset).
fn reference_coset_space(
    g: &GSets,
    h: &PermutationGroup,
) -> (usize, Vec<Vec<u32>>, Vec<Permutation>) {
    let key = |r: &Permutation| -> Vec<u32> {
        h.right_coset(r.clone())
            .unwrap()
            .canonical_representative()
            .images()
            .to_vec()
    };
    let identity = Permutation::identity(g.group().degree()).unwrap();
    let mut reps = vec![identity.clone()];
    let mut seen = HashMap::from([(key(&identity), 0u32)]);
    let gens = g.group().generators();
    let mut table = vec![Vec::new(); gens.len()];
    let mut at = 0;
    while at < reps.len() {
        for (i, s) in gens.iter().enumerate() {
            let t = reps[at].compose(s).unwrap();
            let id = key(&t);
            let next = match seen.get(&id) {
                Some(&j) => j,
                None => {
                    seen.insert(id, reps.len() as u32);
                    reps.push(t);
                    reps.len() as u32 - 1
                }
            };
            table[i].push(next);
        }
        at += 1;
    }
    (reps.len(), table, reps)
}

/// The stabilizer of `{0, …, k-1}` in `S_n`.
fn subset_stabilizer(n: usize, k: usize) -> PermutationGroup {
    let low: Vec<u32> = (0..k as u32).collect();
    let high: Vec<u32> = (k as u32..n as u32).collect();
    let mut generators = vec![cycle(n, &[k as u32, k as u32 + 1]), cycle(n, &high)];
    if k >= 2 {
        generators.extend([cycle(n, &[0, 1]), cycle(n, &low)]);
    }
    PermutationGroup::new(n, generators).unwrap()
}

/// Groups and subgroups beyond brute force, for the reference algorithms.
fn larger_cases() -> Vec<(GSets, Vec<PermutationGroup>)> {
    let s6 = GSets::new(6, symmetric(6)).unwrap();
    let s8 = GSets::new(8, symmetric(8)).unwrap();
    let a5 = GSets::new(5, vec![cycle(5, &[0, 1, 2]), cycle(5, &[0, 1, 2, 3, 4])]).unwrap();
    let wreath = GSets::new(
        6,
        vec![
            cycle(6, &[0, 1]),
            cycles(6, &[&[0, 2, 4], &[1, 3, 5]]),
            cycles(6, &[&[0, 2], &[1, 3]]),
        ],
    )
    .unwrap();
    vec![
        (
            s6,
            vec![
                PermutationGroup::new(6, vec![]).unwrap(),
                subset_stabilizer(6, 2),
                subset_stabilizer(6, 3),
                PermutationGroup::new(6, vec![cycle(6, &[0, 1, 2, 3, 4, 5])]).unwrap(),
                PermutationGroup::new(6, vec![cycle(6, &[3, 4, 5]), cycle(6, &[0, 5])]).unwrap(),
            ],
        ),
        (
            s8,
            vec![
                subset_stabilizer(8, 4),
                subset_stabilizer(8, 1),
                PermutationGroup::new(
                    8,
                    vec![cycle(8, &[0, 1, 2, 3, 4, 5, 6, 7]), cycle(8, &[1, 7])],
                )
                .unwrap(),
            ],
        ),
        (
            a5,
            vec![
                PermutationGroup::new(5, vec![]).unwrap(),
                PermutationGroup::new(5, vec![cycle(5, &[0, 1, 2, 3, 4])]).unwrap(),
                PermutationGroup::new(5, vec![cycles(5, &[&[0, 1], &[2, 3]])]).unwrap(),
                PermutationGroup::new(5, vec![cycle(5, &[0, 1, 2]), cycle(5, &[1, 2, 3])]).unwrap(),
            ],
        ),
        (
            wreath,
            vec![
                PermutationGroup::new(6, vec![]).unwrap(),
                PermutationGroup::new(6, vec![cycle(6, &[0, 1])]).unwrap(),
                PermutationGroup::new(6, vec![cycles(6, &[&[0, 2, 4], &[1, 3, 5]])]).unwrap(),
            ],
        ),
    ]
}

#[test]
fn coset_spaces_equal_the_reference_enumeration() {
    let mut cases = larger_cases();
    for (_, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let subgroups = subgroups(&g);
        cases.push((g, subgroups));
    }
    for (g, subgroups) in &cases {
        for h in subgroups {
            let (space, reps) = g.coset_space(h, LIMIT).unwrap();
            let (size, table, reference) = reference_coset_space(g, h);
            assert_eq!(space.size(), size);
            assert_eq!(reps, reference);
            for (p, row) in space.generator_images().iter().zip(&table) {
                assert_eq!(p.images(), &row[..]);
            }
            assert_action(g, &space, false);
        }
    }
}

#[test]
fn orbit_maps_and_stabilizers_equal_the_reference() {
    for (g, subgroups) in larger_cases() {
        let mut sets: Vec<GSet> = subgroups
            .iter()
            .map(|h| g.coset_space(h, LIMIT).unwrap().0)
            .filter(|x| x.size() <= 120)
            .collect();
        sets.push(g.natural());
        let pairs = g
            .direct_product(&[g.natural(), sets[0].clone()])
            .unwrap()
            .vertex;
        sets.push(pairs);
        for a in &sets {
            // One graph for every orbit gives the stabilizers of a graph
            // per orbit, generator for generator.
            for orbit in g.orbit_decomposition(a).unwrap() {
                let alone = g.stabilizer(a, orbit.representative).unwrap();
                let left: Vec<&Permutation> = orbit.stabilizer.generators().collect();
                let right: Vec<&Permutation> = alone.generators().collect();
                assert_eq!(left, right);
                assert_eq!(orbit.stabilizer.order(), alone.order());
            }
            // The orbit map, by fa69d4b's algorithm: the coset space of the
            // stabilizer and the action of each representative.
            for x in [0, a.size() as u32 / 2, a.size() as u32 - 1] {
                let map = g.orbit_map(a, x, LIMIT).unwrap();
                let stab = g.stabilizer(a, x).unwrap();
                let (size, table, reps) = reference_coset_space(&g, &stab);
                assert_eq!(map.source().size(), size);
                for (p, row) in map.source().generator_images().iter().zip(&table) {
                    assert_eq!(p.images(), &row[..]);
                }
                let images: Vec<u32> = reps
                    .iter()
                    .map(|r| g.act(a, r).unwrap().images()[x as usize])
                    .collect();
                assert_eq!(map.images(), &images[..]);
                assert!(g.is_monomorphism(&map).unwrap());
                assert_eq!(
                    map.source(),
                    &g.coset_space(&stab, LIMIT).unwrap().0,
                    "the source is the coset space"
                );
            }
        }
    }
}

/// fa69d4b's lift: the first map of the hom-set (in its order) that lifts.
fn reference_lift(g: &GSets, alpha: &Equivariant, beta: &Equivariant) -> Option<Equivariant> {
    g.morphisms(alpha.source(), beta.source(), LIMIT)
        .unwrap()
        .into_iter()
        .find(|l| g.pre_compose(l, beta).unwrap() == *alpha)
}

fn reference_colift(g: &GSets, alpha: &Equivariant, beta: &Equivariant) -> Option<Equivariant> {
    g.morphisms(beta.range(), alpha.range(), LIMIT)
        .unwrap()
        .into_iter()
        .find(|l| g.pre_compose(beta, l).unwrap() == *alpha)
}

#[test]
fn lifts_and_colifts_equal_the_reference() {
    let mut count = (0, 0);
    for (_, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let mut sets = vec![g.natural(), g.trivial(1).unwrap(), g.trivial(2).unwrap()];
        for h in subgroups(&g).into_iter().take(4) {
            sets.push(g.coset_space(&h, LIMIT).unwrap().0);
        }
        sets.push(
            g.coproduct(&[g.natural(), g.trivial(1).unwrap()])
                .unwrap()
                .vertex,
        );
        let mut maps = Vec::new();
        for a in &sets {
            for b in &sets {
                if let Ok(fs) = g.morphisms(a, b, 64) {
                    maps.extend(fs.into_iter().take(2));
                }
            }
        }
        for alpha in &maps {
            for beta in &maps {
                if alpha.range() == beta.range() {
                    let lift = g.lift(alpha, beta).unwrap();
                    assert_eq!(lift, reference_lift(&g, alpha, beta));
                    count.0 += usize::from(lift.is_some());
                }
                if alpha.source() == beta.source() {
                    let colift = g.colift(alpha, beta).unwrap();
                    assert_eq!(colift, reference_colift(&g, alpha, beta));
                    count.1 += usize::from(colift.is_some());
                }
            }
        }
    }
    // Both answers occur.
    assert!(count.0 > 100 && count.1 > 100, "{count:?}");
}

#[test]
fn the_counit_equals_the_reference() {
    for (g, subgroups) in larger_cases() {
        for h in subgroups.iter().filter(|h| !h.is_trivial()) {
            let k = GSets::new(g.group().degree(), h.generators().cloned().collect()).unwrap();
            let res = Restriction::new(&g, &k).unwrap();
            let ind = Induction::new(&k, &g, LIMIT).unwrap();
            let counit = InductionCounit::new(res.clone(), ind.clone()).unwrap();
            for y in [g.natural(), g.trivial(2).unwrap()] {
                let component = counit.component(&y).unwrap();
                let reference: Vec<u32> = ind
                    .representatives()
                    .iter()
                    .flat_map(|r| g.act(&y, r).unwrap().images().to_vec())
                    .collect();
                assert_eq!(component.images(), &reference[..]);
            }
        }
    }
}

/// `Ind_K^G(1) ≅ K\G`, Frobenius reciprocity, and the transitivity of
/// restriction and induction along `K = ⟨(0 2)(1 3)⟩ ≤ D_4 ≤ S_4` and
/// `C_3 ≤ A_4 ≤ S_4`.
#[test]
fn induction_and_restriction_compose() {
    let s4 = GSets::new(4, symmetric(4)).unwrap();
    let chains = [
        (
            GSets::new(4, vec![cycle(4, &[0, 1, 2, 3]), cycle(4, &[0, 2])]).unwrap(),
            GSets::new(4, vec![cycles(4, &[&[0, 2], &[1, 3]])]).unwrap(),
        ),
        (
            GSets::new(4, vec![cycle(4, &[0, 1, 2]), cycle(4, &[1, 2, 3])]).unwrap(),
            GSets::new(4, vec![cycle(4, &[0, 1, 2])]).unwrap(),
        ),
    ];
    for (g, k) in &chains {
        let res_hg = Restriction::new(&s4, g).unwrap();
        let res_gk = Restriction::new(g, k).unwrap();
        let res_hk = Restriction::new(&s4, k).unwrap();
        let ind_kg = Induction::new(k, g, LIMIT).unwrap();
        let ind_gh = Induction::new(g, &s4, LIMIT).unwrap();
        let ind_kh = Induction::new(k, &s4, LIMIT).unwrap();
        // `Ind(1) ≅ K\G`.
        for (ind, from, to) in [(&ind_kg, k, g), (&ind_kh, k, &s4), (&ind_gh, g, &s4)] {
            let point = from.trivial(1).unwrap();
            let (cosets, _) = to.coset_space(from.group().group(), LIMIT).unwrap();
            assert!(
                to.isomorphism(&ind.apply_object(&point).unwrap(), &cosets)
                    .unwrap()
                    .is_some()
            );
        }
        // Restriction composes on the nose: both make the generators of `K`
        // act as themselves.
        let s4_sets = [
            s4.natural(),
            s4.direct_product(&[s4.natural(), s4.natural()])
                .unwrap()
                .vertex,
            s4.coset_space(&PermutationGroup::new(4, vec![]).unwrap(), LIMIT)
                .unwrap()
                .0,
        ];
        for x in &s4_sets {
            let twice = res_gk
                .apply_object(&res_hg.apply_object(x).unwrap())
                .unwrap();
            assert_eq!(twice, res_hk.apply_object(x).unwrap());
        }
        // Induction composes up to isomorphism, and Frobenius reciprocity.
        let k_sets = [
            k.natural(),
            k.trivial(1).unwrap(),
            k.coset_space(&PermutationGroup::new(4, vec![]).unwrap(), LIMIT)
                .unwrap()
                .0,
        ];
        for x in &k_sets {
            let twice = ind_gh
                .apply_object(&ind_kg.apply_object(x).unwrap())
                .unwrap();
            let once = ind_kh.apply_object(x).unwrap();
            assert!(s4.isomorphism(&twice, &once).unwrap().is_some());
            for y in &s4_sets {
                assert_eq!(
                    s4.morphisms(&once, y, LIMIT).unwrap().len(),
                    k.morphisms(x, &res_hk.apply_object(y).unwrap(), LIMIT)
                        .unwrap()
                        .len()
                );
            }
        }
    }
}

/// The checked constructor gives the errors of `DeloopedGroup::action`, and
/// accepts exactly what it accepts, on random generator images.
#[test]
fn the_action_check_agrees_with_the_engine() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move |bound: usize| -> usize {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % bound as u64) as usize
    };
    let mut accepted = 0;
    for (_, n, generators) in small_groups() {
        let g = GSets::new(n, generators).unwrap();
        let k = g.group().generators().len();
        for _ in 0..60 {
            let size = 1 + next(4);
            let images: Vec<Permutation> = (0..k)
                .map(|_| {
                    let mut p: Vec<u32> = (0..size as u32).collect();
                    for i in (1..size).rev() {
                        p.swap(i, next(i + 1));
                    }
                    Permutation::new(p).unwrap()
                })
                .collect();
            let ours = g.gset(size, images.clone());
            let engine = g.group().action(size, images);
            assert_eq!(ours.is_ok(), engine.is_ok());
            match (ours, engine) {
                (Ok(_), Ok(_)) => accepted += 1,
                (Err(e), Err(f)) => assert_eq!(e, Error::FinCat(f)),
                _ => unreachable!(),
            }
        }
    }
    assert!(accepted > 50, "{accepted}");
    // The wrong number of images, and an image of another degree.
    let g = GSets::new(3, symmetric(3)).unwrap();
    for (size, images) in [
        (2, vec![cycle(2, &[0, 1])]),
        (2, vec![cycle(2, &[0, 1]), cycle(3, &[0, 1])]),
    ] {
        let ours = g.gset(size, images.clone()).unwrap_err();
        let engine = g.group().action(size, images).unwrap_err();
        assert_eq!(ours, Error::FinCat(engine));
    }
}

/// Boundaries: the empty `G`-set, a group without generators, points out
/// of range, elements outside `G`, limits.
#[test]
fn boundaries() {
    let g = GSets::new(3, symmetric(3)).unwrap();
    let empty = g.trivial(0).unwrap();
    assert!(g.orbits(&empty).unwrap().is_empty());
    assert!(!g.is_transitive(&empty).unwrap());
    assert_eq!(g.burnside_orbit_count(&empty, LIMIT).unwrap(), 0);
    assert!(g.orbit_decomposition(&empty).unwrap().is_empty());
    assert!(matches!(
        g.stabilizer(&empty, 0),
        Err(Error::OutOfRange { .. })
    ));
    assert!(matches!(
        g.orbit_map(&empty, 0, LIMIT),
        Err(Error::OutOfRange { .. })
    ));
    assert_eq!(g.morphisms(&empty, &g.natural(), LIMIT).unwrap().len(), 1);
    assert_eq!(g.morphisms(&g.natural(), &empty, LIMIT).unwrap().len(), 0);
    assert!(g.isomorphism(&empty, &empty).unwrap().is_some());
    assert_eq!(g.exponential(&empty, &g.natural()).unwrap().size(), 1);
    assert_eq!(g.exponential(&g.natural(), &empty).unwrap().size(), 0);
    let natural = g.natural();
    assert!(matches!(
        g.stabilizer(&natural, 3),
        Err(Error::OutOfRange { .. })
    ));
    assert!(matches!(
        g.orbit_map(&natural, 3, LIMIT),
        Err(Error::OutOfRange { .. })
    ));
    // The orbit has 3 points.
    assert!(matches!(
        g.orbit_map(&natural, 0, 2),
        Err(Error::LimitExceeded { limit: 2 })
    ));
    assert!(g.orbit_map(&natural, 0, 3).is_ok());
    // Elements outside `G`, or of another degree.
    let c3 = GSets::new(3, vec![cycle(3, &[0, 1, 2])]).unwrap();
    assert!(matches!(
        c3.act(&c3.natural(), &cycle(3, &[0, 1])),
        Err(Error::NotWellDefined(_))
    ));
    assert!(matches!(
        g.act(&natural, &cycle(4, &[0, 1])),
        Err(Error::NotWellDefined(_))
    ));
    assert!(matches!(
        c3.fixed_points(
            &c3.natural(),
            &PermutationGroup::new(3, vec![cycle(3, &[0, 1])]).unwrap()
        ),
        Err(Error::NotWellDefined(_))
    ));
    // The index limit.
    let trivial = PermutationGroup::new(3, vec![]).unwrap();
    assert!(matches!(
        g.coset_space(&trivial, 5),
        Err(Error::LimitExceeded { limit: 5 })
    ));
    assert!(matches!(
        Induction::new(&GSets::new(3, vec![]).unwrap(), &g, 5),
        Err(Error::LimitExceeded { limit: 5 })
    ));
    // A group without generators.
    let one = GSets::new(2, vec![]).unwrap();
    let x = one.natural();
    assert_eq!(one.orbits(&x).unwrap(), vec![vec![0], vec![1]]);
    assert_eq!(one.stabilizer(&x, 1).unwrap().order().to_string(), "1");
    let (space, reps) = one
        .coset_space(&PermutationGroup::new(2, vec![]).unwrap(), LIMIT)
        .unwrap();
    assert_eq!((space.size(), reps.len()), (1, 1));
    assert_eq!(one.morphisms(&x, &x, LIMIT).unwrap().len(), 4);
    assert!(
        one.act(&x, &Permutation::identity(2).unwrap())
            .unwrap()
            .is_identity()
    );
    let to_one = Restriction::new(&g, &GSets::new(3, vec![]).unwrap()).unwrap();
    assert_eq!(to_one.apply_object(&natural).unwrap().size(), 3);
    // The group of degree 0 (the trivial group of `Sym(0)`).
    let zero = GSets::new(0, vec![]).unwrap();
    let three = zero.trivial(3).unwrap();
    assert_eq!(zero.natural().size(), 0);
    assert_eq!(zero.orbits(&three).unwrap().len(), 3);
    assert_eq!(zero.stabilizer(&three, 1).unwrap().order().to_string(), "1");
    let trivial0 = PermutationGroup::new(0, vec![]).unwrap();
    assert_eq!(zero.coset_space(&trivial0, LIMIT).unwrap().0.size(), 1);
    assert_eq!(zero.orbit_map(&three, 2, LIMIT).unwrap().images(), &[2]);
    assert_eq!(zero.morphisms(&three, &three, LIMIT).unwrap().len(), 27);
    assert_eq!(zero.burnside_orbit_count(&three, LIMIT).unwrap(), 3);
    // Two categories built alike are the same category, and their `G`-sets
    // are interchangeable.
    let again = GSets::new(3, symmetric(3)).unwrap();
    assert!(g == again);
    assert_eq!(g.natural(), again.natural());
    assert_eq!(
        g.morphisms(&again.natural(), &natural, LIMIT)
            .unwrap()
            .len(),
        1
    );
}

// ----- regressions (each wrong, or a panic, at fa69d4b) -----

/// A `G`-set of `C_2 × C_2 = ⟨(0 1), (2 3)⟩` on which the second generator
/// swaps two points, read as an `S_3`-set (it has as many generators): at
/// fa69d4b `stabilizer` returned all of `S_3` (order 6) for a point of an
/// orbit of 2 points, against the orbit–stabilizer theorem.
#[test]
fn a_g_set_of_another_group_with_as_many_generators() {
    let s3 = GSets::new(3, symmetric(3)).unwrap();
    let v4 = GSets::new(4, vec![cycle(4, &[0, 1]), cycle(4, &[2, 3])]).unwrap();
    let x = v4
        .gset(
            2,
            vec![Permutation::identity(2).unwrap(), cycle(2, &[0, 1])],
        )
        .unwrap();
    assert_eq!(s3.stabilizer(&x, 0).unwrap_err(), Error::CategoryMismatch);
    assert_eq!(s3.orbits(&x).unwrap_err(), Error::CategoryMismatch);
    assert_eq!(
        s3.morphisms(&x, &s3.trivial(1).unwrap(), LIMIT)
            .unwrap_err(),
        Error::CategoryMismatch
    );
    assert!(!s3.is_well_defined_object(&x));
    assert_eq!(s3.marks(&x, &[]).unwrap_err(), Error::CategoryMismatch);
    // `⟨(0 1)⟩` on 2 and on 3 points: the swap of 2 points is a `G`-set of
    // both, with equal sizes and images, but not the same object.
    let c2 = GSets::new(2, vec![cycle(2, &[0, 1])]).unwrap();
    let c2_on_3 = GSets::new(3, vec![cycle(3, &[0, 1])]).unwrap();
    let (y, z) = (
        c2.natural(),
        c2_on_3.gset(2, vec![cycle(2, &[0, 1])]).unwrap(),
    );
    assert_eq!(y.generator_images(), z.generator_images());
    assert_ne!(y, z);
    assert_eq!(c2.orbits(&z).unwrap_err(), Error::CategoryMismatch);
}

/// Maps of `C_3 = ⟨(0 1 2)⟩` (one generator) given to `S_3` (two): at
/// fa69d4b the equalizer, the coequalizer, the fiber product, the pushout,
/// the image, the inverse and the subobjects indexed the missing generator
/// and panicked.
#[test]
fn maps_of_a_group_with_fewer_generators() {
    let s3 = GSets::new(3, symmetric(3)).unwrap();
    let c3 = GSets::new(3, vec![cycle(3, &[0, 1, 2])]).unwrap();
    let id = c3.identity_morphism(&c3.natural());
    let pair = [id.clone(), id.clone()];
    assert!(matches!(s3.equalizer(&pair), Err(Error::CategoryMismatch)));
    assert!(matches!(
        s3.coequalizer(&pair),
        Err(Error::CategoryMismatch)
    ));
    assert!(matches!(
        s3.fiber_product(&pair),
        Err(Error::CategoryMismatch)
    ));
    assert!(matches!(s3.pushout(&pair), Err(Error::CategoryMismatch)));
    assert!(matches!(
        s3.image_factorization(&id),
        Err(Error::CategoryMismatch)
    ));
    assert_eq!(s3.inverse(&id).unwrap_err(), Error::CategoryMismatch);
    assert_eq!(
        s3.intersection_subobject(&id, &id).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        s3.classifying_morphism(&id).unwrap_err(),
        Error::CategoryMismatch
    );
    assert_eq!(
        s3.pre_compose(&id, &id).unwrap_err(),
        Error::CategoryMismatch
    );
    assert!(!s3.is_well_defined_morphism(&id));
    let point = s3.terminal_object().unwrap();
    assert_eq!(
        s3.universal_morphism_into_terminal_object(&c3.trivial(1).unwrap(), &point)
            .unwrap_err(),
        Error::CategoryMismatch
    );
}

/// A lift through `2^70` maps (`70 → 1` along `2 → 1`, trivial actions):
/// fa69d4b listed the hom-set first and returned `LimitExceeded` (at `2^40`
/// it asked for `2^40` maps of memory and aborted). A colift likewise.
#[test]
fn lifts_through_huge_hom_sets() {
    let g = GSets::new(3, symmetric(3)).unwrap();
    let (a, two, point) = (
        g.trivial(70).unwrap(),
        g.trivial(2).unwrap(),
        g.trivial(1).unwrap(),
    );
    let alpha = g
        .universal_morphism_into_terminal_object(&point, &a)
        .unwrap();
    let beta = g
        .universal_morphism_into_terminal_object(&point, &two)
        .unwrap();
    let lift = g.lift(&alpha, &beta).unwrap().unwrap();
    assert_eq!(lift.images(), &[0; 70][..]);
    // A colift `70 → 2` of `0 → 2` along `0 → 70`: any map, `2^70` of them.
    let empty = g.trivial(0).unwrap();
    let alpha = g
        .universal_morphism_from_initial_object(&empty, &two)
        .unwrap();
    let beta = g
        .universal_morphism_from_initial_object(&empty, &a)
        .unwrap();
    let colift = g.colift(&alpha, &beta).unwrap().unwrap();
    assert_eq!(colift.images(), &[0; 70][..]);
}

/// `fixed_points` of the trivial subgroup of `Sym(5)` in an `S_3`-set: at
/// fa69d4b it returned every point instead of refusing a subgroup of
/// another degree.
#[test]
fn a_trivial_subgroup_of_another_degree() {
    let g = GSets::new(3, symmetric(3)).unwrap();
    let other = PermutationGroup::new(5, vec![]).unwrap();
    assert!(matches!(
        g.fixed_points(&g.natural(), &other),
        Err(Error::NotWellDefined(_))
    ));
    assert!(matches!(
        g.marks(&g.natural(), &[other]),
        Err(Error::NotWellDefined(_))
    ));
}

/// A unit `Id → Res' Ind` whose restriction goes to another subgroup
/// (`⟨(1 2)⟩` instead of `⟨(0 1)⟩`), and a counit whose induction goes to
/// another group: fa69d4b accepted both (and the unit's components would be
/// "maps" between sets of two different groups).
#[test]
fn units_and_counits_of_mismatched_functors() {
    let g = GSets::new(3, symmetric(3)).unwrap();
    let k = GSets::new(3, vec![cycle(3, &[0, 1])]).unwrap();
    let other = GSets::new(3, vec![cycle(3, &[1, 2])]).unwrap();
    let ind = Induction::new(&k, &g, LIMIT).unwrap();
    let res_other = Restriction::new(&g, &other).unwrap();
    assert_eq!(
        InductionUnit::new(ind.clone(), res_other).unwrap_err(),
        Error::CategoryMismatch
    );
    let s3_again = GSets::new(3, vec![cycle(3, &[0, 1, 2]), cycle(3, &[0, 1])]).unwrap();
    let ind_other = Induction::new(&k, &s3_again, LIMIT).unwrap();
    let res = Restriction::new(&g, &k).unwrap();
    assert_eq!(
        InductionCounit::new(res.clone(), ind_other).unwrap_err(),
        Error::CategoryMismatch
    );
    assert!(InductionUnit::new(ind.clone(), res.clone()).is_ok());
    assert!(InductionCounit::new(res, ind).is_ok());
}

/// The regular `S_20`-set has `20! > u32::MAX` points: at fa69d4b
/// `coset_space` reserved a table of `20!` entries and panicked (capacity
/// overflow). And an induced set beyond `u32::MAX` points.
#[test]
fn indices_beyond_u32() {
    let s20 = GSets::new(20, symmetric(20)).unwrap();
    let trivial = PermutationGroup::new(20, vec![]).unwrap();
    assert_eq!(
        s20.coset_space(&trivial, usize::MAX).unwrap_err(),
        Error::TooLarge
    );
    assert_eq!(
        Induction::new(&GSets::new(20, vec![]).unwrap(), &s20, usize::MAX).unwrap_err(),
        Error::TooLarge
    );
    // `|X| · [G : K] = 900000 · 5040 > u32::MAX`.
    let s7 = GSets::new(7, symmetric(7)).unwrap();
    let k = GSets::new(7, vec![]).unwrap();
    let ind = Induction::new(&k, &s7, LIMIT).unwrap();
    assert_eq!(
        ind.apply_object(&k.trivial(900_000).unwrap()).unwrap_err(),
        Error::TooLarge
    );
}

/// The isomorphism test checks its answer is a bijection (README rule 5),
/// and orbits are matched across several classes of the same size.
#[test]
fn isomorphisms_of_several_orbits() {
    let g = GSets::new(4, symmetric(4)).unwrap();
    // Three non-isomorphic transitive `S_4`-sets of 6 points: the cosets of
    // three subgroups of order 4 that are not conjugate (`⟨(0 1), (2 3)⟩`,
    // the cyclic `⟨(0 1 2 3)⟩`, and the normal Klein group).
    let h1 = PermutationGroup::new(4, vec![cycle(4, &[0, 1]), cycle(4, &[2, 3])]).unwrap();
    let h2 = PermutationGroup::new(4, vec![cycle(4, &[0, 1, 2, 3])]).unwrap();
    let h3 = PermutationGroup::new(
        4,
        vec![
            cycles(4, &[&[0, 1], &[2, 3]]),
            cycles(4, &[&[0, 2], &[1, 3]]),
        ],
    )
    .unwrap();
    let (x1, _) = g.coset_space(&h1, LIMIT).unwrap();
    let (x2, _) = g.coset_space(&h2, LIMIT).unwrap();
    let (x3, _) = g.coset_space(&h3, LIMIT).unwrap();
    assert_eq!((x1.size(), x2.size(), x3.size()), (6, 6, 6));
    assert!(g.isomorphism(&x1, &x2).unwrap().is_none());
    assert!(g.isomorphism(&x1, &x3).unwrap().is_none());
    assert!(g.isomorphism(&x2, &x3).unwrap().is_none());
    let sum = |xs: &[GSet]| g.coproduct(xs).unwrap().vertex;
    let a = sum(&[x1.clone(), x2.clone(), x1.clone(), x3.clone()]);
    let b = sum(&[x3.clone(), x1.clone(), x2.clone(), x1.clone()]);
    let c = sum(&[x3.clone(), x1.clone(), x2.clone(), x2.clone()]);
    let f = g.isomorphism(&a, &b).unwrap().unwrap();
    assert!(g.is_isomorphism(&f).unwrap());
    assert!(g.isomorphism(&a, &c).unwrap().is_none());
}

/// The subobject lattice and the lifts inside it, with every construction
/// of the subobject classifier.
#[test]
fn subobjects_of_a_product() {
    let g = GSets::new(4, symmetric(4)).unwrap();
    let product = g
        .direct_product(&[g.natural(), g.natural()])
        .unwrap()
        .vertex;
    let omega = g.subobject_classifier().unwrap();
    let chis = g.morphisms(&product, &omega, LIMIT).unwrap();
    assert_eq!(chis.len(), 4);
    let subs: Vec<Equivariant> = chis.iter().map(|c| g.subobject(c).unwrap()).collect();
    for m in &subs {
        for n in &subs {
            let meet = g.intersection_subobject(m, n).unwrap();
            // The meet lifts along both.
            assert!(g.lift(&meet, m).unwrap().is_some());
            assert!(g.lift(&meet, n).unwrap().is_some());
            let contained = g.is_subobject_contained(m, n).unwrap();
            assert_eq!(contained, g.lift(m, n).unwrap().is_some());
            assert_eq!(g.lift(m, n).unwrap(), reference_lift(&g, m, n));
        }
    }
}

/// Regression: `cartesian_lambda` passes the underlying cone to
/// `FinSets`, which read `X × A` by the computed numbering whatever cone it
/// was given. Along the product of `[X, X]` with its legs exchanged (a
/// product cone, the legs being equivariant), the transpose of `f` is that
/// of `swap ; f` along the computed cone; a cone whose legs do not pair the
/// vertex bijectively is refused.
#[test]
fn transpose_along_another_product_cone() {
    let g = GSets::new(3, symmetric(3)).unwrap();
    let x = g.natural();
    let product = g.direct_product(&[Arc::clone(&x), Arc::clone(&x)]).unwrap();
    let (p, q) = (product.legs[0].clone(), product.legs[1].clone());
    let other = Cone {
        vertex: Arc::clone(&product.vertex),
        legs: vec![q.clone(), p.clone()],
    };
    let swap = g
        .universal_morphism_into_direct_product(&product, &product.vertex, &[q.clone(), p.clone()])
        .unwrap();
    let lambda = g.cartesian_lambda(&other, &x, &p).unwrap();
    let expected = g
        .cartesian_lambda(&product, &x, &g.pre_compose(&swap, &p).unwrap())
        .unwrap();
    assert_eq!(lambda, expected);
    // Along `other`, `p` is "evaluate at the second leg": every point goes
    // to the identity map, not to a constant one as along `product`.
    assert_ne!(lambda, g.cartesian_lambda(&product, &x, &p).unwrap());
    let flat = g.cartesian_lambda_elimination(&x, &x, &lambda).unwrap();
    assert_eq!(flat, q);
    // Legs that do not pair the vertex with `X × X` bijectively: both
    // legs the first projection (equivariant, but not a product cone).
    let diagonal = Cone {
        vertex: Arc::clone(&product.vertex),
        legs: vec![p.clone(), p.clone()],
    };
    assert_eq!(
        g.cartesian_lambda(&diagonal, &x, &p),
        Err(Error::NotWellDefined("product cone"))
    );
}
