//! Subobjects against a reference: the algorithms of 334e07c (cosieves
//! listed by a search that copies its state, numbered by a hash map),
//! copied below on plain data, give the same `Ω` (sizes, numbering and
//! action), the same `true`, the same classifying morphisms and the same
//! canonical subobjects as `caylex_cap::subobjects`, and the same meets,
//! joins, implications, pseudo-complements and containments, on random
//! `C`-sets (quotients of sums of representables) and random monomorphisms
//! over graphs, reflexive graphs, chains, a span, monoids with idempotents
//! and a cyclic group; `Ω` also over the full transformation monoid of a
//! 3-element set, the Boolean lattices of 3, 4 and 5 elements, and, with
//! more than 64 morphisms out of an object, a chain and a cyclic group of
//! 70. The limit on the cosieves is enforced, and the operations refuse
//! what is not a subobject of the right object.
use caylex_cap::{
    CSet, Category, Copresheaves, Error, FinMap, FinSets, FiniteHomSets, HasCoequalizers,
    HasCoproducts, HasSubobjectClassifier, HasSubobjectLattice, IsomorphismTests, NaturalMap,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

/// The algorithms of 334e07c, on plain data.
mod reference {
    use caylex_fincat::{Copresheaf, ValidatedFinCat};
    use std::collections::HashMap;

    pub type Flags = Vec<Vec<bool>>;

    pub struct Cosieves {
        /// `sieves[c][k]`: cosieve `k` on `c`, as flags over `leaving(c)`.
        pub sieves: Vec<Vec<Vec<bool>>>,
        number: Vec<HashMap<Vec<bool>, u32>>,
        position: Vec<usize>,
    }

    impl Cosieves {
        pub fn new(category: &ValidatedFinCat) -> Self {
            let mut position = vec![0; category.morphism_count()];
            for c in 0..category.object_count() as u32 {
                for (i, &f) in category.leaving(c).iter().enumerate() {
                    position[f as usize] = i;
                }
            }
            let mut sieves = Vec::new();
            let mut number = Vec::new();
            for c in 0..category.object_count() as u32 {
                let leaving = category.leaving(c);
                let above: Vec<Vec<usize>> = leaving
                    .iter()
                    .map(|&f| {
                        category
                            .leaving(category.cod(f))
                            .iter()
                            .map(|&g| position[category.then(f, g).unwrap() as usize])
                            .collect()
                    })
                    .collect();
                let mut below = vec![Vec::new(); leaving.len()];
                for (i, ups) in above.iter().enumerate() {
                    for &j in ups {
                        below[j].push(i);
                    }
                }
                let found = up_sets(&above, &below);
                number.push(
                    found
                        .iter()
                        .enumerate()
                        .map(|(k, s)| (s.clone(), k as u32))
                        .collect(),
                );
                sieves.push(found);
            }
            Self {
                sieves,
                number,
                position,
            }
        }
        pub fn number_of(&self, c: u32, flags: &[bool]) -> u32 {
            self.number[c as usize][flags]
        }
        pub fn maximal(&self, category: &ValidatedFinCat, c: u32) -> u32 {
            self.number_of(c, &vec![true; category.leaving(c).len()])
        }
        /// `Ω`: its sizes and maps.
        pub fn omega(&self, category: &ValidatedFinCat) -> (Vec<usize>, Vec<Vec<u32>>) {
            let sizes = self.sieves.iter().map(Vec::len).collect();
            let maps = (0..category.morphism_count() as u32)
                .map(|f| {
                    let (c, d) = (category.dom(f), category.cod(f));
                    self.sieves[c as usize]
                        .iter()
                        .map(|s| {
                            let pulled: Vec<bool> = category
                                .leaving(d)
                                .iter()
                                .map(|&g| s[self.position[category.then(f, g).unwrap() as usize]])
                                .collect();
                            self.number_of(d, &pulled)
                        })
                        .collect()
                })
                .collect();
            (sizes, maps)
        }
        /// The components of `χ` for the subobject `flags` of `x`.
        pub fn classify(&self, x: &Copresheaf, flags: &Flags) -> Vec<Vec<u32>> {
            let category = x.category();
            (0..category.object_count() as u32)
                .map(|c| {
                    (0..x.size(c))
                        .map(|y| {
                            let sieve: Vec<bool> = category
                                .leaving(c)
                                .iter()
                                .map(|&f| flags[category.cod(f) as usize][x.map(f)[y] as usize])
                                .collect();
                            self.number_of(c, &sieve)
                        })
                        .collect()
                })
                .collect()
        }
        /// The flags of the subobject of `χ`.
        pub fn subobject(&self, category: &ValidatedFinCat, chi: &[Vec<u32>]) -> Flags {
            (0..category.object_count() as u32)
                .map(|c| {
                    let top = self.maximal(category, c);
                    chi[c as usize].iter().map(|&k| k == top).collect()
                })
                .collect()
        }
    }

    fn up_sets(above: &[Vec<usize>], below: &[Vec<usize>]) -> Vec<Vec<bool>> {
        let n = above.len();
        let mut out = Vec::new();
        let mut stack: Vec<Vec<Option<bool>>> = vec![vec![None; n]];
        while let Some(state) = stack.pop() {
            let Some(i) = state.iter().position(Option::is_none) else {
                out.push(state.into_iter().map(|x| x == Some(true)).collect());
                continue;
            };
            let mut inside = state.clone();
            for &j in &above[i] {
                inside[j] = Some(true);
            }
            let mut outside = state;
            for &j in &below[i] {
                outside[j] = Some(false);
            }
            stack.push(inside);
            stack.push(outside);
        }
        out
    }

    /// The flags of the image of a natural map, or `None` if it is not
    /// injective.
    pub fn indicator(range: &Copresheaf, components: &[Vec<u32>]) -> Option<Flags> {
        components
            .iter()
            .enumerate()
            .map(|(c, images)| {
                let mut flags = vec![false; range.size(c as u32)];
                for &y in images {
                    if std::mem::replace(&mut flags[y as usize], true) {
                        return None;
                    }
                }
                Some(flags)
            })
            .collect()
    }

    /// The canonical sub-`C`-set: its sizes, maps and inclusion.
    pub fn sub_cset(x: &Copresheaf, flags: &Flags) -> (Vec<usize>, Vec<Vec<u32>>, Vec<Vec<u32>>) {
        let category = x.category();
        let elements: Vec<Vec<u32>> = flags
            .iter()
            .map(|f| (0..f.len() as u32).filter(|&y| f[y as usize]).collect())
            .collect();
        let rank: Vec<Vec<u32>> = flags
            .iter()
            .map(|f| {
                let mut next = 0;
                f.iter()
                    .map(|&flag| {
                        let r = next;
                        next += u32::from(flag);
                        r
                    })
                    .collect()
            })
            .collect();
        let maps = (0..category.morphism_count() as u32)
            .map(|f| {
                let d = category.cod(f) as usize;
                elements[category.dom(f) as usize]
                    .iter()
                    .map(|&y| {
                        let image = x.map(f)[y as usize] as usize;
                        assert!(flags[d][image], "closed");
                        rank[d][image]
                    })
                    .collect()
            })
            .collect();
        (elements.iter().map(Vec::len).collect(), maps, elements)
    }

    /// The flags of `A ⇒ B`.
    pub fn implication(x: &Copresheaf, a: &Flags, b: &Flags) -> Flags {
        let category = x.category();
        (0..category.object_count() as u32)
            .map(|c| {
                (0..x.size(c))
                    .map(|y| {
                        category.leaving(c).iter().all(|&f| {
                            let d = category.cod(f) as usize;
                            let image = x.map(f)[y] as usize;
                            !a[d][image] || b[d][image]
                        })
                    })
                    .collect()
            })
            .collect()
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as usize
    }
}

fn graphs() -> ValidatedFinCat {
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
    .unwrap()
}

/// Reflexive graphs: `E = 0`, `V = 1`; `s, t: E → V` (2, 3), `r: V → E`
/// (4) with `r ; s = r ; t = id_V`, and `s ; r`, `t ; r` (5, 6) on `E`.
fn reflexive_graphs() -> ValidatedFinCat {
    let dom = vec![0, 1, 0, 0, 1, 0, 0];
    let cod = vec![0, 1, 1, 1, 0, 0, 0];
    let table = |f: u32, g: u32| -> u32 {
        match (f, g) {
            (0, g) | (1, g) => g,
            (f, 0) | (f, 1) => f,
            (2, 4) => 5,
            (3, 4) => 6,
            (4, 2) | (4, 3) => 1,
            (4, 5) | (4, 6) => 4,
            (5, 2) | (5, 3) => 2,
            (6, 2) | (6, 3) => 3,
            (5, 5) | (5, 6) => 5,
            (6, 5) | (6, 6) => 6,
            _ => unreachable!("composable"),
        }
    };
    ValidatedFinCat::from_fn(2, dom.clone(), cod.clone(), vec![0, 1], |f, g| {
        (cod[f as usize] == dom[g as usize]).then(|| table(f, g))
    })
    .unwrap()
}

fn monoid(table: Vec<Vec<u32>>) -> ValidatedFinCat {
    ValidatedFinCat::monoid(&table, 0).unwrap()
}

/// The small categories of the comparison.
fn categories() -> Vec<(&'static str, Arc<ValidatedFinCat>)> {
    // `{1, e}` with `e e = e`; `{1, a, b}` with `x y = x` (left zeros) and
    // with `x y = y` (right zeros) for `x, y ≠ 1`; `x^i x^j = x^min(i + j, 3)`.
    let idempotent = monoid(vec![vec![0, 1], vec![1, 1]]);
    let left = monoid(vec![vec![0, 1, 2], vec![1, 1, 1], vec![2, 2, 2]]);
    let right = monoid(vec![vec![0, 1, 2], vec![1, 1, 2], vec![2, 1, 2]]);
    let nilpotent = monoid(
        (0..4)
            .map(|i| (0..4).map(|j| (i + j).min(3)).collect())
            .collect(),
    );
    let cyclic = monoid(
        (0..4)
            .map(|i| (0..4).map(|j| (i + j) % 4).collect())
            .collect(),
    );
    vec![
        ("graphs", graphs()),
        ("reflexive graphs", reflexive_graphs()),
        (
            "chain 3",
            ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap(),
        ),
        (
            "chain 5",
            ValidatedFinCat::preorder(5, |a, b| a <= b).unwrap(),
        ),
        (
            "span",
            ValidatedFinCat::preorder(3, |a, b| a == b || a == 0).unwrap(),
        ),
        ("idempotent", idempotent),
        ("left zeros", left),
        ("right zeros", right),
        ("x^3 = x^4", nilpotent),
        ("Z/4", cyclic),
    ]
    .into_iter()
    .map(|(name, k)| (name, Arc::new(k)))
    .collect()
}

/// The full transformation monoid of `{0, 1, 2}`: the 27 maps, `f ; g` the
/// map `x ↦ g(f(x))`, the identity first.
fn transformations() -> Arc<ValidatedFinCat> {
    let mut maps: Vec<[u32; 3]> = (0..27).map(|n| [n / 9, (n / 3) % 3, n % 3]).collect();
    let id = maps.iter().position(|m| *m == [0, 1, 2]).unwrap();
    maps.swap(0, id);
    let index = |m: [u32; 3]| maps.iter().position(|x| *x == m).unwrap() as u32;
    let table = (0..27)
        .map(|f| {
            (0..27)
                .map(|g| index([0, 1, 2].map(|x| maps[g][maps[f][x as usize] as usize])))
                .collect()
        })
        .collect();
    Arc::new(monoid(table))
}

fn representable(category: &Arc<ValidatedFinCat>, c: u32) -> CSet {
    Arc::new(Copresheaf::representable(Arc::clone(category), c))
}

/// The natural map `y(c) → x` picking `e ∈ x(c)` (Yoneda).
fn pick(category: &Arc<ValidatedFinCat>, x: &CSet, c: u32, e: u32) -> NaturalMap {
    let mut components = vec![Vec::new(); category.object_count()];
    for &g in category.leaving(c) {
        components[category.cod(g) as usize].push(x.map(g)[e as usize]);
    }
    NaturalMap::new(representable(category, c), Arc::clone(x), components).unwrap()
}

/// A random `C`-set: a sum of up to three representables with up to three
/// pairs of elements identified.
fn random_cset(rng: &mut Rng, csets: &Copresheaves) -> CSet {
    let category = csets.category();
    let objects = category.object_count();
    let pieces: Vec<CSet> = (0..1 + rng.below(3))
        .map(|_| representable(category, rng.below(objects) as u32))
        .collect();
    let mut x = csets.coproduct(&pieces).unwrap().vertex;
    for _ in 0..rng.below(4) {
        let c = rng.below(objects) as u32;
        let size = x.size(c);
        if size == 0 {
            continue;
        }
        let (p, q) = (rng.below(size) as u32, rng.below(size) as u32);
        let pair = [pick(category, &x, c, p), pick(category, &x, c, q)];
        x = csets.coequalizer(&pair).unwrap().vertex;
    }
    x
}

/// A random sub-`C`-set of `x`: the closure of a few random elements, as
/// flags.
fn random_flags(rng: &mut Rng, x: &CSet) -> reference::Flags {
    let category = x.category();
    let mut flags: reference::Flags = x.sizes().iter().map(|&n| vec![false; n]).collect();
    for _ in 0..rng.below(4) {
        let c = rng.below(category.object_count()) as u32;
        if x.size(c) == 0 {
            continue;
        }
        let e = rng.below(x.size(c));
        for &f in category.leaving(c) {
            flags[category.cod(f) as usize][x.map(f)[e] as usize] = true;
        }
    }
    flags
}

/// The canonical inclusion of `flags` into `x`, built by the reference.
fn inclusion(x: &CSet, flags: &reference::Flags) -> NaturalMap {
    let (sizes, maps, elements) = reference::sub_cset(x, flags);
    let sub = Arc::new(Copresheaf::new(Arc::clone(x.category()), sizes, maps).unwrap());
    NaturalMap::new(sub, Arc::clone(x), elements).unwrap()
}

/// That `m` is the reference's canonical inclusion of `flags`.
fn assert_canonical(csets: &Copresheaves, m: &NaturalMap, x: &CSet, flags: &reference::Flags) {
    let (sizes, maps, elements) = reference::sub_cset(x, flags);
    let source = csets.source(m);
    assert_eq!(source.sizes(), &sizes[..]);
    for (f, map) in maps.iter().enumerate() {
        assert_eq!(source.map(f as u32), &map[..]);
    }
    assert_eq!(m.components(), &elements[..]);
    assert_eq!(csets.range(m), *x);
}

/// `Ω` and `true` against the reference, element for element.
fn same_omega(category: &Arc<ValidatedFinCat>) -> reference::Cosieves {
    let csets = Copresheaves::new(Arc::clone(category));
    let old = reference::Cosieves::new(category);
    let (sizes, maps) = old.omega(category);
    let omega = csets.subobject_classifier().unwrap();
    assert_eq!(omega.sizes(), &sizes[..]);
    for (f, map) in maps.iter().enumerate() {
        assert_eq!(omega.map(f as u32), &map[..]);
    }
    let truth = csets.truth_morphism().unwrap();
    let expected: Vec<Vec<u32>> = (0..category.object_count() as u32)
        .map(|c| vec![old.maximal(category, c)])
        .collect();
    assert_eq!(truth.components(), &expected[..]);
    old
}

#[test]
fn omega_as_before() {
    for (_, category) in categories() {
        same_omega(&category);
    }
    // Larger: the full transformation monoid of a 3-element set (10
    // cosieves); the Boolean lattices of the subsets of 3, 4 and 5 elements
    // (on the empty set, the Dedekind numbers 20, 168 and 7581 of
    // cosieves); and, with more than 64 morphisms out of an object (strings
    // of two words), a chain and a cyclic group of 70.
    let old = same_omega(&transformations());
    assert_eq!(old.sieves[0].len(), 10);
    for (k, dedekind) in [(3, 20), (4, 168), (5, 7581)] {
        let lattice = ValidatedFinCat::preorder(1 << k, |a, b| a & b == a).unwrap();
        let old = same_omega(&Arc::new(lattice));
        assert_eq!(old.sieves[0].len(), dedekind);
    }
    let chain = Arc::new(ValidatedFinCat::preorder(70, |a, b| a <= b).unwrap());
    assert_eq!(same_omega(&chain).sieves[0].len(), 71);
    let cyclic = monoid(
        (0..70)
            .map(|i| (0..70).map(|j| (i + j) % 70).collect())
            .collect(),
    );
    assert_eq!(same_omega(&Arc::new(cyclic)).sieves[0].len(), 2);
}

/// At most `COSIEVE_LIMIT = 2^20` cosieves on an object: the span with 20
/// legs has `2^20 + 1` on its apex (any set of legs, or everything), the one
/// with 19 legs `2^19 + 1`. (About 1.5 million cosieves: run in release.)
#[test]
#[cfg_attr(debug_assertions, ignore = "1.5 million cosieves, run in release")]
fn cosieve_limit() {
    let span = |legs: usize| {
        let k = ValidatedFinCat::preorder(legs + 1, |a, b| a == b || a == 0).unwrap();
        Copresheaves::new(Arc::new(k))
    };
    let omega = span(19).subobject_classifier().unwrap();
    assert_eq!(omega.size(0), (1 << 19) + 1);
    assert_eq!(
        span(20).subobject_classifier(),
        Err(Error::LimitExceeded {
            limit: caylex_cap::subobjects::COSIEVE_LIMIT
        })
    );
}

#[test]
fn classifier_as_before() {
    let mut rng = Rng(7);
    for (_, category) in categories() {
        let csets = Copresheaves::new(Arc::clone(&category));
        let old = reference::Cosieves::new(&category);
        let omega = csets.subobject_classifier().unwrap();
        for _ in 0..12 {
            let x = random_cset(&mut rng, &csets);
            // Canonical inclusions, and every monomorphism from a random
            // `C`-set (other representatives).
            let mut monos = vec![inclusion(&x, &random_flags(&mut rng, &x))];
            let s = random_cset(&mut rng, &csets);
            if let Ok(maps) = csets.morphisms(&s, &x, LIMIT) {
                monos.extend(
                    maps.into_iter()
                        .filter(|m| csets.is_monomorphism(m).unwrap()),
                );
            }
            for m in &monos {
                let flags = reference::indicator(&x, m.components()).unwrap();
                let chi = csets.classifying_morphism(m).unwrap();
                assert_eq!(chi.components(), &old.classify(&x, &flags)[..]);
                assert_eq!(csets.range(&chi), omega);
            }
            for chi in csets.morphisms(&x, &omega, LIMIT).unwrap() {
                let flags = old.subobject(&category, chi.components());
                let m = csets.subobject(&chi).unwrap();
                assert_canonical(&csets, &m, &x, &flags);
            }
        }
    }
}

#[test]
fn lattice_as_before() {
    let mut rng = Rng(11);
    for (_, category) in categories() {
        let csets = Copresheaves::new(Arc::clone(&category));
        for _ in 0..12 {
            let x = random_cset(&mut rng, &csets);
            let subs: Vec<reference::Flags> = (0..4).map(|_| random_flags(&mut rng, &x)).collect();
            for a in &subs {
                for b in &subs {
                    let (m, n) = (inclusion(&x, a), inclusion(&x, b));
                    let pointwise = |op: fn(bool, bool) -> bool| -> reference::Flags {
                        a.iter()
                            .zip(b)
                            .map(|(p, q)| p.iter().zip(q).map(|(&p, &q)| op(p, q)).collect())
                            .collect()
                    };
                    let meet = csets.intersection_subobject(&m, &n).unwrap();
                    assert_canonical(&csets, &meet, &x, &pointwise(|p, q| p && q));
                    let join = csets.union_subobject(&m, &n).unwrap();
                    assert_canonical(&csets, &join, &x, &pointwise(|p, q| p || q));
                    let implication = csets.implication_subobject(&m, &n).unwrap();
                    assert_canonical(&csets, &implication, &x, &reference::implication(&x, a, b));
                    let contained = a
                        .iter()
                        .zip(b)
                        .all(|(p, q)| p.iter().zip(q).all(|(&p, &q)| !p || q));
                    assert_eq!(csets.is_subobject_contained(&m, &n).unwrap(), contained);
                }
                let empty: reference::Flags = a.iter().map(|f| vec![false; f.len()]).collect();
                let not = csets
                    .pseudo_complement_subobject(&inclusion(&x, a))
                    .unwrap();
                assert_canonical(&csets, &not, &x, &reference::implication(&x, a, &empty));
            }
            let top = csets.top_subobject(&x).unwrap();
            let full: reference::Flags = x.sizes().iter().map(|&n| vec![true; n]).collect();
            assert_canonical(&csets, &top, &x, &full);
            let bottom = csets.bottom_subobject(&x).unwrap();
            let empty: reference::Flags = x.sizes().iter().map(|&n| vec![false; n]).collect();
            assert_canonical(&csets, &bottom, &x, &empty);
        }
    }
}

fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

/// Every operation refuses a morphism that is not a monomorphism, two
/// subobjects of different objects, `C`-sets and natural maps over another
/// category, and a `χ` into anything but `Ω`.
#[test]
fn what_is_refused() {
    let g = Arc::new(graphs());
    let csets = Copresheaves::new(Arc::clone(&g));
    let edge = graph(&g, 2, vec![0], vec![1]);
    let point = graph(&g, 1, vec![0], vec![0]);
    let collapse = csets.morphisms(&edge, &point, LIMIT).unwrap().remove(0);
    let (id_edge, id_point) = (
        csets.identity_morphism(&edge),
        csets.identity_morphism(&point),
    );
    let not_mono = Some(Error::NotMonomorphism);
    assert_eq!(csets.classifying_morphism(&collapse).err(), not_mono);
    assert_eq!(
        csets.intersection_subobject(&collapse, &id_point).err(),
        not_mono
    );
    assert_eq!(csets.union_subobject(&id_point, &collapse).err(), not_mono);
    assert_eq!(
        csets.implication_subobject(&collapse, &id_point).err(),
        not_mono
    );
    assert_eq!(csets.pseudo_complement_subobject(&collapse).err(), not_mono);
    assert_eq!(
        csets.is_subobject_contained(&collapse, &id_point).err(),
        not_mono
    );
    let apart = Some(Error::NotADiagram);
    assert_eq!(
        csets.intersection_subobject(&id_edge, &id_point).err(),
        apart
    );
    assert_eq!(csets.union_subobject(&id_edge, &id_point).err(), apart);
    assert_eq!(
        csets.implication_subobject(&id_edge, &id_point).err(),
        apart
    );
    assert_eq!(
        csets.is_subobject_contained(&id_edge, &id_point).err(),
        apart
    );
    // `χ` into a `C`-set with the sizes of `Ω` but another action, and into
    // the terminal graph.
    let omega = csets.subobject_classifier().unwrap();
    let mut maps: Vec<Vec<u32>> = (0..4).map(|f| omega.map(f).to_vec()).collect();
    maps.swap(2, 3);
    let twisted = Arc::new(Copresheaf::new(Arc::clone(&g), omega.sizes().to_vec(), maps).unwrap());
    assert_ne!(twisted, omega);
    for wrong in [twisted, point.clone()] {
        for chi in csets.morphisms(&edge, &wrong, LIMIT).unwrap() {
            assert_eq!(csets.subobject(&chi).err(), apart);
        }
    }
    // Another category: the arrow `0 → 1`.
    let arrow = Copresheaves::new(Arc::new(
        ValidatedFinCat::preorder(2, |a, b| a <= b).unwrap(),
    ));
    let mismatch = Some(Error::CategoryMismatch);
    assert_eq!(arrow.classifying_morphism(&id_edge).err(), mismatch);
    assert_eq!(arrow.top_subobject(&edge).err(), mismatch);
    assert_eq!(arrow.bottom_subobject(&edge).err(), mismatch);
    assert_eq!(
        arrow.intersection_subobject(&id_edge, &id_edge).err(),
        mismatch
    );
    assert_eq!(
        arrow.implication_subobject(&id_edge, &id_edge).err(),
        mismatch
    );
    assert_eq!(arrow.pseudo_complement_subobject(&id_edge).err(), mismatch);
    assert_eq!(
        arrow.is_subobject_contained(&id_edge, &id_edge).err(),
        mismatch
    );
    let chi = csets.morphisms(&edge, &omega, LIMIT).unwrap().remove(0);
    assert_eq!(arrow.subobject(&chi).err(), mismatch);
    // Finite sets.
    let (two, three) = (
        FinMap::new(2, 3, vec![0, 2]).unwrap(),
        FinMap::new(2, 4, vec![0, 1]).unwrap(),
    );
    let fold = FinMap::new(2, 3, vec![1, 1]).unwrap();
    assert_eq!(FinSets.intersection_subobject(&two, &three).err(), apart);
    assert_eq!(FinSets.union_subobject(&two, &fold).err(), not_mono);
    assert_eq!(FinSets.is_subobject_contained(&fold, &two).err(), not_mono);
}
