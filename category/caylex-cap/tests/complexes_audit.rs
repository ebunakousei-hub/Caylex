//! The speed changes of the audit of `complexes` (2026-11-28), checked
//! against the algorithms of fa69d4b written here on the public API, on
//! many inputs, element by element and error by error:
//!
//! - the homology of each degree (fa69d4b: `derived::homology`, which tests
//!   `d ; d = 0` again; release builds now skip the test) and of chain maps;
//! - the listing of chain maps (fa69d4b: a recursive search that composed
//!   both sides of each square at each candidate; now an explicit stack,
//!   each composite once, the successors of a component recorded), at
//!   every limit around the count;
//! - kernels, cokernels and direct sums (release builds no longer check
//!   their complexes and chain maps again);
//! - the connecting morphism and the long exact sequence (fa69d4b: each map
//!   computed on its own, the homology of each degree again for each map,
//!   and short exactness checked again for each `δ`), and the check of
//!   short exactness;
//! - the equality of chain maps (the components are now compared first).
//!
//! The inputs: random complexes in random bases over `F_2`, `F_3`, `F_5`;
//! chain maps that are a multiple of the identity plus a null-homotopic map
//! `s ; d + d ; s`; the inclusion of the cycles and the projection onto the
//! quotient; kernels and cokernels of those; and all chain maps among small
//! complexes.
use caylex_cap::additive::derived;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::{
    Category, ConeOf, Error, FiniteHomSets, HasCokernels, HasDirectSums, HasKernels, HasLifts,
    HasZeroObject, IsomorphismTests, Matrix, MatrixCategory, PreAdditive, Result,
};

type Mc = MatrixCategory;
type Ch = ChainComplexes<Mc>;
type Cx = ChainComplex<Mc>;
type Map = ChainMap<Mc>;

/// The algorithms of fa69d4b, on the public API.
mod first {
    use super::*;

    pub struct DegreeHomology {
        pub outgoing: Matrix,
        pub cycles: ConeOf<Mc>,
        pub boundaries: Matrix,
        pub homology: ConeOf<Mc>,
    }

    pub fn single(cone: &ConeOf<Mc>) -> &Matrix {
        &cone.legs[0]
    }

    pub fn degree_homology(ch: &Ch, x: &Cx, k: usize) -> Result<DegreeHomology> {
        let c = ch.category();
        let z = c.zero_object()?;
        let incoming = if k + 1 < ch.length() {
            x.differentials()[k].clone()
        } else {
            c.zero_morphism(&z, &x.objects()[k])?
        };
        let outgoing = if k > 0 {
            x.differentials()[k - 1].clone()
        } else {
            c.zero_morphism(&x.objects()[k], &z)?
        };
        let h = derived::homology(c, &incoming, &outgoing)?;
        Ok(DegreeHomology {
            outgoing,
            cycles: h.kernel,
            boundaries: h.lift,
            homology: h.cokernel,
        })
    }

    pub fn position(ch: &Ch, degree: i64) -> Result<usize> {
        degree
            .checked_sub(ch.lowest_degree())
            .and_then(|k| usize::try_from(k).ok())
            .filter(|&k| k < ch.length())
            .ok_or(Error::OutOfRange {
                what: "degree outside the window",
                index: degree.unsigned_abs() as usize,
            })
    }

    pub fn homology_object(ch: &Ch, x: &Cx, degree: i64) -> Result<usize> {
        let k = position(ch, degree)?;
        Ok(degree_homology(ch, x, k)?.homology.vertex)
    }

    pub fn homology_morphism(ch: &Ch, f: &Map, degree: i64) -> Result<Matrix> {
        let k = position(ch, degree)?;
        let c = ch.category();
        let (hx, hy) = (
            degree_homology(ch, f.source(), k)?,
            degree_homology(ch, f.range(), k)?,
        );
        let through = c.pre_compose(single(&hx.cycles), &f.components()[k])?;
        let z = c.kernel_lift(&hy.outgoing, &hy.cycles, &through)?;
        let onto = c.pre_compose(&z, single(&hy.homology))?;
        c.cokernel_colift(&hx.boundaries, &hx.homology, &onto)
    }

    pub fn check_short_exact(ch: &Ch, f: &Map, g: &Map) -> Result<()> {
        let c = ch.category();
        if f.range() != g.source() {
            return Err(Error::NotComposable);
        }
        for k in 0..ch.length() {
            let (fk, gk) = (&f.components()[k], &g.components()[k]);
            if !c.is_monomorphism(fk)? || !c.is_epimorphism(gk)? || !derived::is_exact(c, fk, gk)? {
                return Err(Error::NotWellDefined("short exact sequence of complexes"));
            }
        }
        Ok(())
    }

    pub fn connecting_morphism(ch: &Ch, f: &Map, g: &Map, degree: i64) -> Result<Matrix> {
        check_short_exact(ch, f, g)?;
        let k = position(ch, degree)?;
        let c = ch.category();
        let hc = degree_homology(ch, g.range(), k)?;
        if k == 0 {
            let z = c.zero_object()?;
            return c.zero_morphism(&hc.homology.vertex, &z);
        }
        let iota = single(&hc.cycles);
        let u = c.lift(iota, &g.components()[k])?.ok_or(Error::NoLift)?;
        let ud = c.pre_compose(&u, &f.range().differentials()[k - 1])?;
        let w = c.lift(&ud, &f.components()[k - 1])?.ok_or(Error::NoLift)?;
        let ha = degree_homology(ch, f.source(), k - 1)?;
        let w_cycle = c.kernel_lift(&ha.outgoing, &ha.cycles, &w)?;
        let onto = c.pre_compose(&w_cycle, single(&ha.homology))?;
        c.cokernel_colift(&hc.boundaries, &hc.homology, &onto)
    }

    pub fn long_exact_sequence(ch: &Ch, f: &Map, g: &Map) -> Result<Vec<Matrix>> {
        check_short_exact(ch, f, g)?;
        let mut out = Vec::new();
        for k in (0..ch.length()).rev() {
            let degree = ch.lowest_degree() + k as i64;
            out.push(homology_morphism(ch, f, degree)?);
            out.push(homology_morphism(ch, g, degree)?);
            if k > 0 {
                out.push(connecting_morphism(ch, f, g, degree)?);
            }
        }
        Ok(out)
    }

    /// The components of the listed chain maps, by the recursive search.
    pub fn morphisms(ch: &Ch, a: &Cx, b: &Cx, limit: usize) -> Result<Vec<Vec<Matrix>>> {
        let c = ch.category();
        let homs = a
            .objects()
            .iter()
            .zip(b.objects())
            .map(|(x, y)| c.morphisms(x, y, limit))
            .collect::<Result<Vec<_>>>()?;
        fn descend(
            c: &Mc,
            a: &Cx,
            b: &Cx,
            homs: &[Vec<Matrix>],
            chosen: &mut Vec<Matrix>,
            out: &mut Vec<Vec<Matrix>>,
            limit: usize,
        ) -> Result<()> {
            let k = chosen.len();
            if k == homs.len() {
                if out.len() == limit {
                    return Err(Error::LimitExceeded { limit });
                }
                out.push(chosen.clone());
                return Ok(());
            }
            for f in &homs[k] {
                if k > 0 {
                    let left = c.pre_compose(&a.differentials()[k - 1], &chosen[k - 1])?;
                    let right = c.pre_compose(f, &b.differentials()[k - 1])?;
                    if !c.is_equal_for_morphisms(&left, &right) {
                        continue;
                    }
                }
                chosen.push(f.clone());
                descend(c, a, b, homs, chosen, out, limit)?;
                chosen.pop();
            }
            Ok(())
        }
        let mut out = Vec::new();
        descend(c, a, b, &homs, &mut Vec::new(), &mut out, limit)?;
        Ok(out)
    }

    /// The vertex (objects, differentials) and the leg's components.
    pub type Parts = (Vec<usize>, Vec<Matrix>, Vec<Matrix>);

    pub fn kernel(ch: &Ch, f: &Map) -> Result<Parts> {
        let c = ch.category();
        let cones = f
            .components()
            .iter()
            .map(|m| c.kernel(m))
            .collect::<Result<Vec<_>>>()?;
        let embeddings: Vec<Matrix> = cones.iter().map(|k| single(k).clone()).collect();
        let differentials = (0..ch.length() - 1)
            .map(|k| {
                let through = c.pre_compose(&embeddings[k + 1], &f.source().differentials()[k])?;
                c.kernel_lift(&f.components()[k], &cones[k], &through)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok((
            cones.iter().map(|k| k.vertex).collect(),
            differentials,
            embeddings,
        ))
    }

    pub fn cokernel(ch: &Ch, f: &Map) -> Result<Parts> {
        let c = ch.category();
        let cones = f
            .components()
            .iter()
            .map(|m| c.cokernel(m))
            .collect::<Result<Vec<_>>>()?;
        let projections: Vec<Matrix> = cones.iter().map(|k| single(k).clone()).collect();
        let differentials = (0..ch.length() - 1)
            .map(|k| {
                let through = c.pre_compose(&f.range().differentials()[k], &projections[k])?;
                c.cokernel_colift(&f.components()[k + 1], &cones[k + 1], &through)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok((
            cones.iter().map(|k| k.vertex).collect(),
            differentials,
            projections,
        ))
    }

    /// The vertex, and the components of the projections and injections.
    pub type Sum = (Vec<usize>, Vec<Matrix>, Vec<Vec<Matrix>>, Vec<Vec<Matrix>>);

    pub fn direct_sum(ch: &Ch, summands: &[Cx]) -> Result<Sum> {
        let c = ch.category();
        let sums = (0..ch.length())
            .map(|k| c.direct_sum(&summands.iter().map(|s| s.objects()[k]).collect::<Vec<_>>()))
            .collect::<Result<Vec<_>>>()?;
        let differentials = (0..ch.length() - 1)
            .map(|k| {
                let ds: Vec<_> = summands
                    .iter()
                    .map(|s| s.differentials()[k].clone())
                    .collect();
                c.direct_sum_functorial(&sums[k + 1], &ds, &sums[k])
            })
            .collect::<Result<Vec<_>>>()?;
        let projections = (0..summands.len())
            .map(|i| sums.iter().map(|b| b.projections[i].clone()).collect())
            .collect();
        let injections = (0..summands.len())
            .map(|i| sums.iter().map(|b| b.injections[i].clone()).collect())
            .collect();
        Ok((
            sums.iter().map(|b| b.vertex).collect(),
            differentials,
            projections,
            injections,
        ))
    }

    pub fn is_equal(c: &Mc, f: &Map, g: &Map) -> bool {
        f.source() == g.source()
            && f.range() == g.range()
            && f.components()
                .iter()
                .zip(g.components())
                .all(|(a, b)| c.is_equal_for_morphisms(a, b))
    }
}

/// A deterministic sequence of integers.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn matrix(&mut self, c: &Mc, rows: usize, cols: usize) -> Matrix {
        let p = u64::from(c.field().characteristic());
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| (self.next() % p) as u32).collect(),
        )
        .unwrap()
    }
}

/// A random complex: `d_1` of random rank, each `d_{k+1}` a random
/// combination of a basis of the left null space of `d_k`.
fn random_complex(ch: &Ch, rng: &mut Lcg, top: usize) -> Cx {
    let c = ch.category();
    let dims: Vec<usize> = (0..ch.length()).map(|_| rng.below(top + 1)).collect();
    let mut ds: Vec<Matrix> = Vec::new();
    for k in 1..dims.len() {
        let d = if k == 1 {
            let r = rng.below(dims[0].min(dims[1]) + 1);
            let (a, b) = (rng.matrix(c, dims[1], r), rng.matrix(c, r, dims[0]));
            c.pre_compose(&a, &b).unwrap()
        } else {
            let null = c.kernel(&ds[k - 2]).unwrap();
            let r = rng.matrix(c, dims[k], null.vertex);
            c.pre_compose(&r, &null.legs[0]).unwrap()
        };
        ds.push(d);
    }
    ch.complex(dims, ds).unwrap()
}

/// `λ · id + (s ; d + d ; s)` for a random `s`, a chain map `x → x`.
fn random_endomorphism(ch: &Ch, rng: &mut Lcg, x: &Cx) -> Map {
    let c = ch.category();
    let n = ch.length();
    let o = x.objects();
    // `s[k]: X_k → X_{k+1}`.
    let s: Vec<Matrix> = (0..n - 1).map(|k| rng.matrix(c, o[k], o[k + 1])).collect();
    let p = i64::from(c.field().characteristic());
    let lambda = (rng.next() as i64) % p;
    let components = (0..n)
        .map(|k| {
            let id = c.identity_morphism(&o[k]);
            let mut sum = c.zero_morphism(&o[k], &o[k]).unwrap();
            for _ in 0..lambda {
                sum = c.addition_for_morphisms(&sum, &id).unwrap();
            }
            if k + 1 < n {
                // `s_k ; d_{k+1}`, `d_{k+1}: X_{k+1} → X_k`.
                let t = c.pre_compose(&s[k], &x.differentials()[k]).unwrap();
                sum = c.addition_for_morphisms(&sum, &t).unwrap();
            }
            if k > 0 {
                let t = c.pre_compose(&x.differentials()[k - 1], &s[k - 1]).unwrap();
                sum = c.addition_for_morphisms(&sum, &t).unwrap();
            }
            sum
        })
        .collect();
    ch.chain_map(x, x, components).unwrap()
}

/// The inclusion of the cycles (with the zero differential).
fn cycles(ch: &Ch, x: &Cx) -> Map {
    let c = ch.category();
    let mut embeddings = vec![c.identity_morphism(&x.objects()[0])];
    for d in x.differentials() {
        embeddings.push(c.kernel(d).unwrap().legs[0].clone());
    }
    let dims: Vec<usize> = embeddings.iter().map(|e| e.rows()).collect();
    let zero = (1..dims.len())
        .map(|k| c.zero_morphism(&dims[k], &dims[k - 1]).unwrap())
        .collect();
    let z = ch.complex(dims, zero).unwrap();
    ch.chain_map(&z, x, embeddings).unwrap()
}

/// The chain maps of each kind, for a random complex of each window.
fn samples(p: u32, lowest: i64, length: usize, seed: u64) -> (Ch, Vec<Map>) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, lowest, length).unwrap();
    let mut rng = Lcg(seed);
    let mut maps = Vec::new();
    for _ in 0..4 {
        let x = random_complex(&ch, &mut rng, 7);
        let h = random_endomorphism(&ch, &mut rng, &x);
        let z = cycles(&ch, &x);
        let q = ch.cokernel(&z).unwrap().legs[0].clone();
        let k = ch.kernel(&h).unwrap().legs[0].clone();
        let kq = ch.cokernel(&k).unwrap().legs[0].clone();
        maps.extend([h, z, q, k, kq]);
    }
    (ch, maps)
}

const WINDOWS: [(u32, i64, usize, u64); 6] = [
    (2, 0, 3, 1),
    (3, -2, 4, 2),
    (5, 1, 5, 3),
    (2, 0, 6, 4),
    (3, 0, 1, 5),
    (7, -1, 2, 6),
];

#[test]
fn homology_agrees_with_fa69d4b() {
    for (p, lowest, length, seed) in WINDOWS {
        let (ch, maps) = samples(p, lowest, length, seed);
        for f in &maps {
            for x in [f.source(), f.range()] {
                for degree in lowest - 1..=lowest + length as i64 {
                    let old = first::homology_object(&ch, x, degree);
                    let new = ch.homology_object(x, degree);
                    match old {
                        Ok(h) => assert_eq!(new, Ok(h)),
                        Err(_) => assert!(matches!(new, Err(Error::OutOfRange { .. }))),
                    }
                }
            }
            for k in 0..length as i64 {
                let degree = lowest + k;
                assert_eq!(
                    ch.homology_morphism(f, degree),
                    first::homology_morphism(&ch, f, degree)
                );
            }
        }
    }
}

#[test]
fn kernels_cokernels_and_direct_sums_agree_with_fa69d4b() {
    for (p, lowest, length, seed) in WINDOWS {
        let (ch, maps) = samples(p, lowest, length, seed);
        for f in &maps {
            let parts = |cone: &ConeOf<Ch>| {
                (
                    cone.vertex.objects().to_vec(),
                    cone.vertex.differentials().to_vec(),
                    cone.legs[0].components().to_vec(),
                )
            };
            let kernel = ch.kernel(f).unwrap();
            assert_eq!(parts(&kernel), first::kernel(&ch, f).unwrap());
            assert!(
                kernel.legs[0].source() == &kernel.vertex && kernel.legs[0].range() == f.source()
            );
            let cokernel = ch.cokernel(f).unwrap();
            assert_eq!(parts(&cokernel), first::cokernel(&ch, f).unwrap());
            let summands = [f.source().clone(), f.range().clone(), f.source().clone()];
            let sum = ch.direct_sum(&summands).unwrap();
            let comps = |maps: &[Map]| -> Vec<Vec<Matrix>> {
                maps.iter().map(|m| m.components().to_vec()).collect()
            };
            assert_eq!(
                (
                    sum.vertex.objects().to_vec(),
                    sum.vertex.differentials().to_vec(),
                    comps(&sum.projections),
                    comps(&sum.injections),
                ),
                first::direct_sum(&ch, &summands).unwrap()
            );
            // The new complexes are complexes of the window, as fa69d4b
            // checked them.
            for x in [&kernel.vertex, &cokernel.vertex, &sum.vertex] {
                assert!(ch.is_well_defined_object(x));
            }
        }
    }
}

#[test]
fn long_exact_sequences_agree_with_fa69d4b() {
    for (p, lowest, length, seed) in WINDOWS {
        let (ch, maps) = samples(p, lowest, length, seed);
        for pair in maps.windows(2) {
            let (f, g) = (&pair[0], &pair[1]);
            let old = first::long_exact_sequence(&ch, f, g);
            assert_eq!(ch.long_exact_sequence(f, g), old);
            for degree in lowest..lowest + length as i64 {
                assert_eq!(
                    ch.connecting_morphism(f, g, degree),
                    first::connecting_morphism(&ch, f, g, degree)
                );
            }
        }
        // The short exact sequences among them (`k`, `k ; q` and `z`, `q`).
        let mut exact = 0;
        for i in 0..maps.len() / 5 {
            for (f, g) in [
                (&maps[5 * i + 3], &maps[5 * i + 4]),
                (&maps[5 * i + 1], &maps[5 * i + 2]),
            ] {
                let old = first::long_exact_sequence(&ch, f, g).unwrap();
                assert_eq!(ch.long_exact_sequence(f, g).unwrap(), old);
                ch.check_long_exact_sequence(f, g).unwrap();
                exact += 1;
            }
        }
        assert_eq!(exact, 8);
    }
}

#[test]
fn listing_agrees_with_fa69d4b() {
    for (p, length, top) in [(2, 3, 2), (2, 4, 2), (3, 3, 1), (2, 1, 2), (3, 2, 2)] {
        let c = MatrixCategory::new(p).unwrap();
        let ch = ChainComplexes::new(c, 0, length).unwrap();
        let mut rng = Lcg(u64::from(p) * 17 + length as u64);
        let objects: Vec<Cx> = (0..5).map(|_| random_complex(&ch, &mut rng, top)).collect();
        let limit = 1 << 16;
        for a in &objects {
            for b in &objects {
                let old = first::morphisms(&ch, a, b, limit).unwrap();
                let new = ch.morphisms(a, b, limit).unwrap();
                let new: Vec<Vec<Matrix>> = new.iter().map(|f| f.components().to_vec()).collect();
                assert_eq!(new, old);
                let n = old.len();
                for limit in [0, 1, n.saturating_sub(1), n, n + 1] {
                    let old = first::morphisms(&ch, a, b, limit);
                    let new = ch.morphisms(a, b, limit).map(|v| {
                        v.iter()
                            .map(|f| f.components().to_vec())
                            .collect::<Vec<_>>()
                    });
                    assert_eq!(new, old, "limit {limit}");
                }
                // Equality of the listed chain maps, against fa69d4b's.
                let listed = ch.morphisms(a, b, limit).unwrap();
                let others = ch.morphisms(b, a, limit).unwrap();
                for f in listed.iter().take(6) {
                    for g in listed.iter().take(6).chain(others.iter().take(2)) {
                        assert_eq!(ch.is_equal_for_morphisms(f, g), first::is_equal(&c, f, g));
                    }
                }
            }
        }
    }
}

#[test]
fn short_exactness_agrees_with_fa69d4b() {
    for (p, lowest, length, seed) in WINDOWS {
        let (ch, maps) = samples(p, lowest, length, seed);
        for f in &maps {
            for g in &maps {
                let old = first::check_short_exact(&ch, f, g);
                let new = ch.connecting_morphism(f, g, lowest).map(|_| ());
                match old {
                    Ok(()) => assert_eq!(new, Ok(())),
                    Err(e) => assert_eq!(new, Err(e)),
                }
            }
        }
    }
}
