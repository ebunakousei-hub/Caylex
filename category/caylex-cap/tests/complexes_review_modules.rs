//! Complexes of modules over `F_2[Z/2]` (review of round 6, 2026-11-28): an
//! abelian category that is not semisimple, where the trivial module `k`
//! is not projective, quasi-isomorphisms need not be homotopy
//! equivalences, and acyclic complexes need not be contractible.
//!
//! - The connecting morphism through the pullback, where no lift of the
//!   cycles along `g_k` exists (checked), on `0 → k → P → k → 0` placed in
//!   a complex, and on random short exact sequences `0 → ker φ → X →
//!   coker → 0`; against the connecting morphism of the underlying vector
//!   spaces (the forgetful functor is exact, and the kernels and cokernels
//!   are the canonical ones of the matrices at the one object, so the two
//!   are equal as matrices).
//! - Homotopies, contractibility and homotopy equivalences (by the cone)
//!   against a brute-force search over module maps listed here, independent
//!   of the homomorphism structure: every matrix that commutes with the
//!   action.
use caylex_bsgs::PermutationGroup;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::representations::{RepMap, Representation, Representations};
use caylex_cap::{
    Category, FiniteHomSets, HasCokernels, HasKernels, HasLifts, HasZeroObject, IsomorphismTests,
    Matrix, MatrixCategory, PreAdditive, additive::derived,
};
use caylex_permutation::Permutation;

const LIMIT: usize = 1 << 16;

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
}

/// `Z/2` over `F_2`, with the matrices and the generator `σ`.
struct Z2 {
    reps: Representations,
    f2: MatrixCategory,
    sigma: u32,
}

impl Z2 {
    fn new() -> Z2 {
        let group = PermutationGroup::new(2, vec![Permutation::new(vec![1, 0]).unwrap()]).unwrap();
        let reps = Representations::of_group(&group, 2, 10).unwrap();
        let generators = reps.category().generating_set();
        assert_eq!(generators.len(), 1);
        let sigma = generators[0];
        Z2 {
            f2: *reps.field(),
            reps,
            sigma,
        }
    }
    fn m(&self, rows: usize, cols: usize, entries: &[u32]) -> Matrix {
        self.f2.matrix(rows, cols, entries.to_vec()).unwrap()
    }
    /// The module `F_2^n` with `σ` acting by `s`.
    fn module(&self, s: Matrix) -> Representation {
        let n = s.rows();
        self.reps.from_generators(vec![n], vec![s]).unwrap()
    }
    fn trivial(&self) -> Representation {
        self.reps.trivial()
    }
    fn regular(&self) -> Representation {
        self.module(self.m(2, 2, &[0, 1, 1, 0]))
    }
    fn action<'a>(&self, m: &'a Representation) -> &'a Matrix {
        m.map(self.sigma)
    }
    /// `k^a ⊕ P^b` in a random basis.
    fn random_module(&self, rng: &mut Lcg, a: usize, b: usize) -> Representation {
        let n = a + 2 * b;
        let mut s = vec![0u32; n * n];
        for i in 0..a {
            s[i * n + i] = 1;
        }
        for j in 0..b {
            let (u, v) = (a + 2 * j, a + 2 * j + 1);
            s[u * n + v] = 1;
            s[v * n + u] = 1;
        }
        let s = self.m(n, n, &s);
        let (t, inverse) = loop {
            let t = self.m(
                n,
                n,
                &(0..n * n).map(|_| rng.below(2) as u32).collect::<Vec<_>>(),
            );
            if let Ok(inverse) = self.f2.inverse(&t) {
                break (t, inverse);
            }
        };
        let conjugate = self
            .f2
            .pre_compose(&self.f2.pre_compose(&inverse, &s).unwrap(), &t)
            .unwrap();
        self.module(conjugate)
    }
    /// A random module of dimension at most `max` (at most 3).
    fn small_module(&self, rng: &mut Lcg, max: usize) -> Representation {
        let shapes: Vec<(usize, usize)> = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0)]
            .into_iter()
            .filter(|&(a, b)| a + 2 * b <= max)
            .collect();
        let (a, b) = shapes[rng.below(shapes.len())];
        self.random_module(rng, a, b)
    }
    /// Every module map `m → n`: the matrices `φ` with `σ_m φ = φ σ_n`, all
    /// `2^{dim m · dim n}` of them tested (independent of the homomorphism
    /// structure).
    fn homs(&self, m: &Representation, n: &Representation) -> Vec<Matrix> {
        let (r, c) = (m.dimension(), n.dimension());
        let mut out = Vec::new();
        for bits in 0u64..1 << (r * c) {
            let phi = self.m(
                r,
                c,
                &(0..r * c)
                    .map(|i| ((bits >> i) & 1) as u32)
                    .collect::<Vec<_>>(),
            );
            let left = self.f2.pre_compose(self.action(m), &phi).unwrap();
            let right = self.f2.pre_compose(&phi, self.action(n)).unwrap();
            if left == right {
                out.push(phi);
            }
        }
        out
    }
    fn map(&self, m: &Representation, n: &Representation, phi: Matrix) -> RepMap {
        self.reps.morphism(m, n, vec![phi]).unwrap()
    }
    /// A random complex over `ch` of modules of dimension at most `max`.
    fn random_complex(
        &self,
        ch: &ChainComplexes<Representations>,
        rng: &mut Lcg,
        max: usize,
    ) -> ChainComplex<Representations> {
        let objects: Vec<Representation> = (0..ch.length())
            .map(|_| self.small_module(rng, max))
            .collect();
        let mut ds: Vec<RepMap> = Vec::new();
        for k in 1..ch.length() {
            let candidates: Vec<Matrix> = self
                .homs(&objects[k], &objects[k - 1])
                .into_iter()
                .filter(|h| {
                    k == 1
                        || self
                            .f2
                            .is_zero_for_morphisms(
                                &self.f2.pre_compose(h, &ds[k - 2].components()[0]).unwrap(),
                            )
                            .unwrap()
                })
                .collect();
            let d = candidates[rng.below(candidates.len())].clone();
            ds.push(self.map(&objects[k], &objects[k - 1], d));
        }
        ch.complex(objects, ds).unwrap()
    }
    /// A random chain map, from the listing of the crate.
    fn random_map(
        &self,
        ch: &ChainComplexes<Representations>,
        rng: &mut Lcg,
        x: &ChainComplex<Representations>,
        y: &ChainComplex<Representations>,
    ) -> ChainMap<Representations> {
        let listed = ch.morphisms(x, y, LIMIT).unwrap();
        listed[rng.below(listed.len())].clone()
    }
    /// The underlying complex of vector spaces.
    fn underlying(
        &self,
        mat: &ChainComplexes<MatrixCategory>,
        x: &ChainComplex<Representations>,
    ) -> ChainComplex<MatrixCategory> {
        mat.complex(
            x.objects().iter().map(|o| o.dimension()).collect(),
            x.differentials()
                .iter()
                .map(|d| d.components()[0].clone())
                .collect(),
        )
        .unwrap()
    }
    fn underlying_map(
        &self,
        mat: &ChainComplexes<MatrixCategory>,
        f: &ChainMap<Representations>,
    ) -> ChainMap<MatrixCategory> {
        mat.chain_map(
            &self.underlying(mat, f.source()),
            &self.underlying(mat, f.range()),
            f.components()
                .iter()
                .map(|c| c.components()[0].clone())
                .collect(),
        )
        .unwrap()
    }
}

/// Matrices of module maps composed and added (the one object).
fn matrix_of(phi: &RepMap) -> &Matrix {
    &phi.components()[0]
}

/// Whether `f ≃ g`, by listing every family of module maps `h_k: X_k →
/// Y_{k+1}` (with [`Z2::homs`]) and testing `f − g = d h + h d`.
fn brute_force_homotopic(
    z2: &Z2,
    f: &ChainMap<Representations>,
    g: &ChainMap<Representations>,
) -> bool {
    let c = &z2.f2;
    let (x, y) = (f.source(), f.range());
    let length = x.objects().len();
    let difference: Vec<Matrix> = f
        .components()
        .iter()
        .zip(g.components())
        .map(|(a, b)| {
            c.subtraction_for_morphisms(matrix_of(a), matrix_of(b))
                .unwrap()
        })
        .collect();
    let homs: Vec<Vec<Matrix>> = (0..length - 1)
        .map(|k| z2.homs(&x.objects()[k], &y.objects()[k + 1]))
        .collect();
    let mut choice = vec![0usize; length - 1];
    loop {
        let fits = (0..length).all(|k| {
            let (a, b) = (x.objects()[k].dimension(), y.objects()[k].dimension());
            let mut sum = c.zero_morphism(&a, &b).unwrap();
            if k + 1 < length {
                let up = c
                    .pre_compose(&homs[k][choice[k]], matrix_of(&y.differentials()[k]))
                    .unwrap();
                sum = c.addition_for_morphisms(&sum, &up).unwrap();
            }
            if k > 0 {
                let down = c
                    .pre_compose(
                        matrix_of(&x.differentials()[k - 1]),
                        &homs[k - 1][choice[k - 1]],
                    )
                    .unwrap();
                sum = c.addition_for_morphisms(&sum, &down).unwrap();
            }
            sum == difference[k]
        });
        if fits {
            return true;
        }
        let mut k = length - 1;
        loop {
            if k == 0 {
                return false;
            }
            k -= 1;
            choice[k] += 1;
            if choice[k] < homs[k].len() {
                break;
            }
            choice[k] = 0;
        }
    }
}

/// Every chain map `x → y`, listed from [`Z2::homs`] (degree by degree,
/// keeping the families that commute with the differentials).
fn brute_force_chain_maps(
    z2: &Z2,
    ch: &ChainComplexes<Representations>,
    x: &ChainComplex<Representations>,
    y: &ChainComplex<Representations>,
) -> Vec<ChainMap<Representations>> {
    let c = &z2.f2;
    let length = x.objects().len();
    let mut families: Vec<Vec<Matrix>> = vec![Vec::new()];
    for k in 0..length {
        let homs = z2.homs(&x.objects()[k], &y.objects()[k]);
        let mut next = Vec::new();
        for family in &families {
            for h in &homs {
                let commutes = k == 0 || {
                    let left = c
                        .pre_compose(matrix_of(&x.differentials()[k - 1]), &family[k - 1])
                        .unwrap();
                    let right = c
                        .pre_compose(h, matrix_of(&y.differentials()[k - 1]))
                        .unwrap();
                    left == right
                };
                if commutes {
                    let mut longer = family.clone();
                    longer.push(h.clone());
                    next.push(longer);
                }
            }
        }
        families = next;
    }
    families
        .into_iter()
        .map(|family| {
            let components = family
                .into_iter()
                .enumerate()
                .map(|(k, h)| z2.map(&x.objects()[k], &y.objects()[k], h))
                .collect();
            ch.chain_map(x, y, components).unwrap()
        })
        .collect()
}

/// Whether `f` is a homotopy equivalence, by brute force: some chain map
/// `g: Y → X` with `f ; g ≃ id_X` and `g ; f ≃ id_Y`.
fn brute_force_equivalence(
    z2: &Z2,
    ch: &ChainComplexes<Representations>,
    f: &ChainMap<Representations>,
) -> bool {
    let (x, y) = (f.source(), f.range());
    let (id_x, id_y) = (ch.identity_morphism(x), ch.identity_morphism(y));
    brute_force_chain_maps(z2, ch, y, x).iter().any(|g| {
        brute_force_homotopic(z2, &ch.pre_compose(f, g).unwrap(), &id_x)
            && brute_force_homotopic(z2, &ch.pre_compose(g, f).unwrap(), &id_y)
    })
}

/// Whether `H_k(f)` is an isomorphism in every degree.
fn is_quasi_isomorphism(
    ch: &ChainComplexes<Representations>,
    f: &ChainMap<Representations>,
) -> bool {
    (0..ch.length() as i64).all(|k| {
        let h = ch.homology_morphism(f, ch.lowest_degree() + k).unwrap();
        ch.category().is_isomorphism(&h).unwrap()
    })
}

/// `0 → k → P → k → 0`, placed as a short exact sequence of complexes in
/// degrees `0, 1`: `A = (k –0→ k)`, `B = (P –ε→ k)`, `C = (k → 0)`, with `f
/// = (socle, id)` and `g = (ε, 0)`, `ε` the augmentation. The cycles `Z_1(C)
/// = k` do not lift along `g_1 = ε` (every map `k → P` lands in the socle,
/// which `ε` kills), so `δ_1` goes through the pullback; it is an
/// isomorphism `H_1(C) = k → H_0(A) = k` (the class of `1 ∈ k` lifts to `e
/// ∈ P`, whose differential is `1`).
#[test]
fn the_pullback_route_on_a_non_split_extension() {
    let z2 = Z2::new();
    let reps = &z2.reps;
    let (k, p) = (z2.trivial(), z2.regular());
    let zero = reps.zero_object().unwrap();
    let ch = ChainComplexes::new(reps.clone(), 0, 2).unwrap();
    let epsilon = z2.map(&p, &k, z2.m(2, 1, &[1, 1]));
    let socle = z2.map(&k, &p, z2.m(1, 2, &[1, 1]));
    let a = ch
        .complex(
            vec![k.clone(), k.clone()],
            vec![reps.zero_morphism(&k, &k).unwrap()],
        )
        .unwrap();
    let b = ch
        .complex(vec![k.clone(), p.clone()], vec![epsilon.clone()])
        .unwrap();
    let c = ch
        .complex(
            vec![zero.clone(), k.clone()],
            vec![reps.zero_morphism(&k, &zero).unwrap()],
        )
        .unwrap();
    let f = ch
        .chain_map(&a, &b, vec![reps.identity_morphism(&k), socle])
        .unwrap();
    let g = ch
        .chain_map(
            &b,
            &c,
            vec![reps.zero_morphism(&k, &zero).unwrap(), epsilon.clone()],
        )
        .unwrap();
    // No lift of `id_k` (the cycles of `C` at 1) along `ε`.
    assert!(
        reps.lift(&reps.identity_morphism(&k), &epsilon)
            .unwrap()
            .is_none()
    );
    let delta = ch.connecting_morphism(&f, &g, 1).unwrap();
    assert!(reps.is_isomorphism(&delta).unwrap());
    assert_eq!(delta.source().dimension(), 1);
    ch.check_long_exact_sequence(&f, &g).unwrap();
    // The underlying vector spaces give the same map.
    let mat = ChainComplexes::new(z2.f2, 0, 2).unwrap();
    let (uf, ug) = (z2.underlying_map(&mat, &f), z2.underlying_map(&mat, &g));
    assert_eq!(
        matrix_of(&delta),
        &mat.connecting_morphism(&uf, &ug, 1).unwrap()
    );
}

/// On random short exact sequences `0 → ker φ → X → coker(ker φ) → 0` of
/// complexes of modules: the long exact sequence is exact, and equal, map
/// for map, to that of the underlying complexes of vector spaces; the
/// pullback route is taken (no lift of the cycles along `g_k`) in some of
/// them.
#[test]
fn connecting_morphisms_of_modules_against_vector_spaces() {
    let z2 = Z2::new();
    let reps = &z2.reps;
    let mut rng = Lcg(2026);
    let mut through_pullback = 0;
    for length in [2, 3] {
        let ch = ChainComplexes::new(reps.clone(), 0, length).unwrap();
        let mat = ChainComplexes::new(z2.f2, 0, length).unwrap();
        for _ in 0..12 {
            let x = z2.random_complex(&ch, &mut rng, 3);
            let y = z2.random_complex(&ch, &mut rng, 3);
            let phi = z2.random_map(&ch, &mut rng, &x, &y);
            let kernel = ch.kernel(&phi).unwrap();
            let f = kernel.legs[0].clone();
            let cokernel = ch.cokernel(&f).unwrap();
            let g = cokernel.legs[0].clone();
            ch.check_long_exact_sequence(&f, &g).unwrap();
            let les = ch.long_exact_sequence(&f, &g).unwrap();
            let (uf, ug) = (z2.underlying_map(&mat, &f), z2.underlying_map(&mat, &g));
            let vector_spaces = mat.long_exact_sequence(&uf, &ug).unwrap();
            assert_eq!(les.len(), vector_spaces.len());
            for (m, v) in les.iter().zip(&vector_spaces) {
                assert_eq!(matrix_of(m), v);
            }
            // Whether the cycles of `C` lift along `g_k`.
            let cx = g.range();
            for k in 1..length {
                let incoming = if k + 1 < length {
                    cx.differentials()[k].clone()
                } else {
                    reps.zero_morphism(&reps.zero_object().unwrap(), &cx.objects()[k])
                        .unwrap()
                };
                let outgoing = cx.differentials()[k - 1].clone();
                let h = derived::homology(reps, &incoming, &outgoing).unwrap();
                if reps
                    .lift(&h.kernel.legs[0], &g.components()[k])
                    .unwrap()
                    .is_none()
                {
                    through_pullback += 1;
                }
            }
        }
    }
    assert!(through_pullback > 0);
    eprintln!("degrees through the pullback: {through_pullback}");
}

/// The disk `(M –id→ M)` in window positions `at`, `at + 1`: contractible.
fn disk(
    ch: &ChainComplexes<Representations>,
    reps: &Representations,
    m: &Representation,
    at: usize,
) -> ChainComplex<Representations> {
    let zero = reps.zero_object().unwrap();
    let object = |j: usize| {
        if j == at || j == at + 1 {
            m.clone()
        } else {
            zero.clone()
        }
    };
    let differentials = (0..ch.length() - 1)
        .map(|j| {
            if j == at {
                reps.identity_morphism(m)
            } else {
                reps.zero_morphism(&object(j + 1), &object(j)).unwrap()
            }
        })
        .collect();
    ch.complex((0..ch.length()).map(object).collect(), differentials)
        .unwrap()
}

/// Homotopies and contractibility of random complexes of modules against
/// brute force.
#[test]
fn homotopies_of_modules_against_brute_force() {
    let z2 = Z2::new();
    let reps = &z2.reps;
    let mut rng = Lcg(77);
    let (mut homotopic, mut not_homotopic) = (0, 0);
    let (mut acyclic_not_contractible, mut contractibles) = (0, 0);
    for length in [1, 2, 3] {
        let ch = ChainComplexes::new(reps.clone(), -1, length).unwrap();
        for _ in 0..10 {
            let x = z2.random_complex(&ch, &mut rng, 3);
            let y = z2.random_complex(&ch, &mut rng, 3);
            let f = z2.random_map(&ch, &mut rng, &x, &y);
            let g = z2.random_map(&ch, &mut rng, &x, &y);
            let answer = ch.are_homotopic(&f, &g).unwrap();
            assert_eq!(answer, brute_force_homotopic(&z2, &f, &g));
            if let Some(h) = ch.homotopy_between(&f, &g).unwrap() {
                assert!(ch.is_homotopy_between(&h, &f, &g).unwrap());
                homotopic += 1;
            } else {
                not_homotopic += 1;
            }
            // `f ≃ f + d h + h d` for a random family of module maps `h`.
            let h = (0..length - 1)
                .map(|k| {
                    let homs = reps
                        .morphisms(&x.objects()[k], &y.objects()[k + 1], LIMIT)
                        .unwrap();
                    homs[rng.below(homs.len())].clone()
                })
                .collect();
            let h = ch.chain_homotopy(&x, &y, h).unwrap();
            let moved = ch
                .addition_for_morphisms(&f, &ch.homotopic_map(&h).unwrap())
                .unwrap();
            assert!(ch.are_homotopic(&moved, &f).unwrap());
            // Contractible: `id ≃ 0`; the disks are.
            let mut tested = vec![x.clone()];
            if length >= 2 {
                tested.push(disk(&ch, reps, &x.objects()[0], rng.below(length - 1)));
            }
            for z in tested {
                let contractible = ch.is_contractible(&z).unwrap();
                let id = ch.identity_morphism(&z);
                let zero = ch.zero_morphism(&z, &z).unwrap();
                assert_eq!(contractible, brute_force_homotopic(&z2, &id, &zero));
                let acyclic = (0..length as i64)
                    .all(|k| ch.homology_object(&z, k - 1).unwrap().dimension() == 0);
                if contractible {
                    assert!(acyclic);
                }
                contractibles += usize::from(contractible);
                acyclic_not_contractible += usize::from(acyclic && !contractible);
            }
        }
    }
    assert!(homotopic > 0 && not_homotopic > 0 && contractibles > 0);
    eprintln!(
        "homotopic {homotopic}, not {not_homotopic}; contractible {contractibles}, \
         acyclic but not contractible {acyclic_not_contractible}"
    );
}

/// Homotopy equivalences by the cone against brute force (a chain map `g`
/// back with `f ; g ≃ id` and `g ; f ≃ id`), on random maps of small
/// complexes of modules and on inclusions `X → X ⊕ D` (`D` a disk, so a
/// homotopy equivalence); a homotopy equivalence is a quasi-isomorphism,
/// and quasi-isomorphisms that are not equivalences turn up.
#[test]
fn homotopy_equivalences_of_modules_against_brute_force() {
    let z2 = Z2::new();
    let reps = &z2.reps;
    let mut rng = Lcg(4711);
    let (mut equivalences, mut not, mut quasi_only) = (0, 0, 0);
    for length in [1, 2, 3] {
        let ch = ChainComplexes::new(reps.clone(), 0, length).unwrap();
        for _ in 0..8 {
            let x = z2.random_complex(&ch, &mut rng, 2);
            let y = z2.random_complex(&ch, &mut rng, 2);
            let mut candidates = vec![z2.random_map(&ch, &mut rng, &x, &y)];
            if length >= 2 {
                let at = rng.below(length - 1);
                let d = disk(&ch, reps, &z2.trivial(), at);
                let sum =
                    caylex_cap::HasDirectSums::direct_sum(&ch, &[x.clone(), d.clone()]).unwrap();
                let into_disk = z2.random_map(&ch, &mut rng, &x, &d);
                candidates.push(
                    caylex_cap::HasDirectSums::universal_morphism_into_direct_sum(
                        &ch,
                        &sum,
                        &x,
                        &[ch.identity_morphism(&x), into_disk],
                    )
                    .unwrap(),
                );
            }
            for f in &candidates {
                let equivalence = ch.is_homotopy_equivalence(f).unwrap();
                assert_eq!(equivalence, brute_force_equivalence(&z2, &ch, f));
                let quasi = is_quasi_isomorphism(&ch, f);
                if equivalence {
                    assert!(quasi);
                }
                equivalences += usize::from(equivalence);
                not += usize::from(!equivalence);
                quasi_only += usize::from(quasi && !equivalence);
            }
        }
    }
    assert!(equivalences > 0 && not > 0);
    eprintln!("equivalences {equivalences}, not {not}, quasi-isomorphisms only {quasi_only}");
}

/// Quasi-isomorphisms that are not homotopy equivalences, and an acyclic
/// complex that is not contractible: `k[1] → (P –ε→ k)` (the socle in
/// degree 1), and `0 → (k → P → k)` (the non-split extension as a complex).
#[test]
fn quasi_isomorphisms_that_are_not_homotopy_equivalences() {
    let z2 = Z2::new();
    let reps = &z2.reps;
    let (k, p) = (z2.trivial(), z2.regular());
    let zero = reps.zero_object().unwrap();
    let epsilon = z2.map(&p, &k, z2.m(2, 1, &[1, 1]));
    let socle = z2.map(&k, &p, z2.m(1, 2, &[1, 1]));
    let two = ChainComplexes::new(reps.clone(), 0, 2).unwrap();
    let x = two
        .complex(
            vec![zero.clone(), k.clone()],
            vec![reps.zero_morphism(&k, &zero).unwrap()],
        )
        .unwrap();
    let y = two
        .complex(vec![k.clone(), p.clone()], vec![epsilon.clone()])
        .unwrap();
    let f = two
        .chain_map(
            &x,
            &y,
            vec![reps.zero_morphism(&zero, &k).unwrap(), socle.clone()],
        )
        .unwrap();
    assert!(is_quasi_isomorphism(&two, &f));
    assert!(!two.is_homotopy_equivalence(&f).unwrap());
    assert!(!brute_force_equivalence(&z2, &two, &f));
    let three = ChainComplexes::new(reps.clone(), 0, 3).unwrap();
    let e = three
        .complex(vec![k.clone(), p.clone(), k.clone()], vec![epsilon, socle])
        .unwrap();
    assert!((0..3).all(|n| three.homology_object(&e, n).unwrap().dimension() == 0));
    assert!(!three.is_contractible(&e).unwrap());
    let z = three.zero_object().unwrap();
    let from_zero = three.zero_morphism(&z, &e).unwrap();
    assert!(is_quasi_isomorphism(&three, &from_zero));
    assert!(!three.is_homotopy_equivalence(&from_zero).unwrap());
    assert!(!brute_force_equivalence(&z2, &three, &from_zero));
}
