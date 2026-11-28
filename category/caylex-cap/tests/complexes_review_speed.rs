//! Differential tests of the speed work of the review of round 6
//! (2026-11-28) against the algorithms it replaced, written here with the
//! public API exactly as round 6 computed them:
//!
//! - `homotopy_between`: the dense block system with the sizes from
//!   `hom_structure_on_objects`, solved by one lift (the new code reads the
//!   sizes off the blocks and assembles the same system): the same homotopy,
//!   component for component, or the same `None`;
//! - `is_homotopy_equivalence`: whether the mapping cone is contractible
//!   (the new code solves two one-sided systems): the same answer;
//!
//! on random complexes and maps over `F_2`, `F_3`, `F_5` and over the
//! modules of `F_2[Z/2]`, homotopy equivalences included; and, at the top
//! edge of `i64`, where the cone has no window, the answer of the same
//! complexes one degree lower.
use caylex_bsgs::PermutationGroup;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::representations::{Representation, Representations};
use caylex_cap::{
    Category, FiniteHomSets, HasDirectSums, HasHomomorphismStructure, HasKernels, HasLifts,
    HasZeroObject, Matrix, MatrixCategory, PreAdditive, Result,
};
use caylex_permutation::Permutation;

const LIMIT: usize = 1 << 14;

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
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = u64::from(c.field().characteristic());
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| (self.next() % p) as u32).collect(),
        )
        .unwrap()
    }
}

/// The homotopy of round 6: the dense system with the sizes `H(a, b)` from
/// `hom_structure_on_objects`, one lift.
fn old_homotopy_between<C>(
    ch: &ChainComplexes<C>,
    f: &ChainMap<C>,
    g: &ChainMap<C>,
) -> Result<Option<Vec<C::Morphism>>>
where
    C: HasHomomorphismStructure<Values = MatrixCategory> + PreAdditive + Clone + PartialEq,
{
    let c = ch.category();
    let v = c.hom_structure_category();
    let (x, y) = (f.source(), f.range());
    let n = ch.length();
    let difference = ch.subtraction_for_morphisms(f, g)?;
    let unknowns: Vec<usize> = (0..n - 1)
        .map(|k| c.hom_structure_on_objects(&x.objects()[k], &y.objects()[k + 1]))
        .collect::<Result<_>>()?;
    let equations: Vec<usize> = (0..n)
        .map(|k| c.hom_structure_on_objects(&x.objects()[k], &y.objects()[k]))
        .collect::<Result<_>>()?;
    let starts = |sizes: &[usize]| -> Vec<usize> {
        sizes
            .iter()
            .scan(0, |at, &m| {
                let here = *at;
                *at += m;
                Some(here)
            })
            .collect()
    };
    let (row_at, col_at) = (starts(&unknowns), starts(&equations));
    let (rows, cols) = (
        unknowns.iter().sum::<usize>(),
        equations.iter().sum::<usize>(),
    );
    let mut entries = vec![0u32; rows * cols];
    let mut place = |block: &Matrix, row: usize, col: usize| {
        for i in 0..block.rows() {
            for j in 0..block.cols() {
                entries[(row + i) * cols + col + j] = block.entry(i, j);
            }
        }
    };
    for k in 0..n - 1 {
        let same = c.hom_structure_on_morphisms(
            &c.identity_morphism(&x.objects()[k]),
            &y.differentials()[k],
        )?;
        place(&same, row_at[k], col_at[k]);
        let next = c.hom_structure_on_morphisms(
            &x.differentials()[k],
            &c.identity_morphism(&y.objects()[k + 1]),
        )?;
        place(&next, row_at[k], col_at[k + 1]);
    }
    let system = v.matrix(rows, cols, entries)?;
    let mut target = Vec::with_capacity(cols);
    for component in difference.components() {
        target.extend_from_slice(c.interpret_morphism(component)?.entries());
    }
    let target = v.matrix(1, cols, target)?;
    let Some(solution) = v.lift(&target, &system)? else {
        return Ok(None);
    };
    (0..n - 1)
        .map(|k| {
            let part = solution.entries()[row_at[k]..row_at[k] + unknowns[k]].to_vec();
            let part = v.matrix(1, unknowns[k], part)?;
            c.interpret_as_morphism(&x.objects()[k], &y.objects()[k + 1], &part)
        })
        .collect::<Result<Vec<_>>>()
        .map(Some)
}

/// The homotopy equivalence of round 6: whether the mapping cone is
/// contractible.
fn old_is_homotopy_equivalence<C>(ch: &ChainComplexes<C>, f: &ChainMap<C>) -> bool
where
    C: HasHomomorphismStructure<Values = MatrixCategory>
        + HasDirectSums
        + HasZeroObject
        + Clone
        + PartialEq,
{
    let cone = ch.mapping_cone(f).unwrap();
    cone.complexes.is_contractible(&cone.cone).unwrap()
}

fn random_complex(
    ch: &ChainComplexes<MatrixCategory>,
    rng: &mut Lcg,
    top: usize,
) -> ChainComplex<MatrixCategory> {
    let c = *ch.category();
    let dims: Vec<usize> = (0..ch.length()).map(|_| rng.below(top + 1)).collect();
    let mut ds: Vec<Matrix> = Vec::new();
    for k in 1..dims.len() {
        let d = if k == 1 {
            rng.matrix(&c, dims[1], dims[0])
        } else {
            let kernel = c.kernel(&ds[k - 2]).unwrap();
            c.pre_compose(&rng.matrix(&c, dims[k], kernel.vertex), &kernel.legs[0])
                .unwrap()
        };
        ds.push(d);
    }
    ch.complex(dims, ds).unwrap()
}

/// `f + d h + h d` for a random `h`.
fn moved<C: PreAdditive + Clone + PartialEq>(
    ch: &ChainComplexes<C>,
    f: &ChainMap<C>,
    h: Vec<C::Morphism>,
) -> ChainMap<C> {
    let h = ch.chain_homotopy(f.source(), f.range(), h).unwrap();
    ch.addition_for_morphisms(f, &ch.homotopic_map(&h).unwrap())
        .unwrap()
}

/// A random chain map from the listing (small complexes), or a map
/// homotopic to the identity, or the inclusion into a sum with a disk.
fn candidates(
    ch: &ChainComplexes<MatrixCategory>,
    rng: &mut Lcg,
    x: &ChainComplex<MatrixCategory>,
    y: &ChainComplex<MatrixCategory>,
) -> Vec<ChainMap<MatrixCategory>> {
    let c = *ch.category();
    let n = ch.length();
    let mut out = Vec::new();
    let listed = ch.morphisms(x, y, LIMIT).unwrap();
    out.push(listed[rng.below(listed.len())].clone());
    let hx = (0..n - 1)
        .map(|k| rng.matrix(&c, x.objects()[k], x.objects()[k + 1]))
        .collect();
    out.push(moved(ch, &ch.identity_morphism(x), hx));
    let hy = (0..n - 1)
        .map(|k| rng.matrix(&c, x.objects()[k], y.objects()[k + 1]))
        .collect();
    out.push(moved(ch, &listed[rng.below(listed.len())], hy));
    if n >= 2 {
        // `X → X ⊕ D`, `D = (F^m –id→ F^m)` at positions `at`, `at + 1`.
        let at = rng.below(n - 1);
        let m = 1 + rng.below(2);
        let dims: Vec<usize> = (0..n)
            .map(|j| if j == at || j == at + 1 { m } else { 0 })
            .collect();
        let ds = (0..n - 1)
            .map(|j| {
                if j == at {
                    c.identity_morphism(&m)
                } else {
                    c.zero_morphism(&dims[j + 1], &dims[j]).unwrap()
                }
            })
            .collect();
        let d = ch.complex(dims, ds).unwrap();
        let sum = ch.direct_sum(&[x.clone(), d.clone()]).unwrap();
        let to_d = ch.zero_morphism(x, &d).unwrap();
        out.push(
            ch.universal_morphism_into_direct_sum(&sum, x, &[ch.identity_morphism(x), to_d])
                .unwrap(),
        );
    }
    out
}

#[test]
fn homotopies_and_equivalences_agree_with_round_6_over_matrices() {
    let mut rng = Lcg(424242);
    let (mut found, mut none, mut equivalences, mut not) = (0, 0, 0, 0);
    for p in [2, 3, 5] {
        let c = MatrixCategory::new(p).unwrap();
        for length in 1..=4 {
            let ch = ChainComplexes::new(c, -1, length).unwrap();
            for _ in 0..6 {
                let x = random_complex(&ch, &mut rng, 2);
                let y = random_complex(&ch, &mut rng, 2);
                for f in candidates(&ch, &mut rng, &x, &y) {
                    // Against every other candidate with the same ends.
                    let g = if f.range() == &y {
                        let listed = ch.morphisms(&x, &y, LIMIT).unwrap();
                        listed[rng.below(listed.len())].clone()
                    } else {
                        ch.identity_morphism(f.source())
                    };
                    let g = if g.range() == f.range() { g } else { f.clone() };
                    for (a, b) in [(&f, &g), (&f, &f)] {
                        let new = ch
                            .homotopy_between(a, b)
                            .unwrap()
                            .map(|h| h.components().to_vec());
                        assert_eq!(new, old_homotopy_between(&ch, a, b).unwrap());
                        found += usize::from(new.is_some());
                        none += usize::from(new.is_none());
                    }
                    let answer = ch.is_homotopy_equivalence(&f).unwrap();
                    assert_eq!(answer, old_is_homotopy_equivalence(&ch, &f));
                    equivalences += usize::from(answer);
                    not += usize::from(!answer);
                }
            }
        }
    }
    assert!(found > 0 && none > 0 && equivalences > 0 && not > 0);
}

/// `Z/2` over `F_2`: modules `k^a ⊕ P^b` in random bases.
fn z2() -> (Representations, u32) {
    let group = PermutationGroup::new(2, vec![Permutation::new(vec![1, 0]).unwrap()]).unwrap();
    let reps = Representations::of_group(&group, 2, 10).unwrap();
    let sigma = reps.category().generating_set()[0];
    (reps, sigma)
}

fn module(reps: &Representations, rng: &mut Lcg, max: usize) -> Representation {
    let f2 = reps.field();
    let shapes: Vec<(usize, usize)> = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)]
        .into_iter()
        .filter(|&(a, b)| a + 2 * b <= max)
        .collect();
    let (a, b) = shapes[rng.below(shapes.len())];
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
    let s = f2.matrix(n, n, s).unwrap();
    let (t, inverse) = loop {
        let t = rng.matrix(f2, n, n);
        if let Ok(inverse) = caylex_cap::IsomorphismTests::inverse(f2, &t) {
            break (t, inverse);
        }
    };
    let s = f2
        .pre_compose(&f2.pre_compose(&inverse, &s).unwrap(), &t)
        .unwrap();
    reps.from_generators(vec![n], vec![s]).unwrap()
}

fn module_complex(
    ch: &ChainComplexes<Representations>,
    rng: &mut Lcg,
    max: usize,
) -> ChainComplex<Representations> {
    let reps = ch.category();
    let objects: Vec<Representation> = (0..ch.length()).map(|_| module(reps, rng, max)).collect();
    let mut ds = Vec::new();
    for k in 1..objects.len() {
        let homs: Vec<_> = reps
            .morphisms(&objects[k], &objects[k - 1], LIMIT)
            .unwrap()
            .into_iter()
            .filter(|d| {
                k == 1
                    || reps
                        .is_zero_for_morphisms(&reps.pre_compose(d, &ds[k - 2]).unwrap())
                        .unwrap()
            })
            .collect();
        ds.push(homs[rng.below(homs.len())].clone());
    }
    ch.complex(objects, ds).unwrap()
}

#[test]
fn homotopies_and_equivalences_agree_with_round_6_over_modules() {
    let (reps, _) = z2();
    let mut rng = Lcg(5150);
    let (mut equivalences, mut not) = (0, 0);
    for length in 1..=3 {
        let ch = ChainComplexes::new(reps.clone(), 0, length).unwrap();
        for _ in 0..6 {
            let x = module_complex(&ch, &mut rng, 3);
            let y = module_complex(&ch, &mut rng, 3);
            let listed = ch.morphisms(&x, &y, LIMIT).unwrap();
            let f = listed[rng.below(listed.len())].clone();
            let g = listed[rng.below(listed.len())].clone();
            let h = (0..length - 1)
                .map(|k| {
                    let homs = reps
                        .morphisms(&x.objects()[k], &y.objects()[k + 1], LIMIT)
                        .unwrap();
                    homs[rng.below(homs.len())].clone()
                })
                .collect();
            let fh = moved(&ch, &f, h);
            for (a, b) in [(&f, &g), (&fh, &f)] {
                let new = ch
                    .homotopy_between(a, b)
                    .unwrap()
                    .map(|h| h.components().to_vec());
                assert_eq!(new, old_homotopy_between(&ch, a, b).unwrap());
            }
            let hx = (0..length - 1)
                .map(|k| {
                    let homs = reps
                        .morphisms(&x.objects()[k], &x.objects()[k + 1], LIMIT)
                        .unwrap();
                    homs[rng.below(homs.len())].clone()
                })
                .collect();
            let near_identity = moved(&ch, &ch.identity_morphism(&x), hx);
            for f in [&f, &near_identity] {
                let answer = ch.is_homotopy_equivalence(f).unwrap();
                assert_eq!(answer, old_is_homotopy_equivalence(&ch, f));
                equivalences += usize::from(answer);
                not += usize::from(!answer);
            }
        }
    }
    assert!(equivalences > 0 && not > 0);
}

/// At the top edge of `i64` the cone has no window (round 6 reported
/// [`caylex_cap::Error::OutOfRange`]); the two systems need none, and answer
/// as for the same complexes one degree lower.
#[test]
fn homotopy_equivalences_at_the_top_of_i64() {
    let c = MatrixCategory::new(3).unwrap();
    let mut rng = Lcg(9);
    for length in 1..=3 {
        let top = ChainComplexes::new(c, i64::MAX - (length as i64 - 1), length).unwrap();
        let lower = ChainComplexes::new(c, 0, length).unwrap();
        let mut equivalences = 0;
        for _ in 0..8 {
            let x = random_complex(&lower, &mut rng, 2);
            let y = random_complex(&lower, &mut rng, 2);
            for f in candidates(&lower, &mut rng, &x, &y) {
                let lift = |z: &ChainComplex<MatrixCategory>| {
                    top.complex(z.objects().to_vec(), z.differentials().to_vec())
                        .unwrap()
                };
                let g = top
                    .chain_map(&lift(f.source()), &lift(f.range()), f.components().to_vec())
                    .unwrap();
                assert!(top.mapping_cone(&g).is_err());
                let answer = top.is_homotopy_equivalence(&g).unwrap();
                assert_eq!(answer, lower.is_homotopy_equivalence(&f).unwrap());
                assert_eq!(answer, old_is_homotopy_equivalence(&lower, &f));
                equivalences += usize::from(answer);
            }
        }
        assert!(equivalences > 0);
    }
}

/// The matrices with a homomorphism structure whose `H(α, β)` has one row
/// too many when `α` is an identity of `F^2` (not a homomorphism structure).
#[derive(Clone, Copy, Debug, PartialEq)]
struct Oversized {
    c: MatrixCategory,
}

impl Category for Oversized {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.c.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.c.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.c.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.c.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        self.c.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        self.c.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.c.is_well_defined_morphism(f)
    }
}

impl PreAdditive for Oversized {
    fn zero_morphism(&self, a: &usize, b: &usize) -> Result<Matrix> {
        self.c.zero_morphism(a, b)
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.c.addition_for_morphisms(f, g)
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        self.c.additive_inverse_for_morphisms(f)
    }
}

impl HasHomomorphismStructure for Oversized {
    type Values = MatrixCategory;
    fn hom_structure_category(&self) -> &MatrixCategory {
        &self.c
    }
    fn distinguished_object(&self) -> Result<usize> {
        self.c.distinguished_object()
    }
    fn hom_structure_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.c.hom_structure_on_objects(a, b)
    }
    fn hom_structure_on_morphisms(&self, alpha: &Matrix, beta: &Matrix) -> Result<Matrix> {
        let block = self.c.hom_structure_on_morphisms(alpha, beta)?;
        if alpha.rows() == 2 && *alpha == self.c.identity_morphism(&2) {
            let mut entries = block.entries().to_vec();
            entries.extend(std::iter::repeat_n(0, block.cols()));
            return self.c.matrix(block.rows() + 1, block.cols(), entries);
        }
        Ok(block)
    }
    fn interpret_morphism(&self, f: &Matrix) -> Result<Matrix> {
        self.c.interpret_morphism(f)
    }
    fn interpret_as_morphism(&self, a: &usize, b: &usize, x: &Matrix) -> Result<Matrix> {
        self.c.interpret_as_morphism(a, b, x)
    }
}

/// A block of the wrong size is an error ([`caylex_cap::Error::UniversalPropertyFails`]);
/// round 6 placed it entry by entry past its block, which panicked (an
/// index out of range) for the last block, and overwrote the next block for
/// the others.
#[test]
fn a_homomorphism_structure_with_blocks_of_the_wrong_size() {
    let c = MatrixCategory::new(3).unwrap();
    let wrong = Oversized { c };
    let ch = ChainComplexes::new(wrong, 0, 2).unwrap();
    // `X = Y = (F^2 –0→ F^2)`: the block `H(id_{X_0}, d^Y_1)` has one row
    // too many, and it is the last one.
    let zero = c.zero_morphism(&2, &2).unwrap();
    let x = ch.complex(vec![2, 2], vec![zero]).unwrap();
    let id = ch.identity_morphism(&x);
    let null = ch.zero_morphism(&x, &x).unwrap();
    assert!(matches!(
        ch.homotopy_between(&id, &null),
        Err(caylex_cap::Error::UniversalPropertyFails(_))
    ));
    assert!(matches!(
        ch.is_homotopy_equivalence(&id),
        Err(caylex_cap::Error::UniversalPropertyFails(_))
    ));
    let old = std::panic::catch_unwind(|| old_homotopy_between(&ch, &id, &null));
    assert!(old.is_err(), "round 6 panicked here");
}
