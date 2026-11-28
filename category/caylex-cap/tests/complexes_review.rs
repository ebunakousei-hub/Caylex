//! Review of the complexes of round 6 (2026-11-28): independent checks on
//! inputs the earlier tests do not cover.
//!
//! - Windows of length 1 and 2, at both edges of `i64`: homology,
//!   truncations at degrees outside the window and at both ends, shifts by
//!   large and negative amounts, padding and restriction, cones, the
//!   connecting morphism and homotopies there.
//! - Cones of zero maps, identities and maps between zero complexes; the
//!   connecting morphism of the cone's triangle against `H(f)` through the
//!   canonical isomorphism `H_k(X[−1]) ≅ H_{k−1}(X)`, in a category whose
//!   kernels depend on the morphism and not only on the subobject (where
//!   the two are not equal as matrices).
//! - Chain homotopies against a brute-force search, also in a wider window
//!   (the omitted components are zero), and in windows of length 1; the
//!   functor laws of the shift and homology functors.
//! - Complexes of complexes of matrices (with lifts by listing, where not
//!   every object is projective): homology, the long exact sequence with
//!   its connecting morphisms (through the pullback on a non-split
//!   extension), truncations, shifts and cones, against the complexes of
//!   matrices of their columns.
use caylex_cap::additive::derived;
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::{
    BiproductOf, Category, ConeOf, Error, FiniteHomSets, HasCokernels, HasDirectSums, HasKernels,
    HasLifts, HasZeroObject, IsomorphismTests, Matrix, MatrixCategory, PreAdditive, Result,
};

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

/// A random complex over `ch` with objects of dimension at most `top`:
/// `d_1` random, each further `d_{k+1}` a random combination of the
/// kernel of `d_k`.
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
            let n = kernel.vertex;
            c.pre_compose(&rng.matrix(&c, dims[k], n), &kernel.legs[0])
                .unwrap()
        };
        ds.push(d);
    }
    ch.complex(dims, ds).unwrap()
}

/// A random chain map `x → y`: a random combination of the basis of the
/// solutions of `d^X_k ; f_{k−1} = f_k ; d^Y_k` (the unknowns the entries
/// of the components, the system solved by the kernel of the matrices).
fn random_map(
    ch: &ChainComplexes<MatrixCategory>,
    rng: &mut Lcg,
    x: &ChainComplex<MatrixCategory>,
    y: &ChainComplex<MatrixCategory>,
) -> ChainMap<MatrixCategory> {
    let c = *ch.category();
    let p = c.field().characteristic();
    let (xd, yd) = (x.objects(), y.objects());
    let l = xd.len();
    let offsets: Vec<usize> = (0..=l)
        .map(|k| (0..k).map(|t| xd[t] * yd[t]).sum())
        .collect();
    let unknowns = offsets[l];
    let var = |k: usize, i: usize, j: usize| offsets[k] + i * yd[k] + j;
    // One column per entry `(r, s)` of `d^X_k ; f_{k−1} − f_k ; d^Y_k`.
    let mut columns: Vec<Vec<u32>> = Vec::new();
    for k in 1..l {
        let (dx, dy) = (&x.differentials()[k - 1], &y.differentials()[k - 1]);
        for r in 0..xd[k] {
            for s in 0..yd[k - 1] {
                let mut column = vec![0u32; unknowns];
                for t in 0..xd[k - 1] {
                    let v = var(k - 1, t, s);
                    column[v] = (column[v] + dx.entry(r, t)) % p;
                }
                for t in 0..yd[k] {
                    let v = var(k, r, t);
                    column[v] = (column[v] + p - dy.entry(t, s)) % p;
                }
                columns.push(column);
            }
        }
    }
    let mut entries = vec![0u32; unknowns * columns.len()];
    for (j, column) in columns.iter().enumerate() {
        for (i, &e) in column.iter().enumerate() {
            entries[i * columns.len() + j] = e;
        }
    }
    let system = c.matrix(unknowns, columns.len(), entries).unwrap();
    let basis = c.kernel(&system).unwrap();
    let coefficients = rng.matrix(&c, 1, basis.vertex);
    let solution = c.pre_compose(&coefficients, &basis.legs[0]).unwrap();
    let components = (0..l)
        .map(|k| {
            c.matrix(
                xd[k],
                yd[k],
                solution.entries()[offsets[k]..offsets[k + 1]].to_vec(),
            )
            .unwrap()
        })
        .collect();
    ch.chain_map(x, y, components).unwrap()
}

fn betti(ch: &ChainComplexes<MatrixCategory>, x: &ChainComplex<MatrixCategory>) -> Vec<usize> {
    (0..ch.length() as i64)
        .map(|k| ch.homology_object(x, ch.lowest_degree() + k).unwrap())
        .collect()
}

// ----- windows of length 1 and 2, at the edges of `i64` -----

#[test]
fn windows_at_the_edges_of_i64() {
    let c = MatrixCategory::new(3).unwrap();
    let mut rng = Lcg(5);
    for (lowest, length) in [
        (i64::MAX, 1),
        (i64::MIN, 1),
        (i64::MAX - 1, 2),
        (i64::MIN, 2),
        (i64::MAX - 2, 3),
        (i64::MIN, 3),
    ] {
        let ch = ChainComplexes::new(c, lowest, length).unwrap();
        let top = lowest + (length as i64 - 1);
        for _ in 0..6 {
            let x = random_complex(&ch, &mut rng, 2);
            let y = random_complex(&ch, &mut rng, 2);
            let f = random_map(&ch, &mut rng, &x, &y);
            let b = betti(&ch, &x);
            // Degrees just outside the window, both sides.
            if lowest > i64::MIN {
                assert!(matches!(
                    ch.homology_object(&x, lowest - 1),
                    Err(Error::OutOfRange { index: 1, .. })
                ));
            }
            if top < i64::MAX {
                assert!(matches!(
                    ch.homology_object(&x, top + 1),
                    Err(Error::OutOfRange { index, .. }) if index == length
                ));
            }
            // Truncations at every degree of the window, one beyond each
            // end, and at the extreme degrees.
            let mut degrees = vec![i64::MIN, i64::MAX];
            degrees.extend((0..length as i64).map(|k| lowest + k));
            degrees.extend(lowest.checked_sub(1));
            degrees.extend(top.checked_add(1));
            for &n in &degrees {
                let (above, into) = ch.good_truncation_above(&x, n).unwrap();
                let (below, onto) = ch.good_truncation_below(&x, n).unwrap();
                let (ba, bb) = (betti(&ch, &above), betti(&ch, &below));
                for k in 0..length {
                    let degree = lowest + k as i64;
                    let iso_into = c
                        .is_isomorphism(&ch.homology_morphism(&into, degree).unwrap())
                        .unwrap();
                    let iso_onto = c
                        .is_isomorphism(&ch.homology_morphism(&onto, degree).unwrap())
                        .unwrap();
                    if degree >= n {
                        assert_eq!(ba[k], b[k]);
                        assert!(iso_into);
                    } else {
                        assert_eq!(ba[k], 0);
                    }
                    if degree <= n {
                        assert_eq!(bb[k], b[k]);
                        assert!(iso_onto);
                    } else {
                        assert_eq!(bb[k], 0);
                    }
                }
                // Brutal truncations: `σ_{≤n} X → X → σ_{≥n+1} X`.
                let (low, inclusion) = ch.brutal_truncation_below(&x, n).unwrap();
                let (_, all) = ch.brutal_truncation_above(&x, i64::MIN).unwrap();
                assert!(ch.is_equal_for_morphisms(&all, &ch.identity_morphism(&x)));
                if let Some(m) = n.checked_add(1) {
                    let (high, projection) = ch.brutal_truncation_above(&x, m).unwrap();
                    ch.check_long_exact_sequence(&inclusion, &projection)
                        .unwrap();
                    for k in 0..length {
                        let degree = lowest + k as i64;
                        let kept = |o: &ChainComplex<MatrixCategory>| o.objects()[k];
                        if degree <= n {
                            assert_eq!((kept(&low), kept(&high)), (x.objects()[k], 0));
                        } else {
                            assert_eq!((kept(&low), kept(&high)), (0, x.objects()[k]));
                        }
                    }
                }
            }
            // The long exact sequence and the connecting morphism of `0 → Z
            // → X → X/Z → 0` (`Z = σ_{≤lowest}`).
            let (_, inclusion) = ch.brutal_truncation_below(&x, lowest).unwrap();
            let projection = ch.cokernel(&inclusion).map(|q| q.legs[0].clone()).unwrap();
            let les = ch.long_exact_sequence(&inclusion, &projection).unwrap();
            assert_eq!(les.len(), 3 * length - 1);
            ch.check_long_exact_sequence(&inclusion, &projection)
                .unwrap();
            // Homotopies: in a window of length 1, `f ≃ g` iff `f = g`.
            let g = random_map(&ch, &mut rng, &x, &y);
            let homotopic = ch.are_homotopic(&f, &g).unwrap();
            if length == 1 {
                assert_eq!(homotopic, ch.is_equal_for_morphisms(&f, &g));
                assert!(ch.homotopy_between(&f, &f).unwrap().is_some());
            }
            assert_eq!(homotopic, brute_force_homotopic(&ch, &f, &g));
            assert_eq!(ch.is_contractible(&x).unwrap(), b.iter().all(|&h| h == 0));
        }
        // Shifts by large and negative amounts: defined exactly when the
        // shifted window stays in `i64`.
        let x = random_complex(&ch, &mut rng, 3);
        let b = betti(&ch, &x);
        for n in [
            i64::MIN,
            i64::MIN + 1,
            -(1 << 40),
            -3,
            -1,
            0,
            1,
            2,
            1 << 40,
            i64::MAX - 1,
            i64::MAX,
        ] {
            let fits = i128::from(lowest) - i128::from(n) >= i128::from(i64::MIN)
                && i128::from(lowest) - i128::from(n) + length as i128 - 1 <= i128::from(i64::MAX);
            match ch.shift(&x, n) {
                Ok(xn) => {
                    assert!(fits, "shift by {n} of [{lowest}, +{length})");
                    let shifted = ch.shifted(n).unwrap();
                    assert_eq!(shifted.lowest_degree(), lowest - n);
                    assert_eq!(betti(&shifted, &xn), b);
                    // `X[n][−n] = X` when `−n` exists.
                    if let Some(m) = n.checked_neg() {
                        assert_eq!(shifted.shift(&xn, m).unwrap(), x);
                    }
                    // The signs: `(−1)^n d`.
                    for (d, e) in x.differentials().iter().zip(xn.differentials()) {
                        let expected = if n % 2 == 0 {
                            d.clone()
                        } else {
                            c.additive_inverse_for_morphisms(d).unwrap()
                        };
                        assert_eq!(*e, expected);
                    }
                }
                Err(Error::OutOfRange { .. }) => assert!(!fits, "shift by {n}"),
                Err(e) => panic!("shift by {n}: {e}"),
            }
        }
        // Widening past `i64` is refused; padding into a window that holds
        // this one keeps the homology.
        if top == i64::MAX {
            assert!(matches!(ch.widened(0, 1), Err(Error::OutOfRange { .. })));
            assert!(matches!(
                ch.mapping_cone(&ch.identity_morphism(&x)),
                Err(Error::OutOfRange { .. })
            ));
        }
        if lowest == i64::MIN {
            assert!(matches!(ch.widened(1, 0), Err(Error::OutOfRange { .. })));
        }
        let (below, above) = (usize::from(lowest > i64::MIN), usize::from(top < i64::MAX));
        let wide = ch.widened(below, above).unwrap();
        let padded = ch.pad(&x, &wide).unwrap();
        let wb = betti(&wide, &padded);
        assert_eq!(wb[below..below + length], b[..]);
        assert_eq!(ch.restrict(&padded, &wide).unwrap(), x);
    }
}

/// Whether `f ≃ g`, by listing every family `h_k: X_k → Y_{k+1}` of the
/// window and testing `f − g = d h + h d` with matrix arithmetic (small
/// complexes only).
fn brute_force_homotopic(
    ch: &ChainComplexes<MatrixCategory>,
    f: &ChainMap<MatrixCategory>,
    g: &ChainMap<MatrixCategory>,
) -> bool {
    let c = ch.category();
    let (x, y) = (f.source(), f.range());
    let length = ch.length();
    let difference: Vec<Matrix> = f
        .components()
        .iter()
        .zip(g.components())
        .map(|(a, b)| c.subtraction_for_morphisms(a, b).unwrap())
        .collect();
    let homs: Vec<Vec<Matrix>> = (0..length - 1)
        .map(|k| {
            c.morphisms(&x.objects()[k], &y.objects()[k + 1], LIMIT)
                .unwrap()
        })
        .collect();
    let mut choice = vec![0usize; length - 1];
    loop {
        let fits = (0..length).all(|k| {
            let mut sum = c.zero_morphism(&x.objects()[k], &y.objects()[k]).unwrap();
            if k + 1 < length {
                let up = c
                    .pre_compose(&homs[k][choice[k]], &y.differentials()[k])
                    .unwrap();
                sum = c.addition_for_morphisms(&sum, &up).unwrap();
            }
            if k > 0 {
                let down = c
                    .pre_compose(&x.differentials()[k - 1], &homs[k - 1][choice[k - 1]])
                    .unwrap();
                sum = c.addition_for_morphisms(&sum, &down).unwrap();
            }
            sum == difference[k]
        });
        if fits {
            return true;
        }
        // The next family, the last position fastest.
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

// ----- cones -----

/// Cones of zero maps, identities and maps between zero complexes, in
/// windows of length 1 to 4: `Cone(0: X → Y)` is `X[−1] ⊕ Y` (as a
/// complex: the differential has no off-diagonal block), `Cone(id)` is
/// contractible, the cone of a map between zero complexes is zero; the
/// third complex of the triangle is the padded `X[−1]`.
#[test]
fn cones_of_zero_maps_identities_and_zero_complexes() {
    let c = MatrixCategory::new(5).unwrap();
    let mut rng = Lcg(17);
    for length in 1..=4 {
        let ch = ChainComplexes::new(c, -2, length).unwrap();
        for _ in 0..6 {
            let x = random_complex(&ch, &mut rng, 3);
            let y = random_complex(&ch, &mut rng, 3);
            let zero = ch.zero_morphism(&x, &y).unwrap();
            let cone = ch.mapping_cone(&zero).unwrap();
            let wide = &cone.complexes;
            assert_eq!((wide.lowest_degree(), wide.length()), (-2, length + 1));
            // The padded `X[−1]`.
            let shifted = ch.shifted(-1).unwrap();
            let xs = ch.shift(&x, -1).unwrap();
            assert_eq!(cone.shifted_source, shifted.pad(&xs, wide).unwrap());
            assert_eq!(cone.range, ch.pad(&y, wide).unwrap());
            // `Cone(0) ≅ X[−1] ⊕ Y` with the canonical biproduct.
            let sum = wide
                .direct_sum(&[cone.shifted_source.clone(), cone.range.clone()])
                .unwrap();
            assert_eq!(cone.cone, sum.vertex);
            let (bx, by, bc) = (
                betti(wide, &cone.shifted_source),
                betti(wide, &cone.range),
                betti(wide, &cone.cone),
            );
            for k in 0..=length {
                assert_eq!(bc[k], bx[k] + by[k]);
            }
            // `Cone(id_X)` is contractible.
            let id = ch.identity_morphism(&x);
            let cone_id = ch.mapping_cone(&id).unwrap();
            assert!(cone_id.complexes.is_contractible(&cone_id.cone).unwrap());
            assert!(ch.is_homotopy_equivalence(&id).unwrap());
            // `0 → X` is a homotopy equivalence iff `X` is contractible.
            let z = ch.zero_object().unwrap();
            let from_zero = ch.zero_morphism(&z, &x).unwrap();
            assert_eq!(
                ch.is_homotopy_equivalence(&from_zero).unwrap(),
                ch.is_contractible(&x).unwrap()
            );
            assert_eq!(
                ch.is_contractible(&x).unwrap(),
                betti(&ch, &x).iter().all(|&b| b == 0)
            );
        }
        // Maps between zero complexes.
        let z = ch.zero_object().unwrap();
        let cone = ch.mapping_cone(&ch.identity_morphism(&z)).unwrap();
        assert_eq!(cone.cone, cone.complexes.zero_object().unwrap());
        assert!(
            ch.is_homotopy_equivalence(&ch.identity_morphism(&z))
                .unwrap()
        );
        assert!(ch.is_contractible(&z).unwrap());
        cone.complexes
            .check_long_exact_sequence(&cone.inclusion, &cone.projection)
            .unwrap();
    }
}

/// The matrices over `F_p` with other kernels: the canonical embedding
/// scaled by the first nonzero entry of the morphism (by `1` for a zero
/// morphism). A kernel all the same (an isomorphic cone), but one that
/// depends on the morphism and not only on its kernel: `ker(−d)` and `ker
/// d` get different bases.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Twisted {
    c: MatrixCategory,
}

impl Category for Twisted {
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

impl PreAdditive for Twisted {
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

impl HasZeroObject for Twisted {
    fn zero_object(&self) -> Result<usize> {
        self.c.zero_object()
    }
    fn universal_morphism_into_zero_object(&self, a: &usize) -> Result<Matrix> {
        self.c.universal_morphism_into_zero_object(a)
    }
    fn universal_morphism_from_zero_object(&self, a: &usize) -> Result<Matrix> {
        self.c.universal_morphism_from_zero_object(a)
    }
}

impl HasKernels for Twisted {
    fn kernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let mut cone = self.c.kernel(f)?;
        let scale = f.entries().iter().copied().find(|&x| x != 0).unwrap_or(1);
        let s = self.c.matrix(1, 1, vec![scale])?;
        let embedding = &cone.legs[0];
        let scaled = self.c.kronecker(&s, embedding)?;
        cone.legs[0] = scaled;
        Ok(cone)
    }
    fn kernel_lift(&self, f: &Matrix, kernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        self.c.kernel_lift(f, kernel, tau)
    }
}

impl HasCokernels for Twisted {
    fn cokernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        self.c.cokernel(f)
    }
    fn cokernel_colift(&self, f: &Matrix, cokernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        self.c.cokernel_colift(f, cokernel, tau)
    }
}

impl HasDirectSums for Twisted {
    fn direct_sum(&self, summands: &[usize]) -> Result<BiproductOf<Self>> {
        self.c.direct_sum(summands)
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        self.c.universal_morphism_into_direct_sum(sum, test, tau)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        self.c.universal_morphism_from_direct_sum(sum, test, tau)
    }
}

impl IsomorphismTests for Twisted {
    fn is_monomorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_monomorphism(f)
    }
    fn is_epimorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_epimorphism(f)
    }
    fn is_isomorphism(&self, f: &Matrix) -> Result<bool> {
        self.c.is_isomorphism(f)
    }
    fn inverse(&self, f: &Matrix) -> Result<Matrix> {
        self.c.inverse(f)
    }
}

impl HasLifts for Twisted {
    fn lift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        self.c.lift(alpha, beta)
    }
    fn colift(&self, alpha: &Matrix, beta: &Matrix) -> Result<Option<Matrix>> {
        self.c.colift(alpha, beta)
    }
}

/// The connecting morphism of the triangle `Y → Cone(f) → X[−1]` is `H(f)`
/// through the canonical isomorphism `φ: H_k(X[−1]) → H_{k−1}(X)` induced
/// by the identity of `X_{k−1}` (the cycles and boundaries of `−d` and `d`
/// are the same subobjects): `δ_k = φ ; H_{k−1}(f)`. Over the matrices `φ`
/// is the identity (kernels and cokernels from the RREF depend only on the
/// subspace), so `δ_k = H_{k−1}(f)` as matrices; with [`Twisted`] kernels
/// over `F_5` it is not, for some `f`, while `δ_k = φ ; H_{k−1}(f)` holds.
#[test]
fn the_connecting_morphism_of_the_cone_through_the_canonical_isomorphism() {
    fn check<C>(category: C, plain: &MatrixCategory, seed: u64) -> usize
    where
        C: HasKernels
            + HasCokernels
            + HasZeroObject
            + HasDirectSums
            + HasLifts
            + IsomorphismTests
            + Category<Object = usize, Morphism = Matrix>
            + Clone
            + PartialEq,
    {
        let mut rng = Lcg(seed);
        let mut unequal = 0;
        let mat = ChainComplexes::new(*plain, 0, 4).unwrap();
        let ch = ChainComplexes::new(category.clone(), 0, 4).unwrap();
        for _ in 0..12 {
            let x = random_complex(&mat, &mut rng, 4);
            let y = random_complex(&mat, &mut rng, 4);
            let f = random_map(&mat, &mut rng, &x, &y);
            let lift = |z: &ChainComplex<MatrixCategory>| {
                ch.complex(z.objects().to_vec(), z.differentials().to_vec())
                    .unwrap()
            };
            let (tx, ty) = (lift(&x), lift(&y));
            let tf = ch.chain_map(&tx, &ty, f.components().to_vec()).unwrap();
            let cone = ch.mapping_cone(&tf).unwrap();
            let wide = &cone.complexes;
            wide.check_long_exact_sequence(&cone.inclusion, &cone.projection)
                .unwrap();
            let fx = ch.pad_map(&tf, wide).unwrap();
            for k in 1..5usize {
                let delta = wide
                    .connecting_morphism(&cone.inclusion, &cone.projection, k as i64)
                    .unwrap();
                let hf = wide.homology_morphism(&fx, k as i64 - 1).unwrap();
                // `φ`: the cycles of `X[−1]` lifted into those of `X`, then
                // colifted along the boundaries.
                let hs = homology_of_in(&category, &cone.shifted_source, k);
                let hx = homology_of_in(&category, fx.source(), k - 1);
                let outgoing = if k >= 2 {
                    fx.source().differentials()[k - 2].clone()
                } else {
                    category
                        .zero_morphism(&fx.source().objects()[k - 1], &0)
                        .unwrap()
                };
                let u = category
                    .kernel_lift(&outgoing, &hx.kernel, &hs.kernel.legs[0])
                    .unwrap();
                let onto = category.pre_compose(&u, &hx.cokernel.legs[0]).unwrap();
                let phi = category
                    .cokernel_colift(&hs.lift, &hs.cokernel, &onto)
                    .unwrap();
                assert!(category.is_isomorphism(&phi).unwrap());
                assert_eq!(delta, category.pre_compose(&phi, &hf).unwrap());
                unequal += usize::from(delta != hf);
            }
        }
        unequal
    }
    let f5 = MatrixCategory::new(5).unwrap();
    assert_eq!(check(f5, &f5, 3), 0);
    assert!(check(Twisted { c: f5 }, &f5, 3) > 0);
}

/// `H_k` of a complex of matrices as the complexes compute it: the cycles,
/// the boundaries and the projection onto the homology.
fn homology_of_in<C>(c: &C, x: &ChainComplex<C>, k: usize) -> derived::Homology<usize, Matrix>
where
    C: HasKernels + HasCokernels + Category<Object = usize, Morphism = Matrix>,
{
    let n = x.objects().len();
    let incoming = if k + 1 < n {
        x.differentials()[k].clone()
    } else {
        c.zero_morphism(&0, &x.objects()[k]).unwrap()
    };
    let outgoing = if k > 0 {
        x.differentials()[k - 1].clone()
    } else {
        c.zero_morphism(&x.objects()[k], &0).unwrap()
    };
    derived::homology(c, &incoming, &outgoing).unwrap()
}

// ----- complexes of complexes -----

type Inner = ChainComplexes<MatrixCategory>;
type InnerComplex = ChainComplex<MatrixCategory>;
type InnerMap = ChainMap<MatrixCategory>;

/// The complexes of matrices over `F_2` in degrees `0, 1`, with the tests
/// for monomorphisms and epimorphisms (degreewise, as kernels and
/// cokernels are) and lifts by listing the hom-sets, so that their complexes
/// have connecting morphisms. Not every object is projective (`F[0]` is
/// not: the epimorphism `D → F[0]` from the disk does not split), so the
/// pullback route is taken.
#[derive(Clone, Debug, PartialEq)]
struct Bi {
    inner: Inner,
}

impl Category for Bi {
    type Object = InnerComplex;
    type Morphism = InnerMap;
    fn source(&self, f: &InnerMap) -> InnerComplex {
        self.inner.source(f)
    }
    fn range(&self, f: &InnerMap) -> InnerComplex {
        self.inner.range(f)
    }
    fn identity_morphism(&self, a: &InnerComplex) -> InnerMap {
        self.inner.identity_morphism(a)
    }
    fn pre_compose(&self, f: &InnerMap, g: &InnerMap) -> Result<InnerMap> {
        self.inner.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &InnerMap, g: &InnerMap) -> bool {
        self.inner.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &InnerComplex) -> bool {
        self.inner.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &InnerMap) -> bool {
        self.inner.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for Bi {
    fn morphisms(&self, a: &InnerComplex, b: &InnerComplex, limit: usize) -> Result<Vec<InnerMap>> {
        self.inner.morphisms(a, b, limit)
    }
}

impl PreAdditive for Bi {
    fn zero_morphism(&self, a: &InnerComplex, b: &InnerComplex) -> Result<InnerMap> {
        self.inner.zero_morphism(a, b)
    }
    fn addition_for_morphisms(&self, f: &InnerMap, g: &InnerMap) -> Result<InnerMap> {
        self.inner.addition_for_morphisms(f, g)
    }
    fn additive_inverse_for_morphisms(&self, f: &InnerMap) -> Result<InnerMap> {
        self.inner.additive_inverse_for_morphisms(f)
    }
}

impl HasZeroObject for Bi {
    fn zero_object(&self) -> Result<InnerComplex> {
        self.inner.zero_object()
    }
    fn universal_morphism_into_zero_object(&self, a: &InnerComplex) -> Result<InnerMap> {
        self.inner.universal_morphism_into_zero_object(a)
    }
    fn universal_morphism_from_zero_object(&self, a: &InnerComplex) -> Result<InnerMap> {
        self.inner.universal_morphism_from_zero_object(a)
    }
}

impl HasKernels for Bi {
    fn kernel(&self, f: &InnerMap) -> Result<ConeOf<Self>> {
        self.inner.kernel(f)
    }
    fn kernel_lift(&self, f: &InnerMap, kernel: &ConeOf<Self>, tau: &InnerMap) -> Result<InnerMap> {
        self.inner.kernel_lift(f, kernel, tau)
    }
}

impl HasCokernels for Bi {
    fn cokernel(&self, f: &InnerMap) -> Result<ConeOf<Self>> {
        self.inner.cokernel(f)
    }
    fn cokernel_colift(
        &self,
        f: &InnerMap,
        cokernel: &ConeOf<Self>,
        tau: &InnerMap,
    ) -> Result<InnerMap> {
        self.inner.cokernel_colift(f, cokernel, tau)
    }
}

impl HasDirectSums for Bi {
    fn direct_sum(&self, summands: &[InnerComplex]) -> Result<BiproductOf<Self>> {
        self.inner.direct_sum(summands)
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &InnerComplex,
        tau: &[InnerMap],
    ) -> Result<InnerMap> {
        self.inner
            .universal_morphism_into_direct_sum(sum, test, tau)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &InnerComplex,
        tau: &[InnerMap],
    ) -> Result<InnerMap> {
        self.inner
            .universal_morphism_from_direct_sum(sum, test, tau)
    }
}

impl IsomorphismTests for Bi {
    fn is_monomorphism(&self, f: &InnerMap) -> Result<bool> {
        let c = self.inner.category();
        f.components()
            .iter()
            .try_fold(true, |all, m| Ok(all && c.is_monomorphism(m)?))
    }
    fn is_epimorphism(&self, f: &InnerMap) -> Result<bool> {
        let c = self.inner.category();
        f.components()
            .iter()
            .try_fold(true, |all, m| Ok(all && c.is_epimorphism(m)?))
    }
    fn is_isomorphism(&self, f: &InnerMap) -> Result<bool> {
        Ok(self.is_monomorphism(f)? && self.is_epimorphism(f)?)
    }
    fn inverse(&self, f: &InnerMap) -> Result<InnerMap> {
        let c = self.inner.category();
        let components = f
            .components()
            .iter()
            .map(|m| c.inverse(m))
            .collect::<Result<Vec<_>>>()?;
        self.inner.chain_map(f.range(), f.source(), components)
    }
}

impl HasLifts for Bi {
    /// The first listed `l` with `l ; beta = alpha`.
    fn lift(&self, alpha: &InnerMap, beta: &InnerMap) -> Result<Option<InnerMap>> {
        for l in self.inner.morphisms(alpha.source(), beta.source(), LIMIT)? {
            if self.is_equal_for_morphisms(&self.pre_compose(&l, beta)?, alpha) {
                return Ok(Some(l));
            }
        }
        Ok(None)
    }
    /// The first listed `l` with `beta ; l = alpha`.
    fn colift(&self, alpha: &InnerMap, beta: &InnerMap) -> Result<Option<InnerMap>> {
        for l in self.inner.morphisms(beta.range(), alpha.range(), LIMIT)? {
            if self.is_equal_for_morphisms(&self.pre_compose(beta, &l)?, alpha) {
                return Ok(Some(l));
            }
        }
        Ok(None)
    }
}

/// Column `j` of a complex of complexes: the complex of matrices of the
/// inner degree `j` (window position `j` of the inner window).
fn column(mat: &Inner, x: &ChainComplex<Bi>, j: usize) -> InnerComplex {
    mat.complex(
        x.objects().iter().map(|o| o.objects()[j]).collect(),
        x.differentials()
            .iter()
            .map(|d| d.components()[j].clone())
            .collect(),
    )
    .unwrap()
}

fn column_map(mat: &Inner, f: &ChainMap<Bi>, j: usize) -> InnerMap {
    mat.chain_map(
        &column(mat, f.source(), j),
        &column(mat, f.range(), j),
        f.components()
            .iter()
            .map(|m| m.components()[j].clone())
            .collect(),
    )
    .unwrap()
}

/// A random complex of inner complexes: each object a random inner complex
/// (dimensions at most `top`), each differential a random listed chain map
/// that composes to zero with the one before.
fn random_bicomplex(outer: &ChainComplexes<Bi>, rng: &mut Lcg, top: usize) -> ChainComplex<Bi> {
    let bi = outer.category();
    let objects: Vec<InnerComplex> = (0..outer.length())
        .map(|_| random_complex(&bi.inner, rng, top))
        .collect();
    let mut ds: Vec<InnerMap> = Vec::new();
    for k in 1..objects.len() {
        let candidates: Vec<InnerMap> = bi
            .morphisms(&objects[k], &objects[k - 1], LIMIT)
            .unwrap()
            .into_iter()
            .filter(|d| {
                k == 1
                    || bi
                        .is_zero_for_morphisms(&bi.pre_compose(d, &ds[k - 2]).unwrap())
                        .unwrap()
            })
            .collect();
        ds.push(candidates[rng.below(candidates.len())].clone());
    }
    outer.complex(objects, ds).unwrap()
}

/// Complexes of complexes of matrices (outer window `[0, 3)`, inner `[0,
/// 2)`, over `F_2`): kernels, cokernels and homology are computed in each
/// inner degree, so the homology, the long exact sequence of `0 → ker φ →
/// X → coker → 0` (connecting morphisms included, through the pullback
/// where the cycles do not lift), the truncations, shifts and cones agree
/// with those of the columns, as matrices; null-homotopic maps are chain
/// maps there too.
#[test]
fn complexes_of_complexes_agree_with_their_columns() {
    let c = MatrixCategory::new(2).unwrap();
    let mat3 = ChainComplexes::new(c, 0, 3).unwrap();
    let bi = Bi {
        inner: ChainComplexes::new(c, 0, 2).unwrap(),
    };
    let outer = ChainComplexes::new(bi.clone(), 0, 3).unwrap();
    let mut rng = Lcg(99);
    let mut no_lift = 0;
    for _ in 0..10 {
        let x = random_bicomplex(&outer, &mut rng, 2);
        let y = random_bicomplex(&outer, &mut rng, 2);
        let listed = outer.morphisms(&x, &y, LIMIT).unwrap();
        let phi = &listed[rng.below(listed.len())];
        // Homology, column by column.
        for k in 0..3i64 {
            let h = outer.homology_object(&x, k).unwrap();
            let hf = outer.homology_morphism(phi, k).unwrap();
            for j in 0..2 {
                let col = column(&mat3, &x, j);
                assert_eq!(h.objects()[j], mat3.homology_object(&col, k).unwrap());
                assert_eq!(
                    hf.components()[j],
                    mat3.homology_morphism(&column_map(&mat3, phi, j), k)
                        .unwrap()
                );
            }
        }
        // The long exact sequence of `0 → ker φ → X → coker → 0`.
        let f = outer.kernel(phi).unwrap().legs[0].clone();
        let g = outer.cokernel(&f).unwrap().legs[0].clone();
        outer.check_long_exact_sequence(&f, &g).unwrap();
        let les = outer.long_exact_sequence(&f, &g).unwrap();
        for j in 0..2 {
            let columns = mat3
                .long_exact_sequence(&column_map(&mat3, &f, j), &column_map(&mat3, &g, j))
                .unwrap();
            for (m, v) in les.iter().zip(&columns) {
                assert_eq!(&m.components()[j], v);
            }
        }
        for k in 1..3usize {
            let cx = g.range();
            let incoming = if k + 1 < 3 {
                cx.differentials()[k].clone()
            } else {
                bi.zero_morphism(&bi.zero_object().unwrap(), &cx.objects()[k])
                    .unwrap()
            };
            let h = derived::homology(&bi, &incoming, &cx.differentials()[k - 1]).unwrap();
            let lifted = bi.lift(&h.kernel.legs[0], &g.components()[k]).unwrap();
            no_lift += usize::from(lifted.is_none());
        }
        // Truncations and shifts, column by column.
        for n in -1..=3i64 {
            let (above, _) = outer.good_truncation_above(&x, n).unwrap();
            let (below, _) = outer.good_truncation_below(&x, n).unwrap();
            for k in 0..3i64 {
                for (t, keep) in [(&above, k >= n), (&below, k <= n)] {
                    let h = outer.homology_object(t, k).unwrap();
                    for j in 0..2 {
                        let expected = if keep {
                            mat3.homology_object(&column(&mat3, &x, j), k).unwrap()
                        } else {
                            0
                        };
                        assert_eq!(h.objects()[j], expected);
                    }
                }
            }
        }
        for n in [-2i64, -1, 1, 5] {
            let shifted = outer.shifted(n).unwrap();
            let xn = outer.shift(&x, n).unwrap();
            assert_eq!(shifted.shift(&xn, -n).unwrap(), x);
            for k in 0..3i64 {
                assert_eq!(
                    shifted.homology_object(&xn, k - n).unwrap(),
                    outer.homology_object(&x, k).unwrap()
                );
            }
        }
        // The cone and its triangle; `δ` of the triangle is `H(φ)`.
        let cone = outer.mapping_cone(phi).unwrap();
        let wide = &cone.complexes;
        wide.check_long_exact_sequence(&cone.inclusion, &cone.projection)
            .unwrap();
        let padded = outer.pad_map(phi, wide).unwrap();
        for k in 1..4i64 {
            let delta = wide
                .connecting_morphism(&cone.inclusion, &cone.projection, k)
                .unwrap();
            let hf = wide.homology_morphism(&padded, k - 1).unwrap();
            assert!(bi.is_equal_for_morphisms(&delta, &hf));
        }
        // A null-homotopic map is a chain map, and homotopic to zero by its
        // homotopy.
        let h = (0..2)
            .map(|k| {
                let homs = bi
                    .morphisms(&x.objects()[k], &y.objects()[k + 1], LIMIT)
                    .unwrap();
                homs[rng.below(homs.len())].clone()
            })
            .collect();
        let h = outer.chain_homotopy(&x, &y, h).unwrap();
        let null = outer.homotopic_map(&h).unwrap();
        assert!(outer.is_well_defined_morphism(&null));
        let zero = outer.zero_morphism(&x, &y).unwrap();
        assert!(outer.is_homotopy_between(&h, &null, &zero).unwrap());
    }
    eprintln!("cycles without a lift along g_k: {no_lift}");
}

/// The non-split extension `0 → F[0] → D → F[1] → 0` of complexes of
/// matrices (`D = (F –id→ F)`; a chain map `F[1] → D` is zero in degree 1,
/// as it must commute with `id`), placed as a short exact sequence of
/// complexes of complexes in outer degrees `0, 1`, as
/// `the_pullback_route_on_a_non_split_extension` does for modules: `A =
/// (F[0] –0→ F[1])`, `B = (D –ε→ F[1])`, `C = (F[1] → 0)`. The cycles of `C`
/// at 1 do not lift along `ε`, so `δ_1` goes through the pullback; it is an
/// isomorphism, and equal to the connecting morphisms of the columns.
#[test]
fn the_pullback_route_on_a_non_split_extension_of_complexes() {
    let c = MatrixCategory::new(2).unwrap();
    let inner = ChainComplexes::new(c, 0, 2).unwrap();
    let bi = Bi {
        inner: inner.clone(),
    };
    let one = c.identity_morphism(&1);
    let f0 = inner
        .complex(vec![1, 0], vec![c.zero_morphism(&0, &1).unwrap()])
        .unwrap();
    let f1 = inner
        .complex(vec![0, 1], vec![c.zero_morphism(&1, &0).unwrap()])
        .unwrap();
    let d = inner.complex(vec![1, 1], vec![one.clone()]).unwrap();
    let z = inner.zero_object().unwrap();
    let epsilon = inner
        .chain_map(&d, &f1, vec![c.zero_morphism(&1, &0).unwrap(), one.clone()])
        .unwrap();
    let socle = inner
        .chain_map(&f0, &d, vec![one.clone(), c.zero_morphism(&0, &1).unwrap()])
        .unwrap();
    let outer = ChainComplexes::new(bi.clone(), 0, 2).unwrap();
    let a = outer
        .complex(
            vec![f1.clone(), f0.clone()],
            vec![bi.zero_morphism(&f0, &f1).unwrap()],
        )
        .unwrap();
    let b = outer
        .complex(vec![f1.clone(), d.clone()], vec![epsilon.clone()])
        .unwrap();
    let cc = outer
        .complex(
            vec![z.clone(), f1.clone()],
            vec![bi.zero_morphism(&f1, &z).unwrap()],
        )
        .unwrap();
    let f = outer
        .chain_map(&a, &b, vec![bi.identity_morphism(&f1), socle])
        .unwrap();
    let g = outer
        .chain_map(
            &b,
            &cc,
            vec![bi.zero_morphism(&f1, &z).unwrap(), epsilon.clone()],
        )
        .unwrap();
    assert!(
        bi.lift(&bi.identity_morphism(&f1), &epsilon)
            .unwrap()
            .is_none()
    );
    let delta = outer.connecting_morphism(&f, &g, 1).unwrap();
    assert!(bi.is_isomorphism(&delta).unwrap());
    outer.check_long_exact_sequence(&f, &g).unwrap();
    let mat2 = ChainComplexes::new(c, 0, 2).unwrap();
    for j in 0..2 {
        let column_delta = mat2
            .connecting_morphism(&column_map(&mat2, &f, j), &column_map(&mat2, &g, j), 1)
            .unwrap();
        assert_eq!(delta.components()[j], column_delta);
    }
}

// ----- homotopies in a wider window; functors -----

/// A homotopy needs no components past the window (they would map into or
/// out of zero objects): padded into a wider window, two maps are homotopic
/// exactly when they are in the narrow one, the homotopy found there is
/// zero outside, and restricted it is a homotopy of the narrow window.
#[test]
fn homotopies_in_a_wider_window() {
    let c = MatrixCategory::new(3).unwrap();
    let mut rng = Lcg(808);
    let mut homotopic = 0;
    for length in 1..=3 {
        let ch = ChainComplexes::new(c, 4, length).unwrap();
        let wide = ch.widened(2, 1).unwrap();
        for _ in 0..8 {
            let x = random_complex(&ch, &mut rng, 2);
            let y = random_complex(&ch, &mut rng, 2);
            let f = random_map(&ch, &mut rng, &x, &y);
            // Half the time a map homotopic to `f`.
            let g = if rng.below(2) == 0 {
                random_map(&ch, &mut rng, &x, &y)
            } else {
                let h = (0..length - 1)
                    .map(|k| rng.matrix(&c, x.objects()[k], y.objects()[k + 1]))
                    .collect();
                let h = ch.chain_homotopy(&x, &y, h).unwrap();
                ch.addition_for_morphisms(&f, &ch.homotopic_map(&h).unwrap())
                    .unwrap()
            };
            let narrow = ch.homotopy_between(&f, &g).unwrap();
            let (pf, pg) = (
                ch.pad_map(&f, &wide).unwrap(),
                ch.pad_map(&g, &wide).unwrap(),
            );
            let found = wide.homotopy_between(&pf, &pg).unwrap();
            assert_eq!(narrow.is_some(), found.is_some());
            assert_eq!(narrow.is_some(), brute_force_homotopic(&ch, &f, &g));
            if let Some(h) = found {
                homotopic += 1;
                let parts = h.components();
                // Wide positions `0, 1` (below) and `length + 1` (from the
                // top of the narrow window into the degree above it) start
                // or end at zero objects.
                for (k, part) in parts.iter().enumerate() {
                    let inside = (2..2 + length - 1).contains(&k);
                    if !inside {
                        assert!(c.is_zero_for_morphisms(part).unwrap());
                    }
                }
                let restricted = ch
                    .chain_homotopy(&x, &y, parts[2..2 + length - 1].to_vec())
                    .unwrap();
                assert!(ch.is_homotopy_between(&restricted, &f, &g).unwrap());
            }
        }
    }
    assert!(homotopic > 0);
}

/// The shift functors and the homology functors satisfy the functor laws on
/// small complexes over `F_2`, in short windows and at the edges.
#[test]
fn shift_and_homology_functors() {
    let c = MatrixCategory::new(2).unwrap();
    let mut rng = Lcg(31);
    for (lowest, length) in [(0, 1), (0, 2), (-1, 3), (i64::MAX - 1, 2)] {
        let ch = ChainComplexes::new(c, lowest, length).unwrap();
        let objects: Vec<_> = (0..3)
            .map(|k| random_complex(&ch, &mut rng, 1 + usize::from(k == 2)))
            .collect();
        for n in [-3i64, -1, 0, 1, 2] {
            if let Ok(shift) = ch.shift_functor(n) {
                caylex_cap::check::functor_axioms(&shift, &objects, LIMIT).unwrap();
            } else {
                assert!(lowest.checked_sub(n).is_none() || n < 0);
            }
        }
        for k in 0..length as i64 {
            let h = ch.homology_functor(lowest + k).unwrap();
            caylex_cap::check::functor_axioms(&h, &objects, LIMIT).unwrap();
        }
    }
}
