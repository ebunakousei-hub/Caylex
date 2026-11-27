//! Matrices over `F_p` (p = 2, 3, 5 and large primes): the category and
//! preadditive axioms, the universal properties of every construction by
//! definition ([`check`]), lifts against brute force, images, homology and
//! exactness, and rank–nullity on large matrices.
use caylex_cap::additive::derived;
use caylex_cap::{
    Category, Error, FiniteHomSets, HasCokernels, HasDirectSums, HasEqualizers, HasImages,
    HasKernels, HasLifts, IsomorphismTests, Matrix, MatrixCategory, Opposite, PreAdditive, check,
};

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % u64::from(n.max(1))) as u32
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic();
        let entries = (0..rows * cols).map(|_| self.below(p)).collect();
        c.matrix(rows, cols, entries).unwrap()
    }
    /// A matrix of rank at most `rank`: a product through `F_p^rank`.
    fn low_rank(&mut self, c: &MatrixCategory, rows: usize, cols: usize, rank: usize) -> Matrix {
        let a = self.matrix(c, rows, rank);
        let b = self.matrix(c, rank, cols);
        c.pre_compose(&a, &b).unwrap()
    }
}

fn mat(p: u32) -> MatrixCategory {
    MatrixCategory::new(p).unwrap()
}

#[test]
fn rejects_bad_input() {
    assert!(MatrixCategory::new(0).is_err());
    assert!(MatrixCategory::new(15).is_err());
    let c = mat(3);
    assert!(matches!(
        c.matrix(2, 2, vec![0, 1, 2]),
        Err(Error::WrongLength { .. })
    ));
    assert!(matches!(
        c.matrix(1, 2, vec![0, 3]),
        Err(Error::OutOfRange { index: 1, .. })
    ));
    assert_eq!(c.reduce(1, 3, &[-1, 4, 9]).unwrap().entries(), &[2, 1, 0]);
    let a = c.matrix(1, 2, vec![1, 2]).unwrap();
    assert_eq!(c.pre_compose(&a, &a), Err(Error::NotComposable));
    assert_eq!(
        c.addition_for_morphisms(&a, &a.transpose()),
        Err(Error::NotParallel)
    );
}

#[test]
fn category_and_preadditive_axioms() {
    for (p, objects) in [(2, vec![0, 1, 2]), (3, vec![0, 1, 2]), (5, vec![0, 1])] {
        let c = mat(p);
        check::category_axioms(&c, &objects, LIMIT).unwrap();
        check::preadditive_axioms(&c, &objects, LIMIT).unwrap();
    }
    // The opposite category is preadditive with the same groups.
    check::preadditive_axioms(&Opposite(mat(2)), &[0, 1, 2], LIMIT).unwrap();
}

#[test]
fn hom_sets_are_listed_in_order() {
    let c = mat(3);
    let listed = c.morphisms(&1, &2, LIMIT).unwrap();
    assert_eq!(listed.len(), 9);
    assert_eq!(listed[0].entries(), &[0, 0]);
    assert_eq!(listed[1].entries(), &[0, 1]);
    assert_eq!(listed[8].entries(), &[2, 2]);
    assert_eq!(c.morphisms(&0, &5, LIMIT).unwrap().len(), 1);
    assert_eq!(
        c.morphisms(&3, &3, 100),
        Err(Error::LimitExceeded { limit: 100 })
    );
}

/// The universal properties of the constructions, for random morphisms
/// among small dimensions. The test object of dimension 1 detects
/// isomorphisms (see `check::limit_cone`), so it would do alone; over
/// `F_2`, dimension 2 is tested as well. The cost is that of listing the
/// families of legs, `Π_i p^{dim T · dim D_i}`, so the dimensions stay
/// small.
#[test]
fn constructions_are_universal() {
    let mut rng = Rng(7);
    for (p, tests, max) in [(2, vec![0, 1, 2], 4), (3, vec![0, 1], 3)] {
        let c = mat(p);
        check::terminal_object(&c, &tests, LIMIT).unwrap();
        check::initial_object(&c, &tests, LIMIT).unwrap();
        for summands in [vec![], vec![1], vec![1, 1], vec![2, 1], vec![0, 2]] {
            check::direct_sum(&c, &summands, &tests, LIMIT).unwrap();
            check::direct_product(&c, &summands, &tests, LIMIT).unwrap();
            check::coproduct(&c, &summands, &tests, LIMIT).unwrap();
        }
        for _ in 0..12 {
            let (n, m) = (rng.below(max) as usize, rng.below(max) as usize);
            let f = rng.matrix(&c, n, m);
            check::kernel(&c, &f, &tests, LIMIT).unwrap();
            check::cokernel(&c, &f, &tests, LIMIT).unwrap();
            let g = rng.matrix(&c, n, m);
            let h = rng.matrix(&c, n, m);
            for family in [
                vec![f.clone()],
                vec![f.clone(), g.clone()],
                vec![f.clone(), g, h],
            ] {
                check::equalizer(&c, &family, &tests, LIMIT).unwrap();
                check::coequalizer(&c, &family, &tests, LIMIT).unwrap();
            }
            // A cospan into `m` and a span out of `n`.
            let (k, l) = (rng.below(max - 1) as usize, rng.below(max - 1) as usize);
            let cospan = [f.clone(), rng.matrix(&c, k, m), rng.matrix(&c, l, m)];
            check::fiber_product(&c, &cospan[..2], &tests, LIMIT).unwrap();
            check::fiber_product(&c, &cospan, &tests, LIMIT).unwrap();
            let span = [f, rng.matrix(&c, n, k), rng.matrix(&c, n, l)];
            check::pushout(&c, &span[..2], &tests, LIMIT).unwrap();
            check::pushout(&c, &span, &tests, LIMIT).unwrap();
        }
    }
}

/// The equalizer of two morphisms is the kernel of their difference, the
/// coequalizer the cokernel: equal, not only isomorphic, as the bases are
/// canonical.
#[test]
fn equalizers_are_kernels_of_differences() {
    let mut rng = Rng(11);
    let c = mat(5);
    for _ in 0..20 {
        let (n, m) = (1 + rng.below(5) as usize, 1 + rng.below(5) as usize);
        let f = rng.low_rank(&c, n, m, 2);
        let g = rng.matrix(&c, n, m);
        let d = c.subtraction_for_morphisms(&f, &g).unwrap();
        assert_eq!(
            c.equalizer(&[f.clone(), g.clone()]).unwrap(),
            c.kernel(&d).unwrap()
        );
        assert_eq!(
            derived::coequalizer(&c, &[f, g]).unwrap(),
            c.cokernel(&d).unwrap()
        );
    }
}

/// Lifts and colifts exist exactly when brute force finds one, and solve
/// their equation.
#[test]
fn lifts_against_brute_force() {
    let mut rng = Rng(3);
    for p in [2, 3] {
        let c = mat(p);
        for _ in 0..60 {
            let (a, b, d) = (
                rng.below(3) as usize,
                rng.below(3) as usize,
                rng.below(3) as usize,
            );
            let alpha = {
                let r = 1 + rng.below(2) as usize;
                rng.low_rank(&c, a, d, r)
            };
            let beta = {
                let r = 1 + rng.below(2) as usize;
                rng.low_rank(&c, b, d, r)
            };
            let found = c.lift(&alpha, &beta).unwrap();
            let exists = c
                .morphisms(&a, &b, LIMIT)
                .unwrap()
                .iter()
                .any(|l| c.pre_compose(l, &beta).unwrap() == alpha);
            assert_eq!(found.is_some(), exists);
            if let Some(l) = found {
                assert_eq!(c.pre_compose(&l, &beta).unwrap(), alpha);
            }
            // Colift of `gamma: a → d` along `delta: a → b`.
            let gamma = rng.low_rank(&c, a, d, 1);
            let delta = {
                let r = 1 + rng.below(2) as usize;
                rng.low_rank(&c, a, b, r)
            };
            let found = c.colift(&gamma, &delta).unwrap();
            let exists = c
                .morphisms(&b, &d, LIMIT)
                .unwrap()
                .iter()
                .any(|l| c.pre_compose(&delta, l).unwrap() == gamma);
            assert_eq!(found.is_some(), exists);
            if let Some(l) = found {
                assert_eq!(c.pre_compose(&delta, &l).unwrap(), gamma);
            }
        }
    }
}

/// The image factorization by RREF and the one derived as the kernel of the
/// cokernel: both factor `f` through a monomorphism, with an epimorphism
/// first, through an image of dimension `rank f`.
#[test]
fn images_and_isomorphisms() {
    let mut rng = Rng(5);
    let c = mat(7);
    for _ in 0..30 {
        let (n, m) = (rng.below(6) as usize, rng.below(6) as usize);
        let f = {
            let r = rng.below(4) as usize;
            rng.low_rank(&c, n, m, r)
        };
        let rank = c.rank(&f);
        for image in [
            c.image_factorization(&f).unwrap(),
            derived::image(&c, &f).unwrap(),
        ] {
            assert_eq!(image.image, rank);
            assert_eq!(
                c.pre_compose(&image.coastriction, &image.embedding)
                    .unwrap(),
                f
            );
            assert!(c.is_monomorphism(&image.embedding).unwrap());
            assert!(c.is_epimorphism(&image.coastriction).unwrap());
        }
        let square = rng.matrix(&c, n, n);
        let invertible = c.rank(&square) == n;
        assert_eq!(c.is_isomorphism(&square).unwrap(), invertible);
        match c.inverse(&square) {
            Ok(inverse) => {
                assert!(invertible);
                assert_eq!(
                    c.pre_compose(&square, &inverse).unwrap(),
                    c.identity_morphism(&n)
                );
                assert_eq!(
                    c.pre_compose(&inverse, &square).unwrap(),
                    c.identity_morphism(&n)
                );
            }
            Err(e) => {
                assert!(!invertible);
                assert_eq!(e, Error::NotInvertible);
            }
        }
    }
}

/// For `α: A → B` and `β = q ; γ` with `q` the cokernel projection of `α`,
/// `α ; β = 0`, and `dim H = dim ker β − rank α`. A morphism followed by
/// its cokernel projection, and a kernel embedding followed by its
/// morphism, are exact; `0 → 0` on `F_p` is not.
#[test]
fn homology_and_exactness() {
    let mut rng = Rng(13);
    let c = mat(3);
    for _ in 0..30 {
        let (a, b, d) = (
            rng.below(5) as usize,
            rng.below(6) as usize,
            rng.below(5) as usize,
        );
        let alpha = {
            let r = rng.below(4) as usize;
            rng.low_rank(&c, a, b, r)
        };
        let q = c.cokernel(&alpha).unwrap();
        let gamma = rng.matrix(&c, q.vertex, d);
        let beta = c.pre_compose(&q.legs[0], &gamma).unwrap();
        let h = derived::homology(&c, &alpha, &beta).unwrap();
        let kernel_dimension = b - c.rank(&beta);
        assert_eq!(h.cokernel.vertex, kernel_dimension - c.rank(&alpha));
        assert!(derived::is_exact(&c, &alpha, &q.legs[0]).unwrap());
        let k = c.kernel(&beta).unwrap();
        assert!(derived::is_exact(&c, &k.legs[0], &beta).unwrap());
    }
    let zero = c.zero_morphism(&1, &1).unwrap();
    assert!(!derived::is_exact(&c, &zero, &zero).unwrap());
    let one = c.identity_morphism(&1);
    assert!(matches!(
        derived::homology(&c, &one, &one),
        Err(Error::NotWellDefined(_))
    ));
    assert!(derived::is_zero_object(&c, &0).unwrap());
    assert!(!derived::is_zero_object(&c, &1).unwrap());
}

/// Kernels and cokernels of large random matrices over a 31-bit prime:
/// `ι · A = 0` and `A · q = 0`, the embedding injective and the projection
/// onto, of the dimensions rank–nullity gives; lifts through them.
#[test]
fn rank_nullity_over_a_large_prime() {
    let mut rng = Rng(17);
    let c = mat(2_147_483_647);
    for (n, m, r) in [(30, 40, 12), (40, 30, 25), (25, 25, 25), (16, 9, 0)] {
        let f = rng.low_rank(&c, n, m, r);
        let rank = c.rank(&f);
        assert!(rank <= r);
        let k = c.kernel(&f).unwrap();
        let iota = &k.legs[0];
        assert_eq!(k.vertex, n - rank);
        assert!(
            c.is_zero_for_morphisms(&c.pre_compose(iota, &f).unwrap())
                .unwrap()
        );
        assert!(c.is_monomorphism(iota).unwrap());
        let q = c.cokernel(&f).unwrap();
        assert_eq!(q.vertex, m - rank);
        assert!(
            c.is_zero_for_morphisms(&c.pre_compose(&f, &q.legs[0]).unwrap())
                .unwrap()
        );
        assert!(c.is_epimorphism(&q.legs[0]).unwrap());
        // Anything through the kernel lifts back, uniquely.
        let u = rng.matrix(&c, 3, k.vertex);
        let tau = c.pre_compose(&u, iota).unwrap();
        assert_eq!(c.kernel_lift(&f, &k, &tau).unwrap(), u);
        let v = rng.matrix(&c, q.vertex, 3);
        let tau = c.pre_compose(&q.legs[0], &v).unwrap();
        assert_eq!(c.cokernel_colift(&f, &q, &tau).unwrap(), v);
        // A morphism not killed by `f` has no kernel lift.
        if rank > 0 {
            let id = c.identity_morphism(&n);
            assert_eq!(c.kernel_lift(&f, &k, &id), Err(Error::NotACone));
        }
    }
}

#[test]
fn direct_sums_split() {
    let c = mat(2);
    let sum = c.direct_sum(&[2, 1, 3]).unwrap();
    assert_eq!(sum.vertex, 6);
    let mut rng = Rng(19);
    let tau = [
        rng.matrix(&c, 4, 2),
        rng.matrix(&c, 4, 1),
        rng.matrix(&c, 4, 3),
    ];
    let u = c
        .universal_morphism_into_direct_sum(&sum, &4, &tau)
        .unwrap();
    for (t, p) in tau.iter().zip(&sum.projections) {
        assert_eq!(&c.pre_compose(&u, p).unwrap(), t);
    }
    let tau: Vec<Matrix> = tau.iter().map(Matrix::transpose).collect();
    let v = c
        .universal_morphism_from_direct_sum(&sum, &4, &tau)
        .unwrap();
    for (t, i) in tau.iter().zip(&sum.injections) {
        assert_eq!(&c.pre_compose(i, &v).unwrap(), t);
    }
    assert_eq!(
        c.universal_morphism_into_direct_sum(&sum, &4, &tau),
        Err(Error::NotACone)
    );
}
