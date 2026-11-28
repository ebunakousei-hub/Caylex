//! Chain complexes over matrices: the category of complexes by definition
//! (category and preadditive axioms, kernels, cokernels and direct sums
//! against test objects that detect isomorphisms); the homology of the
//! simplicial chain complexes of the circle and the disk (Betti numbers
//! `1, 1` and `1, 0, 0`) over `F_2` and, with signs, over `F_3`; the
//! homology functors; and the long exact sequence of the pair (disk,
//! circle), with the connecting morphism `H_2(D, S) → H_1(S)` an
//! isomorphism.
use caylex_cap::complexes::{ChainComplex, ChainComplexes, ChainMap};
use caylex_cap::{
    Category, FiniteHomSets, HasCokernels, HasZeroObject, Matrix, MatrixCategory, PreAdditive,
    check,
};

const LIMIT: usize = 1 << 16;

fn m(c: &MatrixCategory, rows: usize, cols: usize, entries: &[i64]) -> Matrix {
    c.reduce(rows, cols, entries).unwrap()
}

/// Over `F_p` in degrees `0, 1`: the complexes `F[0]`, `F[1]` and `D = (F
/// –id→ F)`, which detect isomorphisms (`Hom(F[0], X) ≅ X_0`, `Hom(D, X) ≅
/// X_1`; `Hom(X, F[1]) ≅ X_1*`, `Hom(X, D) ≅ X_0*`).
fn small(
    p: u32,
) -> (
    ChainComplexes<MatrixCategory>,
    Vec<ChainComplex<MatrixCategory>>,
) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, 2).unwrap();
    let f0 = ch.complex(vec![1, 0], vec![m(&c, 0, 1, &[])]).unwrap();
    let f1 = ch.complex(vec![0, 1], vec![m(&c, 1, 0, &[])]).unwrap();
    let d = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[1])]).unwrap();
    let zero_d = ch.complex(vec![1, 1], vec![m(&c, 1, 1, &[0])]).unwrap();
    (ch, vec![f0, f1, d, zero_d])
}

#[test]
fn the_category_of_complexes() {
    let (ch, objects) = small(2);
    let tests = &objects[..3];
    check::category_axioms(&ch, &objects, LIMIT).unwrap();
    check::preadditive_axioms(&ch, &objects, LIMIT).unwrap();
    check::direct_sum(&ch, &[objects[2].clone(), objects[3].clone()], tests, LIMIT).unwrap();
    for a in &objects {
        for b in &objects {
            for f in ch.morphisms(a, b, LIMIT).unwrap() {
                check::kernel(&ch, &f, tests, LIMIT).unwrap();
                check::cokernel(&ch, &f, tests, LIMIT).unwrap();
            }
        }
    }
    let z = ch.zero_object().unwrap();
    assert_eq!(z.objects(), &[0, 0]);
    // A non-complex and a non-chain map are refused.
    let c = *ch.category();
    let three = ChainComplexes::new(c, 0, 3).unwrap();
    assert!(
        three
            .complex(vec![1, 1, 1], vec![m(&c, 1, 1, &[1]), m(&c, 1, 1, &[1])])
            .is_err()
    );
    let (f0, d) = (&objects[0], &objects[2]);
    assert!(
        ch.chain_map(d, f0, vec![m(&c, 1, 1, &[1]), m(&c, 1, 0, &[])])
            .is_err()
    );
}

/// The circle (boundary of a triangle) and the disk (the filled triangle):
/// vertices `v_0, v_1, v_2`, edges `e_0 = v_0 → v_1`, `e_1 = v_1 → v_2`, `e_2
/// = v_2 → v_0` (`∂e = head − tail`), and the face `∂f = e_0 + e_1 + e_2`.
fn circle_and_disk(
    p: u32,
) -> (
    ChainComplexes<MatrixCategory>,
    ChainComplex<MatrixCategory>,
    ChainComplex<MatrixCategory>,
    ChainMap<MatrixCategory>,
) {
    let c = MatrixCategory::new(p).unwrap();
    let ch = ChainComplexes::new(c, 0, 3).unwrap();
    let d1 = m(&c, 3, 3, &[-1, 1, 0, 0, -1, 1, 1, 0, -1]);
    let d2 = m(&c, 1, 3, &[1, 1, 1]);
    let circle = ch
        .complex(vec![3, 3, 0], vec![d1.clone(), m(&c, 0, 3, &[])])
        .unwrap();
    let disk = ch.complex(vec![3, 3, 1], vec![d1, d2]).unwrap();
    let inclusion = ch
        .chain_map(
            &circle,
            &disk,
            vec![
                c.identity_morphism(&3),
                c.identity_morphism(&3),
                m(&c, 0, 1, &[]),
            ],
        )
        .unwrap();
    (ch, circle, disk, inclusion)
}

#[test]
fn homology_of_the_circle_and_the_disk() {
    for p in [2, 3, 5] {
        let (ch, circle, disk, inclusion) = circle_and_disk(p);
        let betti = |x: &ChainComplex<MatrixCategory>| -> Vec<usize> {
            (0..3).map(|k| ch.homology_object(x, k).unwrap()).collect()
        };
        assert_eq!(betti(&circle), vec![1, 1, 0], "p = {p}");
        assert_eq!(betti(&disk), vec![1, 0, 0], "p = {p}");
        // `H_0` of the inclusion is an isomorphism (both connected), `H_1`
        // goes to zero.
        let h0 = ch.homology_morphism(&inclusion, 0).unwrap();
        assert_eq!((h0.rows(), h0.cols()), (1, 1));
        assert_eq!(ch.category().rank(&h0), 1);
        let h1 = ch.homology_morphism(&inclusion, 1).unwrap();
        assert_eq!((h1.rows(), h1.cols()), (1, 0));
    }
}

#[test]
fn homology_functors() {
    let (ch, objects) = small(3);
    for degree in [0, 1] {
        let h = ch.homology_functor(degree).unwrap();
        check::functor_axioms(&h, &objects, LIMIT).unwrap();
    }
}

/// The pair (disk, circle): `0 → S → D → D/S → 0` with `D/S` the face alone
/// in degree 2. Its long exact sequence is exact, and `δ_2: H_2(D/S) →
/// H_1(S)` is an isomorphism (both are `F_p`), as `H_2(D) = H_1(D) = 0`.
#[test]
fn the_long_exact_sequence_of_a_pair() {
    for p in [2, 3, 7] {
        let (ch, circle, disk, inclusion) = circle_and_disk(p);
        let quotient = ch.cokernel(&inclusion).unwrap();
        let q = quotient.legs[0].clone();
        assert_eq!(quotient.vertex.objects(), &[0, 0, 1]);
        ch.check_long_exact_sequence(&inclusion, &q).unwrap();
        let delta = ch.connecting_morphism(&inclusion, &q, 2).unwrap();
        assert_eq!((delta.rows(), delta.cols()), (1, 1));
        assert_eq!(ch.category().rank(&delta), 1);
        let les = ch.long_exact_sequence(&inclusion, &q).unwrap();
        assert_eq!(les.len(), 8);
        let _ = (&circle, &disk);
    }
    // A sequence that is not short exact is refused.
    let (ch, _, _, inclusion) = circle_and_disk(2);
    let zero = ch
        .zero_morphism(&inclusion.range().clone(), &inclusion.range().clone())
        .unwrap();
    assert!(ch.connecting_morphism(&inclusion, &zero, 2).is_err());
}
