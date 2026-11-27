//! Category constructors: the product category `FinSets × Mat_2` and the
//! slice `FinSets/2` and coslice `1/FinSets` (pointed sets), by the
//! category axioms and the universal property of every construction; the
//! projections, the diagonal and the forgetful functor of the slice, by what
//! they preserve.
use caylex_cap::{
    Category, DiagonalFunctor, FinMap, FinSets, FiniteHomSets, FirstProjection, HasCoproducts,
    HasDirectProducts, HasEqualizers, IsomorphismTests, MatrixCategory, ProductCategory,
    SecondProjection, SliceCategory, SliceForgetful, check,
};

const LIMIT: usize = 1 << 16;

fn map(source: usize, range: usize, images: Vec<u32>) -> FinMap {
    FinMap::new(source, range, images).unwrap()
}

#[test]
fn product_category() {
    let m = MatrixCategory::new(2).unwrap();
    let c = ProductCategory(FinSets, m);
    let objects = [(0, 0), (1, 1), (2, 1), (1, 2)];
    check::category_axioms(&c, &objects, LIMIT).unwrap();
    let tests = [(0, 0), (1, 1), (2, 1)];
    check::terminal_object(&c, &tests, LIMIT).unwrap();
    check::initial_object(&c, &tests, LIMIT).unwrap();
    for factors in [vec![(1, 1), (2, 1)], vec![(2, 0)], vec![]] {
        check::direct_product(&c, &factors, &tests, LIMIT).unwrap();
        check::coproduct(&c, &factors, &tests, LIMIT).unwrap();
    }
    let f = (map(2, 2, vec![0, 1]), m.matrix(1, 2, vec![1, 0]).unwrap());
    let g = (map(2, 2, vec![1, 1]), m.matrix(1, 2, vec![1, 1]).unwrap());
    check::equalizer(&c, &[f.clone(), g.clone()], &tests, LIMIT).unwrap();
    check::coequalizer(&c, &[f.clone(), g.clone()], &tests, LIMIT).unwrap();
    let h = (map(1, 2, vec![1]), m.matrix(1, 2, vec![0, 1]).unwrap());
    check::fiber_product(&c, &[f.clone(), h], &tests, LIMIT).unwrap();
    let k = (map(2, 1, vec![0, 0]), m.matrix(1, 1, vec![1]).unwrap());
    check::pushout(&c, &[f.clone(), k], &tests, LIMIT).unwrap();
    assert!(
        c.is_isomorphism(&f).unwrap()
            == (FinSets.is_isomorphism(&f.0).unwrap() && m.is_isomorphism(&f.1).unwrap())
    );
    // The projections and the diagonal preserve everything.
    let first = FirstProjection(c.clone());
    assert!(check::preserves_direct_product(&first, &[(1, 1), (2, 1)], &[0, 1, 2], LIMIT).unwrap());
    assert!(check::preserves_coproduct(&first, &[(1, 1), (2, 1)], &[0, 1, 2], LIMIT).unwrap());
    assert!(
        check::preserves_equalizer(&first, &[f.clone(), g.clone()], &[0, 1, 2], LIMIT).unwrap()
    );
    let second = SecondProjection(c.clone());
    assert!(check::preserves_direct_product(&second, &[(1, 1), (2, 1)], &[0, 1], LIMIT).unwrap());
    assert!(check::preserves_coequalizer(&second, &[f, g], &[0, 1], LIMIT).unwrap());
    let diagonal = DiagonalFunctor::new(FinSets);
    check::functor_axioms(&diagonal, &[0, 1, 2], LIMIT).unwrap();
    assert!(
        check::preserves_direct_product(&diagonal, &[1, 2], &[(1, 1), (0, 1), (1, 0)], LIMIT)
            .unwrap()
    );
    assert!(
        check::preserves_coproduct(&diagonal, &[1, 2], &[(2, 2), (0, 2), (2, 0)], LIMIT).unwrap()
    );
}

/// The objects of `FinSets/2` used below: every map into `2` from a set of
/// at most two elements (positions 0 to 6), then `z = [0, 1, 1]`, `y = [0,
/// 0, 1]` and `w = [0, 1, 1, 1]`.
fn over_two() -> Vec<FinMap> {
    let mut out = Vec::new();
    for n in 0..3 {
        out.extend(FinSets.morphisms(&n, &2, LIMIT).unwrap());
    }
    out.push(map(3, 2, vec![0, 1, 1]));
    out.push(map(3, 2, vec![0, 0, 1]));
    out.push(map(4, 2, vec![0, 1, 1, 1]));
    out
}

/// `FinSets/2`: the points over each element (`1 → 2`) detect isomorphisms
/// of limits (the fibres), and the maps from `2` (the indicators of pairs
/// of fibres) those of colimits, so the tests include both.
#[test]
fn slice_category() {
    let slice = SliceCategory::new(FinSets, 2);
    let objects = over_two();
    check::category_axioms(&slice, &objects[..5], LIMIT).unwrap();
    let tests = &objects[..7];
    check::terminal_object(&slice, tests, LIMIT).unwrap();
    check::initial_object(&slice, tests, LIMIT).unwrap();
    let (x, z, y, w) = (
        objects[3].clone(),
        objects[7].clone(),
        objects[8].clone(),
        objects[9].clone(),
    );
    for factors in [
        vec![x.clone(), y.clone()],
        vec![z.clone(), y.clone()],
        vec![y.clone()],
        vec![],
    ] {
        check::direct_product(&slice, &factors, tests, LIMIT).unwrap();
        check::coproduct(&slice, &factors, tests, LIMIT).unwrap();
    }
    // The two morphisms `z → y` over `2` (the element over `0` goes to either
    // element over `0`).
    let pair = slice.morphisms(&z, &y, LIMIT).unwrap();
    assert_eq!(pair.len(), 2);
    check::equalizer(&slice, &pair, tests, LIMIT).unwrap();
    check::coequalizer(&slice, &pair, tests, LIMIT).unwrap();
    let into_y = slice.morphisms(&x, &y, LIMIT).unwrap();
    assert_eq!(into_y.len(), 4);
    check::fiber_product(&slice, &[pair[0].clone(), into_y[1].clone()], tests, LIMIT).unwrap();
    let into_w = slice.morphisms(&z, &w, LIMIT).unwrap();
    check::pushout(&slice, &[pair[0].clone(), into_w[5].clone()], tests, LIMIT).unwrap();
    // A product over `2` is the fiber product: its vertex has the pairs in
    // the same fibre.
    let product = slice.direct_product(&[x.clone(), y.clone()]).unwrap();
    assert_eq!(product.vertex.source(), FinSets.fiber_product_size(&x, &y));
    assert!(
        slice
            .morphism(&x, &FinSets.identity_morphism(&2), &y)
            .is_err()
    );
}

/// What the forgetful functor `FinSets/2 → FinSets` preserves: the
/// colimits and the connected limits, not the terminal object `id_2` or the
/// products (fiber products over `2`).
#[test]
fn slice_forgetful() {
    let slice = SliceCategory::new(FinSets, 2);
    let objects = over_two();
    let forgetful = SliceForgetful(slice.clone());
    check::functor_axioms(&forgetful, &objects[..5], LIMIT).unwrap();
    let (x, z, y) = (objects[3].clone(), objects[7].clone(), objects[8].clone());
    let pair = slice.morphisms(&z, &y, LIMIT).unwrap();
    let tests = [0, 1, 2];
    assert!(!check::preserves_terminal_object(&forgetful, &tests, LIMIT).unwrap());
    assert!(
        !check::preserves_direct_product(&forgetful, &[x.clone(), y.clone()], &tests, LIMIT)
            .unwrap()
    );
    assert!(check::preserves_equalizer(&forgetful, &pair, &tests, LIMIT).unwrap());
    assert!(check::preserves_initial_object(&forgetful, &tests, LIMIT).unwrap());
    assert!(check::preserves_coproduct(&forgetful, &[x, y], &tests, LIMIT).unwrap());
    assert!(check::preserves_coequalizer(&forgetful, &pair, &tests, LIMIT).unwrap());
}

/// `1/FinSets`, the pointed sets: products are pointed products, coproducts
/// wedge sums (the points identified), and the universal properties hold.
#[test]
fn pointed_sets() {
    let pointed = SliceCategory::coslice(FinSets, 1);
    let points = |n: usize| FinSets.morphisms(&1, &n, LIMIT).unwrap();
    let objects: Vec<FinMap> = (1..4).flat_map(points).collect();
    check::category_axioms(&pointed, &objects[..3], LIMIT).unwrap();
    let tests = &objects[..3];
    let (a, b) = (objects[1].clone(), objects[3].clone());
    check::direct_product(&pointed, &[a.clone(), b.clone()], tests, LIMIT).unwrap();
    check::coproduct(&pointed, &[a.clone(), b.clone()], tests, LIMIT).unwrap();
    check::terminal_object(&pointed, tests, LIMIT).unwrap();
    check::initial_object(&pointed, tests, LIMIT).unwrap();
    let product = pointed.direct_product(&[a.clone(), b.clone()]).unwrap();
    assert_eq!(product.vertex.range(), 2 * 3);
    let wedge = pointed.coproduct(&[a, b]).unwrap();
    assert_eq!(wedge.vertex.range(), 2 + 3 - 1);
    let morphisms = pointed.morphisms(&objects[3], &objects[1], LIMIT).unwrap();
    check::equalizer(&pointed, &morphisms[..2], tests, LIMIT).unwrap();
    assert!(pointed.equalizer(&morphisms[..2]).is_ok());
}

trait FiberSize {
    fn fiber_product_size(&self, f: &FinMap, g: &FinMap) -> usize;
}
impl FiberSize for FinSets {
    fn fiber_product_size(&self, f: &FinMap, g: &FinMap) -> usize {
        f.images()
            .iter()
            .map(|&y| g.images().iter().filter(|&&z| z == y).count())
            .sum()
    }
}
