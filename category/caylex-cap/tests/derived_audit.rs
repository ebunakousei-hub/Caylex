//! Independent checks of the representations of finite categories, their
//! resolutions and derived functors (the review of round 6), on inputs the
//! tests of `derived.rs` do not cover:
//!
//! - categories with several objects and non-invertible endomorphisms
//!   (monoids with an idempotent, a nilpotent, two left zeros; two objects
//!   with an idempotent or a nilpotent endomorphism), posets (chains, the
//!   commutative square, `V` and `Λ`), and groups (`D_8`, `Q_8`, `A_4` at
//!   2 and 3, cyclic groups of prime-power order);
//! - hom-sets enumerated by brute force (every family of matrices, natural
//!   at every morphism, computed here), and the laws of `ν`, `ν⁻¹` and
//!   `H(α, β)` on random morphisms;
//! - Yoneda for `P(c)` and `I(c)`, and the conventions (row vectors,
//!   diagrammatic composition, right actions of groups);
//! - group cohomology against the bar complex (ranks computed here), the
//!   invariants of `F_2[x, y]` under `Z/3` (for `A_4`), Shapiro's lemma on
//!   permutation modules, the periodic resolution of cyclic groups on random
//!   modules, and the dimension shift through `Ω k`;
//! - `Ext` balanced (projective resolution of the first variable against
//!   injective resolution of the second), the long exact sequences of the
//!   derived functors and of `Ext` in both variables, and the functor laws;
//! - zero-dimensional objects everywhere, `from_generators` against
//!   relations, and values of another category or field (refused, never a
//!   panic).
use caylex_bsgs::PermutationGroup;
use caylex_cap::complexes::{ChainComplex, ChainComplexes};
use caylex_cap::representations::{RepMap, Representation, Representations};
use caylex_cap::resolutions::{
    self, HasEnoughInjectives, HasEnoughProjectives, LeftDerived, RightDerived,
};
use caylex_cap::{
    Category, Error, FiniteHomSets, Functor, HasCokernels, HasDirectSums, HasHomomorphismStructure,
    HasKernels, HasLifts, HasZeroObject, IsomorphismTests, Matrix, MatrixCategory, PreAdditive,
};
use caylex_fincat::ValidatedFinCat;
use caylex_permutation::Permutation;
use std::collections::HashSet;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// Independent arithmetic over `F_p` (row-major `Vec<Vec<u32>>`).

type Rows = Vec<Vec<u32>>;

fn rows_of(m: &Matrix) -> Rows {
    (0..m.rows()).map(|i| m.row(i).to_vec()).collect()
}

fn mat_mul(p: u32, a: &Rows, b: &Rows, inner: usize, cols: usize) -> Rows {
    a.iter()
        .map(|row| {
            debug_assert_eq!(row.len(), inner);
            (0..cols)
                .map(|j| {
                    let s: u64 = (0..inner)
                        .map(|t| u64::from(row[t]) * u64::from(b[t][j]))
                        .sum();
                    (s % u64::from(p)) as u32
                })
                .collect()
        })
        .collect()
}

/// The rank of a family of vectors of length `n` over `F_p`.
fn rank(p: u32, mut rows: Rows, n: usize) -> usize {
    let p64 = u64::from(p);
    let inv = |a: u32| -> u32 {
        let mut r = 1u64;
        let (mut b, mut e) = (u64::from(a), p64 - 2);
        while e > 0 {
            if e & 1 == 1 {
                r = r * b % p64;
            }
            b = b * b % p64;
            e >>= 1;
        }
        r as u32
    };
    let mut r = 0;
    for col in 0..n {
        let Some(pivot) = (r..rows.len()).find(|&i| rows[i][col] != 0) else {
            continue;
        };
        rows.swap(r, pivot);
        let s = inv(rows[r][col]);
        let pivot_row: Vec<u32> = rows[r]
            .iter()
            .map(|&x| (u64::from(x) * u64::from(s) % p64) as u32)
            .collect();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != r && row[col] != 0 {
                let f = u64::from(row[col]);
                for (x, &y) in row.iter_mut().zip(&pivot_row) {
                    *x = ((u64::from(*x) + (p64 - f) * u64::from(y)) % p64) as u32;
                }
            }
        }
        rows[r] = pivot_row;
        r += 1;
    }
    r
}

/// The rank over `F_2` of vectors packed into bits.
fn rank_bits(mut rows: Vec<Vec<u64>>, n: usize) -> usize {
    let mut r = 0;
    for col in 0..n {
        let (w, b) = (col / 64, 1u64 << (col % 64));
        let Some(pivot) = (r..rows.len()).find(|&i| rows[i][w] & b != 0) else {
            continue;
        };
        rows.swap(r, pivot);
        let pivot_row = rows[r].clone();
        for row in rows[r + 1..].iter_mut() {
            if row[w] & b != 0 {
                for (x, &y) in row.iter_mut().zip(&pivot_row) {
                    *x ^= y;
                }
            }
        }
        r += 1;
    }
    r
}

fn identity_rows(n: usize) -> Rows {
    (0..n)
        .map(|i| (0..n).map(|j| u32::from(i == j)).collect())
        .collect()
}

fn sub(p: u32, a: &Rows, b: &Rows) -> Rows {
    a.iter()
        .zip(b)
        .map(|(x, y)| x.iter().zip(y).map(|(&s, &t)| (s + p - t) % p).collect())
        .collect()
}

/// A deterministic generator (SplitMix64).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

// ---------------------------------------------------------------------------
// Categories and groups.

fn group(degree: usize, generators: &[&[u32]]) -> PermutationGroup {
    let generators = generators
        .iter()
        .map(|g| Permutation::new(g.to_vec()).unwrap())
        .collect();
    PermutationGroup::new(degree, generators).unwrap()
}

/// The elements in the order of `Representations::of_group` (the order of
/// `PermutationGroup::elements`).
fn elements(g: &PermutationGroup) -> Vec<Permutation> {
    g.elements(100_000).unwrap().unwrap()
}

fn cyclic(q: usize) -> PermutationGroup {
    let shift: Vec<u32> = (0..q as u32).map(|i| (i + 1) % q as u32).collect();
    group(q, &[&shift])
}

fn klein() -> PermutationGroup {
    group(4, &[&[1, 0, 3, 2], &[2, 3, 0, 1]])
}

fn s3() -> PermutationGroup {
    group(3, &[&[1, 0, 2], &[1, 2, 0]])
}

/// The symmetries of a square with vertices `0, 1, 2, 3` in order.
fn d8() -> PermutationGroup {
    group(4, &[&[1, 2, 3, 0], &[3, 2, 1, 0]])
}

fn a4() -> PermutationGroup {
    group(4, &[&[1, 2, 0, 3], &[1, 0, 3, 2]])
}

/// The quaternions `±1, ±i, ±j, ±k` (numbered `0, …, 7`) acting on
/// themselves by right multiplication by `i` and `j`.
fn q8() -> PermutationGroup {
    group(8, &[&[2, 3, 1, 0, 7, 6, 4, 5], &[4, 5, 6, 7, 1, 0, 3, 2]])
}

fn monoid(table: &[Vec<u32>]) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::monoid(table, 0).unwrap())
}

/// `{1, e}` with `e ; e = e`.
fn idempotent_monoid() -> Arc<ValidatedFinCat> {
    monoid(&[vec![0, 1], vec![1, 1]])
}

/// `{1, a, z}` with `a ; a = z` and `z` absorbing.
fn nilpotent_monoid() -> Arc<ValidatedFinCat> {
    monoid(&[vec![0, 1, 2], vec![1, 2, 2], vec![2, 2, 2]])
}

/// `{1, e, f}` with `x ; y = x` for `x, y ∈ {e, f}` (two left zeros).
fn left_zero_monoid() -> Arc<ValidatedFinCat> {
    monoid(&[vec![0, 1, 2], vec![1, 1, 1], vec![2, 2, 2]])
}

/// Two objects, `a: 0 → 1`, `b = a ; e: 0 → 1` and an idempotent `e: 1 →
/// 1` (morphisms `id_0, id_1, a, b, e`).
fn two_objects_idempotent() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0, 1],
            vec![0, 1, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0 | 1, g) => Some(g),
                (f, 0 | 1) => Some(f),
                (2, 4) | (3, 4) => Some(3),
                (4, 4) => Some(4),
                _ => None,
            },
        )
        .unwrap(),
    )
}

/// Two objects, `a: 0 → 1` and `n: 1 → 1` with `n ; n = z` absorbing
/// (morphisms `id_0, id_1, a, b = a ; n, c = a ; z, n, z`).
fn two_objects_nilpotent() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0, 0, 1, 1],
            vec![0, 1, 1, 1, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0 | 1, g) => Some(g),
                (f, 0 | 1) => Some(f),
                (2, 5) => Some(3),
                (2, 6) | (3, 5) | (3, 6) | (4, 5) | (4, 6) => Some(4),
                (5, 5) | (5, 6) | (6, 5) | (6, 6) => Some(6),
                _ => None,
            },
        )
        .unwrap(),
    )
}

fn poset(n: usize, leq: impl Fn(u32, u32) -> bool) -> Arc<ValidatedFinCat> {
    Arc::new(ValidatedFinCat::preorder(n, leq).unwrap())
}

/// `0 → 1 → 3`, `0 → 2 → 3`, commuting.
fn square() -> Arc<ValidatedFinCat> {
    poset(4, |a, b| a == b || a == 0 || (b == 3 && a != 3))
}

fn chain(n: usize) -> Arc<ValidatedFinCat> {
    poset(n, |a, b| a <= b)
}

/// `1 ← 0 → 2`.
fn vee() -> Arc<ValidatedFinCat> {
    poset(3, |a, b| a == b || a == 0)
}

/// `1 → 0 ← 2`.
fn wedge() -> Arc<ValidatedFinCat> {
    poset(3, |a, b| a == b || b == 0)
}

/// The categories with several objects or non-invertible morphisms, with
/// a name.
fn small_categories() -> Vec<(&'static str, Arc<ValidatedFinCat>)> {
    vec![
        ("idempotent monoid", idempotent_monoid()),
        ("nilpotent monoid", nilpotent_monoid()),
        ("left-zero monoid", left_zero_monoid()),
        ("two objects, idempotent", two_objects_idempotent()),
        ("two objects, nilpotent", two_objects_nilpotent()),
        ("chain 3", chain(3)),
        ("square", square()),
        ("vee", vee()),
        ("wedge", wedge()),
    ]
}

// ---------------------------------------------------------------------------
// Representations built here.

/// The representation with `maps[f]` given as rows for every morphism.
fn rep_of(
    reps: &Representations,
    dims: &[usize],
    maps: Vec<Rows>,
) -> Result<Representation, Error> {
    let cat = reps.category();
    let f = reps.field();
    let matrices = maps
        .into_iter()
        .enumerate()
        .map(|(g, rows)| {
            let (r, c) = (
                dims[cat.dom(g as u32) as usize],
                dims[cat.cod(g as u32) as usize],
            );
            f.matrix(r, c, rows.concat()).unwrap()
        })
        .collect();
    reps.representation(dims.to_vec(), matrices)
}

/// The permutation module of a group acting on `points` points, with `act(g,
/// x)` the image of `x` under the element `g` (a right action: `x ↦ x^g`).
fn permutation_module(
    reps: &Representations,
    elements: &[Permutation],
    points: usize,
    act: impl Fn(&Permutation, usize) -> usize,
) -> Representation {
    let maps = elements
        .iter()
        .map(|g| {
            (0..points)
                .map(|x| (0..points).map(|y| u32::from(act(g, x) == y)).collect())
                .collect()
        })
        .collect();
    rep_of(reps, &[points], maps).unwrap()
}

/// The natural permutation module of a permutation group.
fn natural_module(reps: &Representations, elements: &[Permutation]) -> Representation {
    let n = elements[0].degree();
    permutation_module(reps, elements, n, |g, x| g.images()[x] as usize)
}

/// The simple representation at `c` (every morphism but the identities
/// zero), a representation unless a composite of two morphisms that are not
/// identities is one (in a group, say).
fn simple(reps: &Representations, c: usize) -> Representation {
    try_simple(reps, c).unwrap()
}

fn try_simple(reps: &Representations, c: usize) -> Result<Representation, Error> {
    let cat = reps.category();
    let dims: Vec<usize> = (0..cat.object_count())
        .map(|d| usize::from(d == c))
        .collect();
    let maps = (0..cat.morphism_count() as u32)
        .map(|g| {
            let (a, b) = (dims[cat.dom(g) as usize], dims[cat.cod(g) as usize]);
            if cat.is_identity(g) {
                identity_rows(a)
            } else {
                vec![vec![0; b]; a]
            }
        })
        .collect();
    rep_of(reps, &dims, maps)
}

/// A random morphism `a → b` (a random combination of the basis of the hom
/// structure).
fn random_morphism(
    reps: &Representations,
    a: &Representation,
    b: &Representation,
    rng: &mut Rng,
) -> RepMap {
    let h = reps.hom_structure_on_objects(a, b).unwrap();
    let p = reps.field().field().characteristic() as usize;
    let x = (0..h).map(|_| rng.below(p) as u32).collect();
    let x = reps.field().matrix(1, h, x).unwrap();
    reps.interpret_as_morphism(a, b, &x).unwrap()
}

fn sum(reps: &Representations, parts: &[Representation]) -> Representation {
    reps.direct_sum(parts).unwrap().vertex
}

/// A random finitely presented representation: the cokernel of a random
/// morphism between sums of representables (so possibly a non-split
/// extension, or zero at some objects).
fn random_representation(reps: &Representations, rng: &mut Rng) -> Representation {
    let objects = reps.category().object_count();
    let pick = |rng: &mut Rng, k: usize| -> Representation {
        let parts: Vec<Representation> = (0..k)
            .map(|_| reps.representable(rng.below(objects) as u32).unwrap())
            .collect();
        sum(reps, &parts)
    };
    let top = 1 + rng.below(2);
    let relations = rng.below(3);
    let (q, r) = (pick(rng, top), pick(rng, relations));
    let phi = random_morphism(reps, &r, &q, rng);
    reps.cokernel(&phi).unwrap().vertex
}

/// A representation from a collection built for the category: simples,
/// projectives, injectives, the trivial one, random ones.
fn sample_representations(
    reps: &Representations,
    rng: &mut Rng,
    random: usize,
) -> Vec<Representation> {
    let objects = reps.category().object_count();
    let mut out = vec![reps.trivial(), reps.zero_object().unwrap()];
    for c in 0..objects {
        if let Ok(s) = try_simple(reps, c) {
            out.push(s);
        }
        out.push(reps.representable(c as u32).unwrap());
        out.push(reps.corepresentable_dual(c as u32).unwrap());
    }
    for _ in 0..random {
        out.push(random_representation(reps, rng));
    }
    out
}

// ---------------------------------------------------------------------------
// Hom-sets by brute force.

/// Whether the components `phi` (one rows matrix per object) are natural at
/// every morphism of the category (not only the generators).
fn natural_everywhere(
    reps: &Representations,
    a: &Representation,
    b: &Representation,
    phi: &[Rows],
) -> bool {
    let cat = reps.category();
    let p = reps.field().field().characteristic();
    (0..cat.morphism_count() as u32).all(|f| {
        let (c, d) = (cat.dom(f) as usize, cat.cod(f) as usize);
        let (ma, mb) = (rows_of(a.map(f)), rows_of(b.map(f)));
        let left = mat_mul(p, &ma, &phi[d], a.dims()[d], b.dims()[d]);
        let right = mat_mul(p, &phi[c], &mb, b.dims()[c], b.dims()[d]);
        left == right
    })
}

/// Every family of matrices `a(c) × b(c)` that is natural at every
/// morphism, as the flat vectors of their entries.
fn brute_force_hom(
    reps: &Representations,
    a: &Representation,
    b: &Representation,
) -> Vec<Vec<u32>> {
    let p = reps.field().field().characteristic();
    let objects = reps.category().object_count();
    let sizes: Vec<usize> = (0..objects).map(|c| a.dims()[c] * b.dims()[c]).collect();
    let total: usize = sizes.iter().sum();
    let count = (p as usize).pow(total as u32);
    let mut out = Vec::new();
    let mut x = vec![0u32; total];
    for _ in 0..count {
        let mut at = 0;
        let phi: Vec<Rows> = (0..objects)
            .map(|c| {
                let (r, s) = (a.dims()[c], b.dims()[c]);
                let block = &x[at..at + r * s];
                at += r * s;
                (0..r).map(|i| block[i * s..(i + 1) * s].to_vec()).collect()
            })
            .collect();
        if natural_everywhere(reps, a, b, &phi) {
            out.push(x.clone());
        }
        for e in x.iter_mut().rev() {
            *e += 1;
            if *e < p {
                break;
            }
            *e = 0;
        }
    }
    out
}

fn flat(phi: &RepMap) -> Vec<u32> {
    phi.components()
        .iter()
        .flat_map(|m| m.entries().iter().copied())
        .collect()
}

#[test]
fn hom_sets_agree_with_brute_force() {
    let mut rng = Rng(11);
    let mut checked = 0;
    for (name, cat) in small_categories() {
        for p in [2, 3] {
            let reps = Representations::new(Arc::clone(&cat), p).unwrap();
            let objects = sample_representations(&reps, &mut rng, 3);
            for a in &objects {
                for b in &objects {
                    let total: usize = (0..cat.object_count())
                        .map(|c| a.dims()[c] * b.dims()[c])
                        .sum();
                    if (p as f64).powi(total as i32) > 5000.0 {
                        continue;
                    }
                    let expected: HashSet<Vec<u32>> =
                        brute_force_hom(&reps, a, b).into_iter().collect();
                    let h = reps.hom_structure_on_objects(a, b).unwrap();
                    assert_eq!(
                        (p as usize).pow(h as u32),
                        expected.len(),
                        "{name} at {p}: H(a, b)"
                    );
                    let listed = reps.morphisms(a, b, 1 << 16).unwrap();
                    let found: Vec<Vec<u32>> = listed.iter().map(flat).collect();
                    let distinct: HashSet<Vec<u32>> = found.iter().cloned().collect();
                    assert_eq!(distinct.len(), found.len(), "{name}: listed twice");
                    assert_eq!(distinct, expected, "{name}: the listing");
                    // The listing is in lexicographic order of the
                    // coordinates, the last fastest, and `ν` and `ν⁻¹`
                    // invert each other on it.
                    for (i, m) in listed.iter().enumerate() {
                        let x = reps.interpret_morphism(m).unwrap();
                        let mut code = 0;
                        for &e in x.entries() {
                            code = code * p as usize + e as usize;
                        }
                        assert_eq!(code, i, "{name}: the order of the listing");
                        assert_eq!(&reps.interpret_as_morphism(a, b, &x).unwrap(), m);
                        assert!(reps.is_well_defined_morphism(m));
                    }
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 300, "{checked}");
}

#[test]
fn the_hom_structure_is_natural_and_functorial() {
    let mut rng = Rng(12);
    let mut cases: Vec<(String, Representations)> = Vec::new();
    for (name, cat) in small_categories() {
        cases.push((name.to_string(), Representations::new(cat, 3).unwrap()));
    }
    cases.push((
        "S_3 at 3".into(),
        Representations::of_group(&s3(), 3, 100).unwrap(),
    ));
    cases.push((
        "D_8 at 2".into(),
        Representations::of_group(&d8(), 2, 100).unwrap(),
    ));
    for (name, reps) in &cases {
        let v = reps.field();
        let sample = sample_representations(reps, &mut rng, 4);
        for _ in 0..12 {
            let pick = |rng: &mut Rng| sample[rng.below(sample.len())].clone();
            let (a2, a, b, b2, a3, b3) = (
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
            );
            let alpha = random_morphism(reps, &a2, &a, &mut rng);
            let beta = random_morphism(reps, &b, &b2, &mut rng);
            let h = random_morphism(reps, &a, &b, &mut rng);
            // `ν(α ; h ; β) = ν(h) · H(α, β)`.
            let whole = reps
                .pre_compose(&reps.pre_compose(&alpha, &h).unwrap(), &beta)
                .unwrap();
            let big = reps.hom_structure_on_morphisms(&alpha, &beta).unwrap();
            assert_eq!(
                reps.interpret_morphism(&whole).unwrap(),
                v.pre_compose(&reps.interpret_morphism(&h).unwrap(), &big)
                    .unwrap(),
                "{name}: naturality of ν"
            );
            // `H(α' ; α, β ; β') = H(α, β) · H(α', β')`.
            let alpha2 = random_morphism(reps, &a3, &a2, &mut rng);
            let beta2 = random_morphism(reps, &b2, &b3, &mut rng);
            let composite = reps
                .hom_structure_on_morphisms(
                    &reps.pre_compose(&alpha2, &alpha).unwrap(),
                    &reps.pre_compose(&beta, &beta2).unwrap(),
                )
                .unwrap();
            let parts = v
                .pre_compose(
                    &big,
                    &reps.hom_structure_on_morphisms(&alpha2, &beta2).unwrap(),
                )
                .unwrap();
            assert_eq!(composite, parts, "{name}: H is a functor");
            // `H(id, id) = 1`, and `ν⁻¹ ν = 1`.
            let ids = reps
                .hom_structure_on_morphisms(
                    &reps.identity_morphism(&a),
                    &reps.identity_morphism(&b),
                )
                .unwrap();
            assert_eq!(
                ids,
                v.identity_morphism(&reps.hom_structure_on_objects(&a, &b).unwrap())
            );
            let x = reps.interpret_morphism(&h).unwrap();
            assert_eq!(reps.interpret_as_morphism(&a, &b, &x).unwrap(), h);
            // Lifts and colifts solve their equations.
            let along = random_morphism(reps, &b, &b2, &mut rng);
            let target = reps.pre_compose(&h, &along).unwrap();
            let l = reps.lift(&target, &along).unwrap().expect("h is a lift");
            assert_eq!(reps.pre_compose(&l, &along).unwrap(), target);
            let first = random_morphism(reps, &a2, &a, &mut rng);
            let target = reps.pre_compose(&first, &h).unwrap();
            let l = reps
                .colift(&target, &first)
                .unwrap()
                .expect("h is a colift");
            assert_eq!(reps.pre_compose(&first, &l).unwrap(), target);
        }
    }
}

// ---------------------------------------------------------------------------
// Yoneda and the conventions.

/// The position of `id_c` in `Hom(c, c)` (increasing order).
fn identity_position(cat: &ValidatedFinCat, c: u32) -> usize {
    cat.leaving(c)
        .iter()
        .filter(|&&g| cat.cod(g) == c)
        .position(|&g| g == cat.identity(c))
        .unwrap()
}

#[test]
fn yoneda_for_representables_and_their_duals() {
    let mut rng = Rng(13);
    for (name, cat) in small_categories() {
        let reps = Representations::new(Arc::clone(&cat), 2).unwrap();
        for c in 0..cat.object_count() as u32 {
            let pc = reps.representable(c).unwrap();
            let ic = reps.corepresentable_dual(c).unwrap();
            // The bases are the hom-sets, with the actions by composition.
            for f in 0..cat.morphism_count() as u32 {
                let (d, e) = (cat.dom(f), cat.cod(f));
                let from_c: Vec<u32> = cat
                    .leaving(c)
                    .iter()
                    .copied()
                    .filter(|&g| cat.cod(g) == d)
                    .collect();
                let to_e: Vec<u32> = cat
                    .leaving(c)
                    .iter()
                    .copied()
                    .filter(|&g| cat.cod(g) == e)
                    .collect();
                for (i, &g) in from_c.iter().enumerate() {
                    let h = cat.then(g, f).unwrap();
                    let j = to_e.iter().position(|&x| x == h).unwrap();
                    let row = pc.map(f).row(i);
                    assert!(row.iter().enumerate().all(|(t, &x)| x == u32::from(t == j)));
                }
                let into_c = |x: u32| -> Vec<u32> {
                    cat.arriving(c)
                        .iter()
                        .copied()
                        .filter(|&g| cat.dom(g) == x)
                        .collect()
                };
                let (at_d, at_e) = (into_c(d), into_c(e));
                for (i, &g) in at_d.iter().enumerate() {
                    for (j, &g2) in at_e.iter().enumerate() {
                        let expected = u32::from(cat.then(f, g2) == Some(g));
                        assert_eq!(ic.map(f).entry(i, j), expected, "{name}: I(c)(f)");
                    }
                }
            }
            for m in sample_representations(&reps, &mut rng, 2) {
                let n = m.dims()[c as usize];
                if 2f64.powi(n as i32) > 4096.0 {
                    continue;
                }
                // `Hom(P(c), M) → M(c)`, `φ ↦ φ_c(id_c)`, is a bijection.
                let at = identity_position(&cat, c);
                let images: HashSet<Vec<u32>> = reps
                    .morphisms(&pc, &m, 1 << 12)
                    .unwrap()
                    .iter()
                    .map(|phi| phi.components()[c as usize].row(at).to_vec())
                    .collect();
                assert_eq!(images.len(), 1 << n, "{name}: Yoneda for P({c})");
                // `Hom(M, I(c)) → M(c)^*`, `φ ↦ (x ↦ φ_c(x)(id_c))`, is a
                // bijection: the column of `id_c`.
                let at = cat
                    .arriving(c)
                    .iter()
                    .filter(|&&g| cat.dom(g) == c)
                    .position(|&g| g == cat.identity(c))
                    .unwrap();
                let functionals: HashSet<Vec<u32>> = reps
                    .morphisms(&m, &ic, 1 << 12)
                    .unwrap()
                    .iter()
                    .map(|phi| {
                        let comp = &phi.components()[c as usize];
                        (0..comp.rows()).map(|r| comp.entry(r, at)).collect()
                    })
                    .collect();
                assert_eq!(functionals.len(), 1 << n, "{name}: Yoneda for I({c})");
            }
        }
    }
}

#[test]
fn groups_act_on_the_right() {
    // `f ; g` is "first `f`, then `g`": the permutation matrices of the
    // natural action, `e_x ↦ e_{x^g}`, form a representation of the
    // non-abelian `S_3`, and their transposes (a left action) do not.
    let g = s3();
    let reps = Representations::of_group(&g, 3, 100).unwrap();
    let elements = elements(&g);
    let natural = natural_module(&reps, &elements);
    assert_eq!(natural.dimension(), 3);
    let transposed = elements
        .iter()
        .map(|e| {
            (0..3)
                .map(|x| {
                    (0..3)
                        .map(|y| u32::from(e.images()[y] as usize == x))
                        .collect()
                })
                .collect()
        })
        .collect();
    assert!(matches!(
        rep_of(&reps, &[3], transposed),
        Err(Error::NotWellDefined(_))
    ));
    // The regular representation is `P(*)`: the morphisms are the
    // elements, `g ↦ g ; f` the right multiplication.
    let regular = permutation_module(&reps, &elements, elements.len(), |f, x| {
        let product = elements[x].compose(f).unwrap();
        elements.iter().position(|e| *e == product).unwrap()
    });
    assert_eq!(regular, reps.representable(0).unwrap());
}

// ---------------------------------------------------------------------------
// Covers and resolutions.

fn dims_of(reps: &Representations, x: &ChainComplex<Representations>) -> Vec<Vec<usize>> {
    let _ = reps;
    x.objects().iter().map(|o| o.dims().to_vec()).collect()
}

#[test]
fn covers_and_hulls_on_every_kind_of_input() {
    let mut rng = Rng(14);
    let mut categories = small_categories();
    categories.push((
        "Q_8",
        Arc::clone(Representations::of_group(&q8(), 2, 100).unwrap().category()),
    ));
    for (name, cat) in categories {
        for p in [2, 3] {
            let reps = Representations::new(Arc::clone(&cat), p).unwrap();
            for m in sample_representations(&reps, &mut rng, 4) {
                let epsilon = reps.epimorphism_from_projective(&m).unwrap();
                assert!(reps.is_well_defined_morphism(&epsilon), "{name}");
                assert!(reps.is_epimorphism(&epsilon).unwrap(), "{name}: ε onto");
                assert_eq!(reps.range(&epsilon), m);
                let source = reps.source(&epsilon);
                // `P` is projective: `Ext^1(P, S) = 0` for every simple `S`,
                // and `Hom(P, −)` has the dimension of `⊕ M(c_j)`-shaped
                // sums: `dim P(d) = Σ_j |Hom(c_j, d)|`.
                for c in 0..cat.object_count() {
                    let Ok(s) = try_simple(&reps, c) else {
                        continue;
                    };
                    assert_eq!(
                        resolutions::ext_dimensions(&reps, &source, &s, 1).unwrap()[1],
                        0
                    );
                }
                for n in [reps.trivial(), m.clone()] {
                    assert_eq!(
                        resolutions::ext_dimensions(&reps, &source, &n, 2).unwrap()[1..],
                        [0, 0]
                    );
                }
                let eta = reps.monomorphism_into_injective(&m).unwrap();
                assert!(reps.is_well_defined_morphism(&eta), "{name}");
                assert!(reps.is_monomorphism(&eta).unwrap(), "{name}: η monic");
                assert_eq!(reps.source(&eta), m);
                let range = reps.range(&eta);
                for c in 0..cat.object_count() {
                    let Ok(s) = try_simple(&reps, c) else {
                        continue;
                    };
                    assert_eq!(
                        resolutions::ext_dimensions(&reps, &s, &range, 1).unwrap()[1],
                        0
                    );
                }
                for n in [reps.trivial(), m.clone()] {
                    assert_eq!(
                        resolutions::ext_dimensions(&reps, &n, &range, 2).unwrap()[1..],
                        [0, 0]
                    );
                }
                if m.dimension() == 0 {
                    assert_eq!(source.dimension(), 0, "{name}: no generator for 0");
                    assert_eq!(range.dimension(), 0, "{name}: no functional for 0");
                }
            }
        }
    }
}

/// The dimension of the homology of a complex of representations at each
/// degree, objectwise, computed here from ranks.
fn homology_dims(p: u32, x: &ChainComplex<Representations>, objects: usize) -> Vec<Vec<usize>> {
    let n = x.objects().len();
    (0..n)
        .map(|k| {
            (0..objects)
                .map(|c| {
                    let dim = x.objects()[k].dims()[c];
                    let out = if k > 0 {
                        let d = &x.differentials()[k - 1].components()[c];
                        rank(p, rows_of(d), d.cols())
                    } else {
                        0
                    };
                    let inc = if k + 1 < n {
                        let d = &x.differentials()[k].components()[c];
                        rank(p, rows_of(d), d.cols())
                    } else {
                        0
                    };
                    dim - out - inc
                })
                .collect()
        })
        .collect()
}

#[test]
fn resolutions_are_exact_and_comparisons_lie_over_the_map() {
    let mut rng = Rng(15);
    let mut cases: Vec<(String, Representations)> = Vec::new();
    for (name, cat) in small_categories() {
        for p in [2, 3] {
            cases.push((
                format!("{name} at {p}"),
                Representations::new(Arc::clone(&cat), p).unwrap(),
            ));
        }
    }
    cases.push((
        "S_3 at 2".into(),
        Representations::of_group(&s3(), 2, 100).unwrap(),
    ));
    for (name, reps) in &cases {
        let objects = reps.category().object_count();
        let p = reps.field().field().characteristic();
        let sample = sample_representations(reps, &mut rng, 3);
        for m in &sample {
            let len = 4;
            let r = resolutions::projective_resolution(reps, m, len).unwrap();
            let h = homology_dims(p, r.complex(), objects);
            assert_eq!(h[0], m.dims(), "{name}: H_0 = M");
            for (k, hk) in h.iter().enumerate().take(len - 1).skip(1) {
                assert!(hk.iter().all(|&x| x == 0), "{name}: exact at {k}");
            }
            // `ε` kills the image of `d_1` and is onto.
            let d1 = &r.complex().differentials()[0];
            assert!(
                reps.is_zero_for_morphisms(&reps.pre_compose(d1, r.augmentation()).unwrap())
                    .unwrap()
            );
            let i = resolutions::injective_resolution(reps, m, len).unwrap();
            let h = homology_dims(p, i.complex(), objects);
            // Degree 0 is the last position of the window.
            assert_eq!(h[len - 1], m.dims(), "{name}: H^0 = M");
            for (k, hk) in h.iter().enumerate().take(len - 1).skip(1) {
                assert!(
                    hk.iter().all(|&x| x == 0),
                    "{name}: exact at −{}",
                    len - 1 - k
                );
            }
            assert_eq!(dims_of(reps, i.complex()).len(), len);
        }
        // Comparison maps: degree 0 lies over the map.
        for _ in 0..6 {
            let a = &sample[rng.below(sample.len())];
            let b = &sample[rng.below(sample.len())];
            let alpha = random_morphism(reps, a, b, &mut rng);
            let (pa, pb) = (
                resolutions::projective_resolution(reps, a, 3).unwrap(),
                resolutions::projective_resolution(reps, b, 3).unwrap(),
            );
            let lifted = pa.lift(&alpha, &pb).unwrap();
            assert_eq!(
                reps.pre_compose(&lifted.components()[0], pb.augmentation())
                    .unwrap(),
                reps.pre_compose(pa.augmentation(), &alpha).unwrap(),
                "{name}: α_0 ; ε_B = ε_A ; α"
            );
            let (ia, ib) = (
                resolutions::injective_resolution(reps, a, 3).unwrap(),
                resolutions::injective_resolution(reps, b, 3).unwrap(),
            );
            let lifted = ia.lift(&alpha, &ib).unwrap();
            // `I^0` is the last component (degree 0).
            assert_eq!(
                reps.pre_compose(ia.coaugmentation(), &lifted.components()[2])
                    .unwrap(),
                reps.pre_compose(&alpha, ib.coaugmentation()).unwrap(),
                "{name}: η_A ; α^0 = α ; η_B"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// `Ext` in both variables, balanced, and the long exact sequences.

/// `Hom(M, −)`, a linear functor into matrices.
struct HomFrom<'a> {
    reps: &'a Representations,
    from: Representation,
}

impl Functor for HomFrom<'_> {
    type Source = Representations;
    type Range = MatrixCategory;
    fn source_category(&self) -> &Representations {
        self.reps
    }
    fn range_category(&self) -> &MatrixCategory {
        self.reps.field()
    }
    fn apply_object(&self, b: &Representation) -> caylex_cap::Result<usize> {
        self.reps.hom_structure_on_objects(&self.from, b)
    }
    fn apply_morphism(&self, beta: &RepMap) -> caylex_cap::Result<Matrix> {
        self.reps
            .hom_structure_on_morphisms(&self.reps.identity_morphism(&self.from), beta)
    }
}

/// `Ext^n(x, N)` for `n ≤ up_to` from an injective resolution of `N`, with
/// the complexes `Hom(x, I)` (degree `−k` holds `H(x, I^k)`).
struct ExtByInjectives<'a> {
    reps: &'a Representations,
    resolution: resolutions::InjectiveResolution<Representations>,
    window: ChainComplexes<MatrixCategory>,
}

impl<'a> ExtByInjectives<'a> {
    fn new(reps: &'a Representations, n: &Representation, up_to: usize) -> Self {
        let length = up_to + 2;
        let resolution = resolutions::injective_resolution(reps, n, length).unwrap();
        let window = ChainComplexes::new(*reps.field(), 1 - length as i64, length).unwrap();
        Self {
            reps,
            resolution,
            window,
        }
    }
    fn complex(&self, x: &Representation) -> ChainComplex<MatrixCategory> {
        let i = self.resolution.complex();
        let objects = i
            .objects()
            .iter()
            .map(|o| self.reps.hom_structure_on_objects(x, o).unwrap())
            .collect();
        let id = self.reps.identity_morphism(x);
        let differentials = i
            .differentials()
            .iter()
            .map(|d| self.reps.hom_structure_on_morphisms(&id, d).unwrap())
            .collect();
        self.window.complex(objects, differentials).unwrap()
    }
    fn dims(&self, x: &Representation, up_to: usize) -> Vec<usize> {
        let c = self.complex(x);
        (0..=up_to)
            .map(|k| self.window.homology_object(&c, -(k as i64)).unwrap())
            .collect()
    }
    /// `Ext^k(f, N): Ext^k(y, N) → Ext^k(x, N)` for `f: x → y`.
    fn map(&self, f: &RepMap, k: usize) -> Matrix {
        let (x, y) = (self.reps.source(f), self.reps.range(f));
        let (cx, cy) = (self.complex(&x), self.complex(&y));
        let components = self
            .resolution
            .complex()
            .objects()
            .iter()
            .map(|o| {
                self.reps
                    .hom_structure_on_morphisms(f, &self.reps.identity_morphism(o))
                    .unwrap()
            })
            .collect();
        let map = self.window.chain_map(&cy, &cx, components).unwrap();
        self.window.homology_morphism(&map, -(k as i64)).unwrap()
    }
}

fn matrix_rank(m: &Matrix, p: u32) -> usize {
    rank(p, rows_of(m), m.cols())
}

/// A short exact sequence `0 → A → B → C → 0` from an epimorphism onto `C`
/// (its kernel).
fn short_exact(reps: &Representations, g: &RepMap) -> (RepMap, RepMap) {
    let k = reps.kernel(g).unwrap();
    (k.legs[0].clone(), g.clone())
}

/// Random epimorphisms: `ε` of a random representation, the projection of
/// a direct sum, and a cokernel projection.
fn random_epimorphisms(reps: &Representations, rng: &mut Rng, count: usize) -> Vec<RepMap> {
    let mut out = Vec::new();
    for _ in 0..count {
        let m = random_representation(reps, rng);
        out.push(reps.epimorphism_from_projective(&m).unwrap());
        let n = random_representation(reps, rng);
        let s = reps.direct_sum(&[m.clone(), n]).unwrap();
        out.push(s.projections[0].clone());
        let phi = random_morphism(reps, &n_of(reps, rng), &m, rng);
        out.push(reps.cokernel(&phi).unwrap().legs[0].clone());
    }
    out
}

fn n_of(reps: &Representations, rng: &mut Rng) -> Representation {
    random_representation(reps, rng)
}

fn epi_cases() -> Vec<(String, Representations)> {
    let mut cases: Vec<(String, Representations)> = Vec::new();
    for (name, cat) in small_categories() {
        cases.push((
            format!("{name} at 2"),
            Representations::new(Arc::clone(&cat), 2).unwrap(),
        ));
    }
    cases.push((
        "nilpotent monoid at 3".into(),
        Representations::new(nilpotent_monoid(), 3).unwrap(),
    ));
    cases.push((
        "square at 3".into(),
        Representations::new(square(), 3).unwrap(),
    ));
    cases.push((
        "Z/4 at 2".into(),
        Representations::of_group(&cyclic(4), 2, 100).unwrap(),
    ));
    cases.push((
        "S_3 at 3".into(),
        Representations::of_group(&s3(), 3, 100).unwrap(),
    ));
    cases.push((
        "Klein four at 2".into(),
        Representations::of_group(&klein(), 2, 100).unwrap(),
    ));
    cases
}

#[test]
fn ext_is_balanced() {
    let mut rng = Rng(16);
    for (name, reps) in epi_cases() {
        let sample = sample_representations(&reps, &mut rng, 3);
        for _ in 0..5 {
            let n = &sample[rng.below(sample.len())];
            let by_injectives = ExtByInjectives::new(&reps, n, 3);
            for _ in 0..3 {
                let m = &sample[rng.below(sample.len())];
                let projective = resolutions::ext_dimensions(&reps, m, n, 3).unwrap();
                assert_eq!(projective, by_injectives.dims(m, 3), "{name}: balance");
                assert_eq!(projective[0], reps.hom_structure_on_objects(m, n).unwrap());
                let functor = RightDerived::new(
                    HomFrom {
                        reps: &reps,
                        from: m.clone(),
                    },
                    2,
                );
                assert_eq!(
                    functor.apply_object(n).unwrap(),
                    projective[2],
                    "{name}: R^2 Hom(M, −)"
                );
            }
        }
        // `R^n lim = Ext^n(k, −)` (`lim M ≅ Hom(k, M)`) and `dim L_n colim M
        // = dim Ext^n(M, k)` (`(colim M)^* ≅ Hom(M, k)`, and duality is
        // exact over a field).
        let k = reps.trivial();
        for m in &sample {
            let to = resolutions::ext_dimensions(&reps, &k, m, 2).unwrap();
            let from = resolutions::ext_dimensions(&reps, m, &k, 2).unwrap();
            for n in 0..=2 {
                let r = RightDerived::new(reps.limit_functor(), n)
                    .apply_object(m)
                    .unwrap();
                let l = LeftDerived::new(reps.colimit_functor(), n)
                    .apply_object(m)
                    .unwrap();
                assert_eq!((r, l), (to[n], from[n]), "{name}: R^{n} lim, L_{n} colim");
            }
        }
    }
}

/// The long exact sequence of a δ-functor `T^n` on `0 → A →f B →g C → 0`,
/// covariant and cohomological (`… → T^n A → T^n B → T^n C → T^{n+1} A →
/// …`), checked from the maps `T^n f`, `T^n g` and the dimensions: `T^n f ;
/// T^n g = 0`, exactness at `T^n B`, `T^0 f` monic, and `dim coker T^n g =
/// dim ker T^{n+1} f` (the connecting map an isomorphism between them).
fn check_cohomological(p: u32, f: &[Matrix], g: &[Matrix], name: &str) {
    let m = MatrixCategory::new(p).unwrap();
    assert_eq!(matrix_rank(&f[0], p), f[0].rows(), "{name}: T^0 f monic");
    for n in 0..f.len() {
        let fg = m.pre_compose(&f[n], &g[n]).unwrap();
        assert!(
            fg.entries().iter().all(|&x| x == 0),
            "{name}: T^{n}f ; T^{n}g"
        );
        let b = f[n].cols();
        assert_eq!(
            matrix_rank(&f[n], p) + matrix_rank(&g[n], p),
            b,
            "{name}: exact at T^{n} B"
        );
        if n + 1 < f.len() {
            let coker = g[n].cols() - matrix_rank(&g[n], p);
            let ker = f[n + 1].rows() - matrix_rank(&f[n + 1], p);
            assert_eq!(coker, ker, "{name}: δ at {n}");
        }
    }
}

/// The same for a homological δ-functor (`… → T_{n+1} C → T_n A → T_n B →
/// T_n C → …`): `T_0 g` onto, and `dim ker T_n f = dim coker T_{n+1} g`.
fn check_homological(p: u32, f: &[Matrix], g: &[Matrix], name: &str) {
    let m = MatrixCategory::new(p).unwrap();
    assert_eq!(matrix_rank(&g[0], p), g[0].cols(), "{name}: T_0 g onto");
    for n in 0..f.len() {
        let fg = m.pre_compose(&f[n], &g[n]).unwrap();
        assert!(
            fg.entries().iter().all(|&x| x == 0),
            "{name}: T_{n}f ; T_{n}g"
        );
        assert_eq!(
            matrix_rank(&f[n], p) + matrix_rank(&g[n], p),
            f[n].cols(),
            "{name}: exact at T_{n} B"
        );
        if n + 1 < f.len() {
            let ker = f[n].rows() - matrix_rank(&f[n], p);
            let coker = g[n + 1].cols() - matrix_rank(&g[n + 1], p);
            assert_eq!(ker, coker, "{name}: δ at {n}");
        }
    }
}

#[test]
fn long_exact_sequences_of_derived_functors() {
    let mut rng = Rng(17);
    let top = 3;
    for (name, reps) in epi_cases() {
        let p = reps.field().field().characteristic();
        for g in random_epimorphisms(&reps, &mut rng, 1) {
            let (f, g) = short_exact(&reps, &g);
            // `R^n lim` and `L_n colim`.
            let (mut rf, mut rg, mut lf, mut lg) = (vec![], vec![], vec![], vec![]);
            for n in 0..=top {
                let r = RightDerived::new(reps.limit_functor(), n);
                rf.push(r.apply_morphism(&f).unwrap());
                rg.push(r.apply_morphism(&g).unwrap());
                let l = LeftDerived::new(reps.colimit_functor(), n);
                lf.push(l.apply_morphism(&f).unwrap());
                lg.push(l.apply_morphism(&g).unwrap());
            }
            check_cohomological(p, &rf, &rg, &format!("{name}: R lim"));
            check_homological(p, &lf, &lg, &format!("{name}: L colim"));
            // `Ext^n(M, −)` as `R^n Hom(M, −)`.
            let m = random_representation(&reps, &mut rng);
            let (mut ef, mut eg) = (vec![], vec![]);
            for n in 0..=top {
                let r = RightDerived::new(
                    HomFrom {
                        reps: &reps,
                        from: m.clone(),
                    },
                    n,
                );
                ef.push(r.apply_morphism(&f).unwrap());
                eg.push(r.apply_morphism(&g).unwrap());
            }
            check_cohomological(p, &ef, &eg, &format!("{name}: Ext(M, −)"));
            // `Ext^n(−, N)`, contravariant: `0 → Ext^0(C) → Ext^0(B) →
            // Ext^0(A) → Ext^1(C) → …`, by injectives of `N`.
            let n = random_representation(&reps, &mut rng);
            let by = ExtByInjectives::new(&reps, &n, top);
            let (gs, fs): (Vec<Matrix>, Vec<Matrix>) =
                (0..=top).map(|k| (by.map(&g, k), by.map(&f, k))).unzip();
            check_cohomological(p, &gs, &fs, &format!("{name}: Ext(−, N)"));
            // The dimensions agree with `ext_dimensions`.
            // (`Ext(g)` goes `Ext(C) → Ext(B)`, `Ext(f)` goes `Ext(B) →
            // Ext(A)`.)
            let (a, b, c) = (reps.source(&f), reps.range(&f), reps.range(&g));
            let ext = |x: &Representation| resolutions::ext_dimensions(&reps, x, &n, top).unwrap();
            let rows = |maps: &[Matrix]| maps.iter().map(Matrix::rows).collect::<Vec<_>>();
            let cols = |maps: &[Matrix]| maps.iter().map(Matrix::cols).collect::<Vec<_>>();
            assert_eq!(ext(&c), rows(&gs), "{name}");
            assert_eq!(ext(&b), cols(&gs), "{name}");
            assert_eq!(ext(&b), rows(&fs), "{name}");
            assert_eq!(ext(&a), cols(&fs), "{name}");
        }
    }
}

#[test]
fn derived_functors_satisfy_the_functor_laws_exactly() {
    let mut rng = Rng(18);
    for (name, reps) in epi_cases() {
        let v = reps.field();
        let sample = sample_representations(&reps, &mut rng, 3);
        for _ in 0..4 {
            let pick = |rng: &mut Rng| sample[rng.below(sample.len())].clone();
            let (a, b, c) = (pick(&mut rng), pick(&mut rng), pick(&mut rng));
            let alpha = random_morphism(&reps, &a, &b, &mut rng);
            let beta = random_morphism(&reps, &b, &c, &mut rng);
            let both = reps.pre_compose(&alpha, &beta).unwrap();
            for n in 0..3 {
                let l = LeftDerived::new(reps.colimit_functor(), n);
                let r = RightDerived::new(reps.limit_functor(), n);
                let e = RightDerived::new(
                    HomFrom {
                        reps: &reps,
                        from: c.clone(),
                    },
                    n,
                );
                assert_eq!(
                    l.apply_morphism(&both).unwrap(),
                    v.pre_compose(
                        &l.apply_morphism(&alpha).unwrap(),
                        &l.apply_morphism(&beta).unwrap()
                    )
                    .unwrap(),
                    "{name}: L_{n}"
                );
                assert_eq!(
                    r.apply_morphism(&both).unwrap(),
                    v.pre_compose(
                        &r.apply_morphism(&alpha).unwrap(),
                        &r.apply_morphism(&beta).unwrap()
                    )
                    .unwrap(),
                    "{name}: R^{n}"
                );
                assert_eq!(
                    e.apply_morphism(&both).unwrap(),
                    v.pre_compose(
                        &e.apply_morphism(&alpha).unwrap(),
                        &e.apply_morphism(&beta).unwrap()
                    )
                    .unwrap(),
                    "{name}: Ext^{n}(C, −)"
                );
                let id = reps.identity_morphism(&a);
                assert_eq!(
                    l.apply_morphism(&id).unwrap(),
                    v.identity_morphism(&l.apply_object(&a).unwrap())
                );
                assert_eq!(
                    r.apply_morphism(&id).unwrap(),
                    v.identity_morphism(&r.apply_object(&a).unwrap())
                );
                // A sum goes to the sum (the derived functors are additive).
                let other = random_morphism(&reps, &a, &b, &mut rng);
                let total = reps.addition_for_morphisms(&alpha, &other).unwrap();
                assert_eq!(
                    r.apply_morphism(&total).unwrap(),
                    v.addition_for_morphisms(
                        &r.apply_morphism(&alpha).unwrap(),
                        &r.apply_morphism(&other).unwrap()
                    )
                    .unwrap()
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Group cohomology against independent computations.

/// `dim H^n(G, F_p)`, `n ≤ up_to`, from the bar complex: `C^n = F_p^{G^n}`
/// and `(dφ)(g_1, …, g_{n+1}) = φ(g_2, …) + Σ_i (−1)^i φ(…, g_i g_{i+1},
/// …) + (−1)^{n+1} φ(g_1, …, g_n)`; ranks computed here.
fn bar_cohomology(g: &PermutationGroup, p: u32, up_to: usize) -> Vec<usize> {
    let elements = elements(g);
    let m = elements.len();
    let index = |x: &Permutation| elements.iter().position(|e| e == x).unwrap();
    let product: Vec<Vec<usize>> = elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| index(&a.compose(b).unwrap()))
                .collect()
        })
        .collect();
    let inverse: Vec<usize> = elements.iter().map(|a| index(&a.inverse())).collect();
    // `rank d^n` for `n = 0, …, up_to`.
    let ranks: Vec<usize> = (0..=up_to)
        .map(|n| {
            let rows = m.pow(n as u32);
            let cols = m.pow(n as u32 + 1);
            let digits = |mut x: usize, len: usize| -> Vec<usize> {
                let mut d = vec![0; len];
                for t in (0..len).rev() {
                    d[t] = x % m;
                    x /= m;
                }
                d
            };
            let number = |d: &[usize]| d.iter().fold(0, |x, &t| x * m + t);
            let row_of = |x: usize| -> Vec<(usize, i64)> {
                let xs = digits(x, n);
                let mut out = Vec::new();
                for h in 0..m {
                    // Face 0: `(h, x_1, …, x_n)`.
                    let mut y = vec![h];
                    y.extend(&xs);
                    out.push((number(&y), 1));
                    // Face `i`: `y_i y_{i+1} = x_i`, `y_i = h`.
                    for i in 0..n {
                        let mut y = xs[..i].to_vec();
                        y.push(h);
                        y.push(product[inverse[h]][xs[i]]);
                        y.extend(&xs[i + 1..]);
                        let sign = if (i + 1) % 2 == 0 { 1 } else { -1 };
                        out.push((number(&y), sign));
                    }
                    // Face `n + 1`: `(x_1, …, x_n, h)`.
                    let mut y = xs.clone();
                    y.push(h);
                    out.push((number(&y), if (n + 1) % 2 == 0 { 1 } else { -1 }));
                }
                out
            };
            if p == 2 {
                let words = cols.div_ceil(64);
                let packed = (0..rows)
                    .map(|x| {
                        let mut w = vec![0u64; words];
                        for (y, _) in row_of(x) {
                            w[y / 64] ^= 1 << (y % 64);
                        }
                        w
                    })
                    .collect();
                rank_bits(packed, cols)
            } else {
                let dense = (0..rows)
                    .map(|x| {
                        let mut r = vec![0i64; cols];
                        for (y, s) in row_of(x) {
                            r[y] += s;
                        }
                        r.iter()
                            .map(|&e| e.rem_euclid(i64::from(p)) as u32)
                            .collect()
                    })
                    .collect();
                rank(p, dense, cols)
            }
        })
        .collect();
    (0..=up_to)
        .map(|n| m.pow(n as u32) - ranks[n] - if n > 0 { ranks[n - 1] } else { 0 })
        .collect()
}

/// The dimensions of the invariants of `F_2[x, y]` in degrees `0, …, up_to`
/// under `x ↦ y`, `y ↦ x + y` (of order 3), by brute force.
fn invariants_of_z3_on_f2xy(up_to: usize) -> Vec<usize> {
    (0..=up_to)
        .map(|n| {
            // Monomials `x^a y^{n − a}`, `a = 0, …, n`; the image of each is
            // `y^a (x + y)^{n − a}`, expanded with binomials mod 2.
            let binomial = |n: usize, k: usize| -> u32 { u32::from((k & !n) == 0) };
            let images: Rows = (0..=n)
                .map(|a| {
                    let mut row = vec![0u32; n + 1];
                    let b = n - a;
                    for (k, x) in row.iter_mut().enumerate().take(b + 1) {
                        // `(x + y)^b ∋ C(b, k) x^k y^{b − k}`, times `y^a`.
                        *x ^= binomial(b, k);
                    }
                    row
                })
                .collect();
            let action_minus_one = sub(2, &images, &identity_rows(n + 1));
            n + 1 - rank(2, action_minus_one, n + 1)
        })
        .collect()
}

fn cohomology(reps: &Representations, m: &Representation, up_to: usize) -> Vec<usize> {
    let k = reps.trivial();
    let ext = resolutions::ext_dimensions(reps, &k, m, up_to).unwrap();
    for (n, &e) in ext.iter().enumerate().take(4) {
        let lim = RightDerived::new(reps.limit_functor(), n);
        assert_eq!(lim.apply_object(m).unwrap(), e, "R^{n} lim");
    }
    ext
}

#[test]
fn group_cohomology_of_larger_groups() {
    let heavy = !cfg!(debug_assertions);
    // `D_8` at 2: `n + 1` (`F_2[x, y, w]/(xy)`, from my knowledge).
    let reps = Representations::of_group(&d8(), 2, 100).unwrap();
    let d8_values = cohomology(&reps, &reps.trivial(), 6);
    assert_eq!(d8_values, vec![1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(bar_cohomology(&d8(), 2, 3), d8_values[..4]);
    // `Q_8` at 2: `1, 2, 2, 1`, periodic of period 4 (from my knowledge).
    let reps = Representations::of_group(&q8(), 2, 100).unwrap();
    let q8_values = cohomology(&reps, &reps.trivial(), 8);
    assert_eq!(q8_values, vec![1, 2, 2, 1, 1, 2, 2, 1, 1]);
    assert_eq!(bar_cohomology(&q8(), 2, 3), q8_values[..4]);
    // `A_4` at 2: the invariants of `H^*(V_4) = F_2[x, y]` under `Z/3`
    // (`V_4` is a normal abelian Sylow subgroup), computed here.
    let reps = Representations::of_group(&a4(), 2, 100).unwrap();
    let top = if heavy { 8 } else { 5 };
    let a4_values = cohomology(&reps, &reps.trivial(), top);
    assert_eq!(a4_values, invariants_of_z3_on_f2xy(top));
    assert_eq!(a4_values[..6], [1, 0, 1, 2, 1, 2]);
    assert_eq!(
        bar_cohomology(&a4(), 2, if heavy { 3 } else { 2 }),
        a4_values[..if heavy { 4 } else { 3 }]
    );
    // `A_4` at 3: `H^*(Z/3)` (the Lyndon–Hochschild–Serre sequence of `V_4
    // ⊲ A_4` collapses, as `|V_4|` is prime to 3): all 1.
    let reps = Representations::of_group(&a4(), 3, 100).unwrap();
    assert_eq!(cohomology(&reps, &reps.trivial(), 6), vec![1; 7]);
    assert_eq!(bar_cohomology(&a4(), 3, 2), vec![1, 1, 1]);
    // `S_3` at 3 against the bar complex.
    let reps = Representations::of_group(&s3(), 3, 100).unwrap();
    assert_eq!(
        bar_cohomology(&s3(), 3, 3),
        cohomology(&reps, &reps.trivial(), 3)
    );
    // Cyclic groups of prime-power order: all 1.
    for (q, p) in [(9, 3), (5, 5), (8, 2)] {
        let reps = Representations::of_group(&cyclic(q), p, 100).unwrap();
        assert_eq!(cohomology(&reps, &reps.trivial(), 5), vec![1; 6], "Z/{q}");
    }
}

#[test]
fn shapiro_on_permutation_modules() {
    // `H^n(G, F_p[G/H]) = H^n(H, F_p)` (Shapiro's lemma).
    let pairs = |g: &Permutation, x: usize, sets: &[[u32; 2]]| -> usize {
        let s = sets[x];
        let mut image = [g.images()[s[0] as usize], g.images()[s[1] as usize]];
        image.sort();
        sets.iter().position(|t| *t == image).unwrap()
    };
    let up_to = 5;
    // `S_3` on 3 points: the stabilizer is `Z/2`.
    for (p, expected) in [(2, vec![1; 6]), (3, vec![1, 0, 0, 0, 0, 0])] {
        let reps = Representations::of_group(&s3(), p, 100).unwrap();
        let m = natural_module(&reps, &elements(&s3()));
        assert_eq!(cohomology(&reps, &m, up_to), expected, "S_3 at {p}");
    }
    // `D_8` on the vertices (stabilizer `Z/2`) and on the two diagonals
    // (stabilizer a Klein four group).
    let reps = Representations::of_group(&d8(), 2, 100).unwrap();
    let e = elements(&d8());
    assert_eq!(
        cohomology(&reps, &natural_module(&reps, &e), up_to),
        vec![1; 6]
    );
    let diagonals = [[0, 2], [1, 3]];
    let m = permutation_module(&reps, &e, 2, |g, x| pairs(g, x, &diagonals));
    assert_eq!(cohomology(&reps, &m, up_to), vec![1, 2, 3, 4, 5, 6]);
    // `A_4` on 4 points (stabilizer `Z/3`) and on the three partitions into
    // pairs (stabilizer `V_4`), at 2 and 3.
    let e = elements(&a4());
    for (p, points, partitions) in [
        (2, vec![1, 0, 0, 0, 0, 0], vec![1, 2, 3, 4, 5, 6]),
        (3, vec![1; 6], vec![1, 0, 0, 0, 0, 0]),
    ] {
        let reps = Representations::of_group(&a4(), p, 100).unwrap();
        assert_eq!(cohomology(&reps, &natural_module(&reps, &e), up_to), points);
        // The partition `{0, x} | rest` is numbered `x − 1`.
        let m = permutation_module(&reps, &e, 3, |g, x| {
            let (a, b) = (g.images()[0] as usize, g.images()[x + 1] as usize);
            // The image partition contains `{a, b}`; find the part with 0.
            let partner = if a == 0 {
                b
            } else if b == 0 {
                a
            } else {
                // `{a, b}` avoids 0: the other part contains 0.
                (1..4).find(|&t| t != a && t != b).unwrap()
            };
            partner - 1
        });
        assert_eq!(cohomology(&reps, &m, up_to), partitions, "A_4 at {p}");
    }
    // The regular module is free: `H^{≥1} = 0`.
    let reps = Representations::of_group(&klein(), 2, 100).unwrap();
    let regular = reps.representable(0).unwrap();
    assert_eq!(cohomology(&reps, &regular, up_to), vec![1, 0, 0, 0, 0, 0]);
}

#[test]
fn cyclic_groups_on_random_modules() {
    // For `G = ⟨g⟩` of order `q` acting by `A`, with `N = Σ A^k`:
    // `H^0 = ker(A − 1)`, `H^odd = ker N / im(A − 1)`, `H^even = ker(A −
    // 1) / im N`; homology `H_0 = coker(A − 1)`, `H_odd = ker(A − 1) / im
    // N`, `H_even = ker N / im(A − 1)` (the periodic resolution).
    let mut rng = Rng(19);
    for (q, p, blocks) in [
        (4, 2, 4),
        (8, 2, 8),
        (3, 3, 3),
        (9, 3, 9),
        (5, 5, 5),
        (6, 3, 3),
    ] {
        let g = cyclic(q);
        let reps = Representations::of_group(&g, p, 100).unwrap();
        let e = elements(&g);
        for _ in 0..4 {
            // A random block-diagonal matrix of Jordan blocks `±(1 + N_r)`,
            // `r ≤ blocks` (`−1` only for `q = 6`), conjugated by a random
            // invertible matrix.
            let mut sizes = Vec::new();
            let mut n = 0;
            while n < 5 {
                let r = 1 + rng.below(blocks.min(4));
                sizes.push((r, q == 6 && rng.below(2) == 1));
                n += r;
            }
            let mut a = vec![vec![0u32; n]; n];
            let mut at = 0;
            for &(r, negative) in &sizes {
                for i in 0..r {
                    a[at + i][at + i] = if negative { p - 1 } else { 1 };
                    if i + 1 < r {
                        a[at + i][at + i + 1] = if negative { p - 1 } else { 1 };
                    }
                }
                at += r;
            }
            let (s, s_inv) = loop {
                let s: Rows = (0..n)
                    .map(|_| (0..n).map(|_| rng.below(p as usize) as u32).collect())
                    .collect();
                if rank(p, s.clone(), n) == n {
                    let inv = reps
                        .field()
                        .inverse(&reps.field().matrix(n, n, s.concat()).unwrap())
                        .unwrap();
                    break (s, rows_of(&inv));
                }
            };
            let a = mat_mul(p, &mat_mul(p, &s_inv, &a, n, n), &s, n, n);
            let mut powers = vec![identity_rows(n)];
            for k in 1..q {
                powers.push(mat_mul(p, &powers[k - 1], &a, n, n));
            }
            assert_eq!(mat_mul(p, &powers[q - 1], &a, n, n), identity_rows(n));
            // The element `h` is `g^{h(0)}`.
            let maps = e
                .iter()
                .map(|h| powers[h.images()[0] as usize].clone())
                .collect();
            let m = rep_of(&reps, &[n], maps).unwrap();
            let r_a = rank(p, sub(p, &a, &identity_rows(n)), n);
            let mut norm = vec![vec![0u32; n]; n];
            for pw in &powers {
                for i in 0..n {
                    for j in 0..n {
                        norm[i][j] = (norm[i][j] + pw[i][j]) % p;
                    }
                }
            }
            let r_n = rank(p, norm, n);
            let up_to = 5;
            let expected: Vec<usize> = (0..=up_to)
                .map(|k| match k {
                    0 => n - r_a,
                    k if k % 2 == 1 => n - r_n - r_a,
                    _ => n - r_a - r_n,
                })
                .collect();
            assert_eq!(cohomology(&reps, &m, up_to), expected, "Z/{q} at {p}");
            let homology: Vec<usize> = (0..=3)
                .map(|k| {
                    LeftDerived::new(reps.colimit_functor(), k)
                        .apply_object(&m)
                        .unwrap()
                })
                .collect();
            assert_eq!(
                homology,
                vec![n - r_a, n - r_a - r_n, n - r_n - r_a, n - r_a - r_n]
            );
        }
    }
}

#[test]
fn dimension_shift_through_the_syzygy() {
    // `0 → Ω k → P → k → 0` with `P` projective and injective (group
    // algebras are self-injective) and `p` dividing `|G|`: `H^0(Ω k) = 1`,
    // `H^1(Ω k) = 1`, `H^n(Ω k) = H^{n−1}(k)` for `n ≥ 2`.
    for (name, g, p) in [
        ("S_3", s3(), 3),
        ("Klein four", klein(), 2),
        ("Z/4", cyclic(4), 2),
        ("D_8", d8(), 2),
    ] {
        let reps = Representations::of_group(&g, p, 100).unwrap();
        let k = reps.trivial();
        let epsilon = reps.epimorphism_from_projective(&k).unwrap();
        let omega = reps.kernel(&epsilon).unwrap().vertex;
        let h = cohomology(&reps, &k, 4);
        let shifted = cohomology(&reps, &omega, 5);
        assert_eq!(shifted[..2], [1, 1], "{name}");
        assert_eq!(shifted[2..], h[1..], "{name}");
    }
}

// ---------------------------------------------------------------------------
// Edge cases and refusals.

#[test]
fn zero_dimensional_objects_everywhere() {
    for (name, cat) in small_categories() {
        let reps = Representations::new(Arc::clone(&cat), 2).unwrap();
        let zero = reps.zero_object().unwrap();
        let k = reps.trivial();
        assert_eq!(reps.hom_structure_on_objects(&zero, &zero).unwrap(), 0);
        assert_eq!(reps.morphisms(&zero, &k, 4).unwrap().len(), 1);
        assert_eq!(reps.morphisms(&k, &zero, 4).unwrap().len(), 1);
        let epsilon = reps.epimorphism_from_projective(&zero).unwrap();
        assert_eq!(reps.source(&epsilon), zero, "{name}");
        let eta = reps.monomorphism_into_injective(&zero).unwrap();
        assert_eq!(reps.range(&eta), zero, "{name}");
        let r = resolutions::projective_resolution(&reps, &zero, 3).unwrap();
        assert!(r.complex().objects().iter().all(|o| o.dimension() == 0));
        assert_eq!(
            resolutions::ext_dimensions(&reps, &zero, &k, 3).unwrap(),
            vec![0; 4]
        );
        assert_eq!(
            resolutions::ext_dimensions(&reps, &k, &zero, 3).unwrap(),
            vec![0; 4]
        );
        for n in 0..3 {
            assert_eq!(
                LeftDerived::new(reps.colimit_functor(), n)
                    .apply_object(&zero)
                    .unwrap(),
                0
            );
            assert_eq!(
                RightDerived::new(reps.limit_functor(), n)
                    .apply_object(&zero)
                    .unwrap(),
                0
            );
        }
        // A simple is zero at every other object.
        for c in 0..cat.object_count() {
            let s = simple(&reps, c);
            let e = reps.epimorphism_from_projective(&s).unwrap();
            assert!(reps.is_epimorphism(&e).unwrap());
            let into = reps.zero_morphism(&s, &zero).unwrap();
            let kernel = reps.kernel(&into).unwrap();
            assert_eq!(kernel.vertex, s);
            let cokernel = reps
                .cokernel(&reps.zero_morphism(&zero, &s).unwrap())
                .unwrap();
            assert_eq!(cokernel.vertex, s);
        }
    }
}

#[test]
fn from_generators_refuses_what_breaks_a_relation() {
    let f3 = MatrixCategory::new(3).unwrap();
    let f2 = MatrixCategory::new(2).unwrap();
    // `Z/2`: a generator of order 4 is refused.
    let reps = Representations::of_group(&cyclic(2), 3, 10).unwrap();
    let order4 = f3.matrix(2, 2, vec![0, 1, 2, 0]).unwrap();
    assert!(matches!(
        reps.from_generators(vec![2], vec![order4]),
        Err(Error::NotWellDefined(_))
    ));
    let swap = f3.matrix(2, 2, vec![0, 1, 1, 0]).unwrap();
    assert_eq!(
        reps.from_generators(vec![2], vec![swap])
            .unwrap()
            .dimension(),
        2
    );
    // The idempotent monoid: a nilpotent is refused, an idempotent kept.
    let reps = Representations::new(idempotent_monoid(), 2).unwrap();
    assert_eq!(reps.category().generating_set().len(), 1);
    let nil = f2.matrix(2, 2, vec![0, 1, 0, 0]).unwrap();
    assert!(reps.from_generators(vec![2], vec![nil.clone()]).is_err());
    let idem = f2.matrix(2, 2, vec![1, 1, 0, 0]).unwrap();
    assert!(reps.from_generators(vec![2], vec![idem.clone()]).is_ok());
    // The nilpotent monoid `a³ = a²`: `N_3` (with `N³ = 0 ≠ N²`) is
    // refused, `N_2` kept.
    let reps = Representations::new(nilpotent_monoid(), 2).unwrap();
    let n3 = f2.matrix(3, 3, vec![0, 1, 0, 0, 0, 1, 0, 0, 0]).unwrap();
    assert!(reps.from_generators(vec![3], vec![n3]).is_err());
    let n2 = f2.matrix(2, 2, vec![0, 1, 0, 0]).unwrap();
    assert!(reps.from_generators(vec![2], vec![n2]).is_ok());
    // The commutative square: maps that do not commute are refused.
    let reps = Representations::new(square(), 2).unwrap();
    let set = reps.category().generating_set().to_vec();
    assert_eq!(set.len(), 4);
    let one = f2.matrix(1, 1, vec![1]).unwrap();
    let zero = f2.matrix(1, 1, vec![0]).unwrap();
    // The generator out of 0 into 1 is set to 0, every other to 1.
    let cat = Arc::clone(reps.category());
    let gens: Vec<Matrix> = set
        .iter()
        .map(|&s| {
            if (cat.dom(s), cat.cod(s)) == (0, 1) {
                zero.clone()
            } else {
                one.clone()
            }
        })
        .collect();
    assert!(reps.from_generators(vec![1; 4], gens).is_err());
    assert!(
        reps.from_generators(vec![1; 4], vec![one.clone(); 4])
            .is_ok()
    );
    // Two objects with an idempotent: `e` must be idempotent.
    let reps = Representations::new(two_objects_idempotent(), 2).unwrap();
    let set = reps.category().generating_set().to_vec();
    let cat = Arc::clone(reps.category());
    let gens = |e: &Matrix| -> Vec<Matrix> {
        set.iter()
            .map(|&s| {
                if cat.dom(s) == 1 {
                    e.clone()
                } else {
                    f2.matrix(1, 2, vec![1, 0]).unwrap()
                }
            })
            .collect()
    };
    assert!(reps.from_generators(vec![1, 2], gens(&nil)).is_err());
    assert!(reps.from_generators(vec![1, 2], gens(&idem)).is_ok());
}

#[test]
fn from_generators_refuses_bad_shapes_and_entries() {
    let reps = Representations::new(chain(2), 3).unwrap();
    let f3 = MatrixCategory::new(3).unwrap();
    // The wrong shape is `NotADiagram`, as for `representation`.
    let wrong = f3.matrix(2, 1, vec![1, 1]).unwrap();
    assert!(matches!(
        reps.from_generators(vec![1, 1], vec![wrong]),
        Err(Error::NotADiagram)
    ));
    // Entries of another field, not below `p`, are refused (not reduced).
    let big = MatrixCategory::new(65_521)
        .unwrap()
        .matrix(1, 1, vec![65_520])
        .unwrap();
    assert!(reps.from_generators(vec![1, 1], vec![big.clone()]).is_err());
    let two = MatrixCategory::new(5)
        .unwrap()
        .matrix(1, 1, vec![3])
        .unwrap();
    assert!(reps.from_generators(vec![1, 1], vec![two]).is_err());
    // Wrong counts.
    assert!(matches!(
        reps.from_generators(vec![1], vec![f3.matrix(1, 1, vec![1]).unwrap()]),
        Err(Error::WrongLength { .. })
    ));
    assert!(matches!(
        reps.from_generators(vec![1, 1], vec![]),
        Err(Error::WrongLength { .. })
    ));
    // `ν⁻¹` refuses coordinates not below `p`.
    let k = reps.trivial();
    assert!(reps.interpret_as_morphism(&k, &k, &big).is_err());
}

#[test]
fn values_of_another_category_or_field_are_refused() {
    let z2 = Representations::of_group(&cyclic(2), 2, 10).unwrap();
    let chain3 = Representations::new(chain(3), 2).unwrap();
    let chain3_at_3 = Representations::new(Arc::clone(chain3.category()), 3).unwrap();
    let (k, t, t3) = (z2.trivial(), chain3.trivial(), chain3_at_3.trivial());
    let id_k = z2.identity_morphism(&k);
    let mismatch =
        |r: caylex_cap::Result<()>| assert!(matches!(r, Err(Error::CategoryMismatch)), "{r:?}");
    for (c, foreign) in [(&chain3, &k), (&chain3, &t3), (&chain3_at_3, &t)] {
        let own = c.trivial();
        let id = z2.identity_morphism(foreign);
        let _ = id;
        mismatch(c.morphism(foreign, &own, vec![]).map(|_| ()));
        mismatch(c.hom_structure_on_objects(foreign, &own).map(|_| ()));
        mismatch(c.hom_structure_on_objects(&own, foreign).map(|_| ()));
        mismatch(c.epimorphism_from_projective(foreign).map(|_| ()));
        mismatch(c.monomorphism_into_injective(foreign).map(|_| ()));
        mismatch(resolutions::ext_dimensions(c, foreign, &own, 2).map(|_| ()));
        mismatch(c.limit_functor().apply_object(foreign).map(|_| ()));
        mismatch(c.colimit_functor().apply_object(foreign).map(|_| ()));
        mismatch(c.morphisms(foreign, &own, 10).map(|_| ()));
        mismatch(c.zero_morphism(foreign, &own).map(|_| ()));
        mismatch(c.direct_sum(&[own.clone(), foreign.clone()]).map(|_| ()));
        let x = c.field().matrix(1, 1, vec![1]).unwrap();
        mismatch(c.interpret_as_morphism(foreign, &own, &x).map(|_| ()));
        assert!(!c.is_well_defined_object(foreign));
    }
    // Morphisms of another category.
    mismatch(chain3.kernel(&id_k).map(|_| ()));
    mismatch(chain3.cokernel(&id_k).map(|_| ()));
    mismatch(chain3.interpret_morphism(&id_k).map(|_| ()));
    mismatch(chain3.limit_functor().apply_morphism(&id_k).map(|_| ()));
    mismatch(chain3.colimit_functor().apply_morphism(&id_k).map(|_| ()));
    mismatch(chain3.inverse(&id_k).map(|_| ()));
    mismatch(chain3.additive_inverse_for_morphisms(&id_k).map(|_| ()));
    let id_t = chain3.identity_morphism(&t);
    mismatch(chain3.hom_structure_on_morphisms(&id_k, &id_t).map(|_| ()));
    mismatch(chain3.pre_compose(&id_k, &id_k).map(|_| ()));
    assert!(!chain3.is_well_defined_morphism(&id_k));
    // Huge degrees are errors, not overflows.
    assert!(resolutions::ext_dimensions(&z2, &k, &k, usize::MAX).is_err());
    assert!(
        LeftDerived::new(z2.colimit_functor(), usize::MAX)
            .apply_object(&k)
            .is_err()
    );
    assert!(
        RightDerived::new(z2.limit_functor(), usize::MAX)
            .apply_object(&k)
            .is_err()
    );
    assert!(
        LeftDerived::new(z2.colimit_functor(), usize::MAX)
            .apply_morphism(&id_k)
            .is_err()
    );
    assert!(
        RightDerived::new(z2.limit_functor(), usize::MAX)
            .apply_morphism(&id_k)
            .is_err()
    );
}

/// Whether `m` is a functor at every composable pair (not only at the
/// generators), computed here.
fn functorial_everywhere(reps: &Representations, m: &Representation) -> bool {
    let cat = reps.category();
    let p = reps.field().field().characteristic();
    let objects = cat.object_count();
    (0..objects as u32)
        .all(|c| rows_of(m.map(cat.identity(c))) == identity_rows(m.dims()[c as usize]))
        && (0..cat.morphism_count() as u32).all(|f| {
            cat.leaving(cat.cod(f)).iter().all(|&g| {
                let h = cat.then(f, g).unwrap();
                let (a, b) = (m.dims()[cat.dom(f) as usize], m.dims()[cat.cod(f) as usize]);
                let c = m.dims()[cat.cod(g) as usize];
                let _ = a;
                mat_mul(p, &rows_of(m.map(f)), &rows_of(m.map(g)), b, c) == rows_of(m.map(h))
            })
        })
}

fn natural_map(reps: &Representations, phi: &RepMap) -> bool {
    let parts: Vec<Rows> = phi.components().iter().map(rows_of).collect();
    functorial_everywhere(reps, phi.source())
        && functorial_everywhere(reps, phi.range())
        && natural_everywhere(reps, phi.source(), phi.range(), &parts)
}

#[test]
fn proven_constructions_hold_independently() {
    // The constructions whose checks release builds skip, checked here at
    // every composable pair and every morphism (in both builds).
    let mut rng = Rng(20);
    for (name, reps) in epi_cases() {
        let sample = sample_representations(&reps, &mut rng, 3);
        for m in &sample {
            assert!(functorial_everywhere(&reps, m), "{name}");
            let epsilon = reps.epimorphism_from_projective(m).unwrap();
            assert!(natural_map(&reps, &epsilon), "{name}: ε");
            let eta = reps.monomorphism_into_injective(m).unwrap();
            assert!(natural_map(&reps, &eta), "{name}: η");
            let k = reps.kernel(&epsilon).unwrap();
            assert!(natural_map(&reps, &k.legs[0]), "{name}: kernel");
            let q = reps.cokernel(&eta).unwrap();
            assert!(natural_map(&reps, &q.legs[0]), "{name}: cokernel");
        }
        for _ in 0..6 {
            let a = &sample[rng.below(sample.len())];
            let b = &sample[rng.below(sample.len())];
            let s = reps.direct_sum(&[a.clone(), b.clone()]).unwrap();
            for f in s.injections.iter().chain(&s.projections) {
                assert!(natural_map(&reps, f), "{name}: direct sum");
            }
            let phi = random_morphism(&reps, a, b, &mut rng);
            assert!(natural_map(&reps, &phi), "{name}: ν⁻¹");
            let k = reps.kernel(&phi).unwrap();
            let q = reps.cokernel(&phi).unwrap();
            assert!(
                natural_map(&reps, &k.legs[0]) && natural_map(&reps, &q.legs[0]),
                "{name}"
            );
            // The universal morphisms of the kernel and cokernel.
            let t = random_representation(&reps, &mut rng);
            let into = random_morphism(&reps, &t, &k.vertex, &mut rng);
            let tau = reps.pre_compose(&into, &k.legs[0]).unwrap();
            let lifted = reps.kernel_lift(&phi, &k, &tau).unwrap();
            assert!(natural_map(&reps, &lifted), "{name}: kernel lift");
            assert_eq!(lifted, into, "{name}: the kernel lift is unique");
            let out = random_morphism(&reps, &q.vertex, &t, &mut rng);
            let tau = reps.pre_compose(&q.legs[0], &out).unwrap();
            let colifted = reps.cokernel_colift(&phi, &q, &tau).unwrap();
            assert_eq!(colifted, out, "{name}: the cokernel colift is unique");
            // The inverse of an automorphism (`1 + (nilpotent)` or a scalar).
            let two = reps
                .addition_for_morphisms(&reps.identity_morphism(a), &reps.identity_morphism(a))
                .unwrap();
            if reps.is_isomorphism(&two).unwrap() {
                let inverse = reps.inverse(&two).unwrap();
                assert!(natural_map(&reps, &inverse), "{name}: inverse");
            }
        }
        for c in 0..reps.category().object_count() as u32 {
            assert!(functorial_everywhere(
                &reps,
                &reps.representable(c).unwrap()
            ));
            assert!(functorial_everywhere(
                &reps,
                &reps.corepresentable_dual(c).unwrap()
            ));
        }
    }
}

#[test]
fn empty_and_discrete_categories() {
    // No objects: everything is zero.
    let empty = Arc::new(ValidatedFinCat::from_fn(0, vec![], vec![], vec![], |_, _| None).unwrap());
    let reps = Representations::new(empty, 2).unwrap();
    let k = reps.trivial();
    assert_eq!(k.dimension(), 0);
    assert_eq!(
        resolutions::ext_dimensions(&reps, &k, &k, 3).unwrap(),
        vec![0; 4]
    );
    assert_eq!(
        RightDerived::new(reps.limit_functor(), 0)
            .apply_object(&k)
            .unwrap(),
        0
    );
    assert_eq!(
        LeftDerived::new(reps.colimit_functor(), 1)
            .apply_object(&k)
            .unwrap(),
        0
    );
    assert!(matches!(
        reps.representable(0),
        Err(Error::OutOfRange { .. })
    ));
    // Three objects and only identities: semisimple, `lim = colim = ⊕`.
    let discrete = poset(3, |a, b| a == b);
    let reps = Representations::new(discrete, 3).unwrap();
    let k = reps.trivial();
    assert_eq!(
        resolutions::ext_dimensions(&reps, &k, &k, 3).unwrap(),
        vec![3, 0, 0, 0]
    );
    assert_eq!(reps.limit_functor().apply_object(&k).unwrap(), 3);
    assert_eq!(reps.colimit_functor().apply_object(&k).unwrap(), 3);
    assert!(matches!(
        reps.corepresentable_dual(3),
        Err(Error::OutOfRange { .. })
    ));
    // Not a prime.
    assert!(matches!(
        Representations::new(chain(2), 4),
        Err(Error::NotWellDefined(_))
    ));
}

#[test]
fn limits_and_colimits_of_posets_with_ends() {
    // In the square, `0` is initial and `3` terminal: `lim M = M(0)` and
    // `colim M = M(3)`, both exact, so `R^{≥1} lim = L_{≥1} colim = 0`.
    let mut rng = Rng(21);
    let reps = Representations::new(square(), 3).unwrap();
    for m in sample_representations(&reps, &mut rng, 6) {
        assert_eq!(reps.limit_functor().apply_object(&m).unwrap(), m.dims()[0]);
        assert_eq!(
            reps.colimit_functor().apply_object(&m).unwrap(),
            m.dims()[3]
        );
        for n in 1..3 {
            assert_eq!(
                RightDerived::new(reps.limit_functor(), n)
                    .apply_object(&m)
                    .unwrap(),
                0
            );
            assert_eq!(
                LeftDerived::new(reps.colimit_functor(), n)
                    .apply_object(&m)
                    .unwrap(),
                0
            );
        }
    }
    // In `vee` (`1 ← 0 → 2`), `0` is initial: `lim M = M(0)`; `colim` is
    // the pushout `(M(1) ⊕ M(2)) / M(0)`, of dimension `dim M(1) + dim
    // M(2) − rank(M(0) → M(1) ⊕ M(2))`.
    let reps = Representations::new(vee(), 2).unwrap();
    let cat = Arc::clone(reps.category());
    for m in sample_representations(&reps, &mut rng, 6) {
        assert_eq!(reps.limit_functor().apply_object(&m).unwrap(), m.dims()[0]);
        let to = |d: u32| {
            cat.leaving(0)
                .iter()
                .copied()
                .find(|&g| cat.cod(g) == d)
                .unwrap()
        };
        let both: Rows = (0..m.dims()[0])
            .map(|i| {
                let mut row = m.map(to(1)).row(i).to_vec();
                row.extend(m.map(to(2)).row(i));
                row
            })
            .collect();
        let r = rank(2, both, m.dims()[1] + m.dims()[2]);
        assert_eq!(
            reps.colimit_functor().apply_object(&m).unwrap(),
            m.dims()[1] + m.dims()[2] - r
        );
    }
}

#[test]
fn universal_morphisms_of_a_callers_cone_are_checked() {
    // Over `F_2[Z/2]`: the augmentation `ι: F_2[Z/2] → k` is natural, kills
    // `0: k → 0`, but is not monic, so the cone `(F_2[Z/2], ι)` is not a
    // kernel of it. The lift of `id_k` read off objectwise, `[1, 0]`, is not
    // natural (`[1, 0] · g = [0, 1]`): an error in every build, never a
    // morphism that fails naturality. Dually for the norm `k → F_2[Z/2]`,
    // not epic, as a cokernel of `0: 0 → k`.
    let reps = Representations::of_group(&cyclic(2), 2, 10).unwrap();
    let k = reps.trivial();
    let regular = reps.representable(0).unwrap();
    let zero = reps.zero_object().unwrap();
    let augmentation = reps.epimorphism_from_projective(&k).unwrap();
    assert_eq!(reps.source(&augmentation), regular);
    let to_zero = reps.zero_morphism(&k, &zero).unwrap();
    let fake = caylex_cap::Cone {
        vertex: regular.clone(),
        legs: vec![augmentation],
    };
    let id = reps.identity_morphism(&k);
    assert!(matches!(
        reps.kernel_lift(&to_zero, &fake, &id),
        Err(Error::NotWellDefined(_))
    ));
    let norm = reps.monomorphism_into_injective(&k).unwrap();
    assert_eq!(reps.range(&norm).dimension(), 2);
    let from_zero = reps.zero_morphism(&zero, &k).unwrap();
    let fake = caylex_cap::Cone {
        vertex: reps.range(&norm),
        legs: vec![norm],
    };
    assert!(matches!(
        reps.cokernel_colift(&from_zero, &fake, &id),
        Err(Error::NotWellDefined(_))
    ));
    // The true kernel and cokernel still give the factorizations.
    let kernel = reps.kernel(&to_zero).unwrap();
    assert!(reps.kernel_lift(&to_zero, &kernel, &id).is_ok());
    let cokernel = reps.cokernel(&from_zero).unwrap();
    assert!(reps.cokernel_colift(&from_zero, &cokernel, &id).is_ok());
}
