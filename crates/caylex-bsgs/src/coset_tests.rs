//! Right cosets through the cached chain for the lexicographic base: brute
//! force on small groups with bases chosen against the lexicographic order,
//! the cache after in-place changes and clones, and interruptions while the
//! cache is built.
use super::*;
use caylex_core::resources::FaultInjection;

fn cycle(n: usize, points: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[points]).unwrap()
}
struct Rng(u64);
impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % bound
    }
    fn permutation(&mut self, n: usize) -> Permutation {
        let mut images: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            images.swap(i, self.below(i + 1));
        }
        Permutation::new(images).unwrap()
    }
}
/// Small groups, each with its points reversed as a preferred base so that
/// the lexicographic base needs base changes.
fn groups() -> Vec<PermutationGroup> {
    let n = 7;
    let reversed: Vec<u32> = (0..n as u32).rev().collect();
    let generator_sets = vec![
        vec![cycle(n, &[0, 1]), cycle(n, &[0, 1, 2, 3, 4, 5, 6])],
        vec![cycle(n, &[0, 1, 2]), cycle(n, &[2, 3, 4, 5, 6])],
        vec![cycle(n, &[1, 4]), cycle(n, &[2, 5, 6])],
        vec![
            Permutation::from_cycles(n, &[&[0, 3], &[1, 4], &[2, 5]]).unwrap(),
            cycle(n, &[0, 1, 2]),
        ],
        vec![cycle(n, &[3, 6])],
        vec![],
    ];
    let mut out = vec![];
    for generators in generator_sets {
        out.push(PermutationGroup::new(n, generators.clone()).unwrap());
        out.push(PermutationGroup::with_base(n, generators, &reversed).unwrap());
    }
    out
}
fn brute_minimum(group: &PermutationGroup, r: &Permutation) -> Permutation {
    let elements = group.elements(10_000).unwrap().unwrap();
    elements
        .iter()
        .map(|g| g.compose(r).unwrap())
        .min_by(|a, b| a.images().cmp(b.images()))
        .unwrap()
}

#[test]
fn coset_minima_match_brute_force_for_every_base() {
    let mut rng = Rng(3);
    for group in groups() {
        for _ in 0..12 {
            let r = rng.permutation(group.degree());
            let expected = brute_minimum(&group, &r);
            let (canonical, witness) = group.right_coset_minimum(&r).unwrap();
            assert_eq!(canonical, expected);
            assert!(group.contains(&witness).unwrap());
            assert_eq!(witness.compose(&r).unwrap(), canonical);
            let coset = group.right_coset(r.clone()).unwrap();
            assert_eq!(coset.canonical_representative(), &canonical);
            assert_eq!(coset.witness(), &witness);
            assert_eq!(coset.group().base(), group.base());
            let owned = RightCoset::new(group.clone(), r).unwrap();
            assert_eq!(owned.canonical_representative(), &canonical);
            assert_eq!(owned.witness(), &witness);
        }
        // The cached chain is a complete chain of the same group whose base
        // starts with the lexicographic base.
        let lex = group.lex.0.get().expect("cached after use");
        lex.group.verify().unwrap();
        assert_eq!(lex.group.order(), group.order());
        assert!(
            lex.group.base()[..lex.depth]
                .windows(2)
                .all(|w| w[0] < w[1])
        );
        assert!(group.clone().lex.0.get().is_none(), "clones start empty");
    }
}

#[test]
fn in_place_changes_drop_the_cache() {
    let n = 7;
    let mut rng = Rng(5);
    let reversed: Vec<u32> = (0..n as u32).rev().collect();
    let mut group = PermutationGroup::with_base(n, vec![cycle(n, &[2, 5])], &reversed).unwrap();
    let r = rng.permutation(n);
    group.right_coset_minimum(&r).unwrap();
    assert!(group.lex.0.get().is_some());
    // A larger group: the old minimum would be wrong.
    assert!(group.adjoin_generator(cycle(n, &[0, 3, 6])).unwrap());
    assert!(group.lex.0.get().is_none());
    assert_eq!(
        group.right_coset_minimum(&r).unwrap().0,
        brute_minimum(&group, &r)
    );
    group.rebase(&[6, 0]).unwrap();
    assert!(group.lex.0.get().is_none());
    assert_eq!(
        group.right_coset_minimum(&r).unwrap().0,
        brute_minimum(&group, &r)
    );
    group.right_coset_minimum(&r).unwrap();
    group.refresh_transversal_caches().unwrap();
    assert!(group.lex.0.get().is_none());
    // A stabilizer of a group with a cache is a different group.
    let stabilizer = group.pointwise_stabilizer(&[0]).unwrap();
    assert_eq!(
        stabilizer.right_coset_minimum(&r).unwrap().0,
        brute_minimum(&stabilizer, &r)
    );
}

#[test]
fn interrupted_cache_construction_leaves_no_cache() {
    // Degree 64 with a reversed base: the lexicographic chain is reached by
    // conjugated tails and adjacent swaps, both interrupted below.
    let n = 64;
    let all: Vec<u32> = (0..n as u32).collect();
    let reversed: Vec<u32> = all.iter().rev().copied().collect();
    let group = PermutationGroup::with_base(
        n,
        vec![cycle(n, &[0, 1]), cycle(n, &all[..40]), cycle(n, &[40, 63])],
        &reversed[..8],
    )
    .unwrap();
    let mut rng = Rng(7);
    let r = rng.permutation(n);
    let expected = group.right_coset_minimum(&r).unwrap();
    let total = {
        let fresh = group.clone();
        let counter = FaultInjection::counting();
        fresh.right_coset_minimum(&r).unwrap();
        counter.checkpoints()
    };
    // Every early checkpoint, then about 150 spread over the rest (each
    // failure rebuilds the chain from the start).
    let stride = (total / 150).max(1) as usize;
    let mut interrupted_build = 0;
    for k in (1..=30).chain((31..=total).step_by(stride)) {
        let fresh = group.clone();
        let result = {
            let _fault = FaultInjection::fail_at(k);
            fresh.right_coset_minimum(&r)
        };
        assert!(
            matches!(result, Err(Error::TimeLimit { .. })),
            "checkpoint {k}"
        );
        // The cache is either absent (interrupted while it was built) or
        // complete (interrupted afterwards), and the next call is right.
        match fresh.lex.0.get() {
            None => interrupted_build += 1,
            Some(lex) => {
                lex.group.verify().unwrap();
                assert_eq!(lex.group.order(), group.order());
            }
        }
        assert_eq!(fresh.right_coset_minimum(&r).unwrap(), expected);
    }
    assert!(interrupted_build > 100, "{interrupted_build}");
}
