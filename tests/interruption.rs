//! Deterministic atomicity sweeps: every operation that documents a
//! resource-limit guarantee is interrupted at each of its checkpoints in turn
//! (by `FaultInjection`, so no timing is involved) and the guarantee checked.
use caylex::*;
use caylex_core::resources::FaultInjection;

fn cycle(n: usize, points: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[points]).unwrap()
}
fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *state >> 33
}
fn random(n: usize, state: &mut u64) -> Permutation {
    let mut images: Vec<u32> = (0..n as u32).collect();
    for i in (1..n).rev() {
        images.swap(i, next(state) as usize % (i + 1));
    }
    Permutation::new(images).unwrap()
}
fn wreath(k: u32, m: u32) -> PermutationGroup {
    let n = (k * m) as usize;
    let shift = Permutation::new((0..k * m).map(|x| (x + k) % (k * m)).collect()).unwrap();
    let block: Vec<u32> = (0..k).collect();
    PermutationGroup::new(n, vec![cycle(n, &[0, 1]), cycle(n, &block), shift]).unwrap()
}
fn symmetric(n: usize) -> PermutationGroup {
    let all: Vec<u32> = (0..n as u32).collect();
    PermutationGroup::new(n, vec![cycle(n, &[0, 1]), cycle(n, &all)]).unwrap()
}
fn is_interruption<T: std::fmt::Debug>(result: &Result<T>) -> bool {
    matches!(
        result,
        Err(Error::TimeLimit {
            elapsed_ms: 0,
            limit_ms: 0
        })
    )
}

/// Run `op` once uninterrupted under a counter and return its checkpoint count.
fn count_checkpoints<T>(op: impl FnOnce() -> T) -> (T, u64) {
    let counter = FaultInjection::counting();
    let value = op();
    (value, counter.checkpoints())
}

/// Nearly uniform random elements of `group` by product replacement, so
/// that a chain describing a proper subset fails to sift some of them.
fn members(group: &PermutationGroup, count: usize, state: &mut u64) -> Vec<Permutation> {
    let generators: Vec<Permutation> = group.generators().cloned().collect();
    let mut pool: Vec<Permutation> = generators.iter().cycle().take(10).cloned().collect();
    let mut x = Permutation::identity(group.degree()).unwrap();
    let mut out = Vec::new();
    for step in 0..100 + 10 * count {
        let i = next(state) as usize % pool.len();
        let j = (i + 1 + next(state) as usize % (pool.len() - 1)) % pool.len();
        let factor = if next(state) % 2 == 0 {
            pool[j].clone()
        } else {
            pool[j].inverse()
        };
        pool[i] = pool[i].compose(&factor).unwrap();
        x = x.compose(&pool[i]).unwrap();
        if step >= 100 && step % 10 == 0 {
            out.push(x.clone());
        }
    }
    out
}

/// Whether a sweep runs its costly checks at checkpoint `n` of `total`:
/// `verify`, rebuilding from the generators, or redoing the whole operation.
/// `verify` alone takes up to 60 ms on a partly rebased degree-64 chain in a
/// release build (far more in debug builds, which also audit every rebuilt
/// chain), so `expensive` cases run them near both ends and at a stride.
/// Every point still gets the structural and membership checks, which alone
/// already catch a chain mixing conjugated and old levels.
fn verify_at(n: u64, total: u64, expensive: bool) -> bool {
    let stride = match (expensive, cfg!(debug_assertions)) {
        (false, _) => 1,
        (true, false) => 16,
        (true, true) => 128,
    };
    n <= 2 || n + 2 > total || n % stride == 0
}

/// `group` is a complete chain of the same group as `reference`; `full` adds
/// `verify` and a rebuild from its generators to the membership checks.
fn assert_same_group(
    group: &PermutationGroup,
    reference: &PermutationGroup,
    samples: &[Permutation],
    outsiders: &[Permutation],
    full: bool,
    context: &str,
) {
    if full {
        group
            .verify()
            .unwrap_or_else(|e| panic!("{context}: verify failed: {e}"));
    }
    assert_eq!(group.order(), reference.order(), "{context}: order");
    for p in reference.input_generators().chain(samples) {
        assert!(group.contains(p).unwrap(), "{context}: lost a member");
    }
    for p in outsiders {
        assert_eq!(
            group.contains(p).unwrap(),
            reference.contains(p).unwrap(),
            "{context}: membership changed"
        );
    }
    for s in group.strong_generators() {
        assert!(reference.contains(s).unwrap(), "{context}: foreign element");
    }
    // The generating set must generate the whole group, not just a chain
    // with the right orbit lengths (a full check: debug builds audit the
    // rebuilt chain, which costs far more than the interrupted operation).
    if full {
        let generators: Vec<Permutation> = group.generators().cloned().collect();
        let rebuilt = PermutationGroup::new(group.degree(), generators).unwrap();
        assert_eq!(rebuilt.order(), reference.order(), "{context}: generators");
    }
}

/// Groups of degree at least 64 (so long base moves conjugate tails) and
/// small ones (so every move is a chain of adjacent swaps), each with a
/// random prefix whose rebase passes a few hundred to a few thousand
/// checkpoints (the sweep is quadratic in that count).
fn rebase_cases(state: &mut u64) -> Vec<(&'static str, PermutationGroup, Vec<u32>)> {
    let cases: Vec<(&'static str, PermutationGroup, usize)> = vec![
        ("Sym(64)", symmetric(64), 3),
        ("wreath(4,16)", wreath(4, 16), 1),
        ("wreath(8,8)", wreath(8, 8), 1),
        (
            "two giants",
            PermutationGroup::new(
                64,
                vec![
                    cycle(64, &[0, 1]),
                    cycle(64, &(0..40).collect::<Vec<_>>()),
                    cycle(64, &[40, 41, 42]),
                    cycle(64, &(41..64).collect::<Vec<_>>()),
                ],
            )
            .unwrap(),
            3,
        ),
        ("Sym(12)", symmetric(12), 10),
        ("wreath(3,5)", wreath(3, 5), 6),
    ];
    cases
        .into_iter()
        .map(|(name, group, depth)| {
            let order: Vec<u32> = random(group.degree(), state).images().to_vec();
            (name, group, order[..depth].to_vec())
        })
        .collect()
}

#[test]
fn interrupted_rebase_keeps_a_complete_chain_of_the_same_group() {
    let mut state = 0x5eed;
    let mut conjugated = 0;
    let mut sweeps = 0u64;
    for (name, group, prefix) in rebase_cases(&mut state) {
        let samples = members(&group, 16, &mut state);
        let outsiders: Vec<Permutation> =
            (0..4).map(|_| random(group.degree(), &mut state)).collect();
        let mut done = group.clone();
        let (result, total) = count_checkpoints(|| done.rebase(&prefix));
        result.unwrap();
        assert!(done.base().starts_with(&prefix));
        conjugated += done.stats().conjugated_tails;
        assert!(total > 0, "{name}: no checkpoints");
        for n in 1..=total + 1 {
            let context = format!("{name}: rebase interrupted at checkpoint {n} of {total}");
            let mut interrupted = group.clone();
            let fault = FaultInjection::fail_at(n);
            let result = interrupted.rebase(&prefix);
            let fired = fault.fired();
            drop(fault);
            if n <= total {
                assert!(fired, "{context}: checkpoint not reached");
                assert!(is_interruption(&result), "{context}: {result:?}");
            } else {
                assert!(!fired && result.is_ok(), "{context}: {result:?}");
            }
            let verify = verify_at(n, total, group.degree() >= 64);
            assert_same_group(&interrupted, &group, &samples, &outsiders, verify, &context);
            // The interrupted chain resumes to the requested prefix.
            interrupted.rebase(&prefix).unwrap();
            assert!(interrupted.base().starts_with(&prefix), "{context}");
            let context = format!("{context}, resumed");
            let verify = verify && n + 2 > total;
            assert_same_group(&interrupted, &group, &samples, &outsiders, verify, &context);
            sweeps += 1;
        }
    }
    assert!(conjugated > 0, "no case conjugated a tail");
    assert!(sweeps > 50, "{sweeps}");
}

#[test]
fn interrupted_rebased_leaves_the_source_complete() {
    let mut state = 0xbead;
    for (name, group, prefix) in rebase_cases(&mut state) {
        let samples = members(&group, 16, &mut state);
        let outsiders: Vec<Permutation> =
            (0..4).map(|_| random(group.degree(), &mut state)).collect();
        let (result, total) = count_checkpoints(|| group.rebased(&prefix));
        let expected = result.unwrap();
        assert!(expected.base().starts_with(&prefix));
        for n in 1..=total + 1 {
            let context = format!("{name}: rebased interrupted at checkpoint {n} of {total}");
            let source = group.clone();
            let fault = FaultInjection::fail_at(n);
            let result = source.rebased(&prefix);
            let fired = fault.fired();
            drop(fault);
            // `rebased` takes `&self`, but shares levels and arena with
            // the copy it changes: the source must stay the complete chain.
            assert_identical(&source, &group, &context);
            let full = verify_at(n, total, group.degree() >= 64);
            assert_same_group(&source, &group, &samples, &outsiders, full, &context);
            if n <= total {
                assert!(fired, "{context}: checkpoint not reached");
                assert!(is_interruption(&result), "{context}: {:?}", result.err());
            } else {
                let rebased = result.unwrap();
                assert!(!fired && rebased.base().starts_with(&prefix), "{context}");
                assert_same_group(&rebased, &group, &samples, &outsiders, true, &context);
            }
        }
    }
}

/// `group` has the very chain of `original` (`verify` is left to the caller).
fn assert_identical(group: &PermutationGroup, original: &PermutationGroup, context: &str) {
    assert_eq!(group.base(), original.base(), "{context}: base");
    assert_eq!(group.order(), original.order(), "{context}: order");
    assert!(
        group.orbit_sizes().eq(original.orbit_sizes()),
        "{context}: orbits"
    );
    assert!(
        group.input_generators().eq(original.input_generators()),
        "{context}: inputs"
    );
    assert!(
        group.generators().eq(original.generators()),
        "{context}: generators"
    );
    assert!(
        group.strong_generators().eq(original.strong_generators()),
        "{context}: strong generators"
    );
    assert!(
        group
            .level_generator_counts()
            .eq(original.level_generator_counts()),
        "{context}: level generators"
    );
}

#[test]
fn interrupted_adjoin_generator_restores_the_original_group() {
    let mut state = 0xad10;
    // Each adjoin passes at most a few thousand checkpoints.
    let n = 32;
    let all: Vec<u32> = (0..n as u32).collect();
    let cases: Vec<(&str, PermutationGroup, Permutation)> = vec![
        (
            "C32 + transposition",
            PermutationGroup::new(n, vec![cycle(n, &all)]).unwrap(),
            cycle(n, &[0, 1]),
        ),
        ("wreath(3,4) + random", wreath(3, 4), random(12, &mut state)),
        (
            "wreath(4,4) + block swap",
            wreath(4, 4),
            Permutation::new(vec![4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]).unwrap(),
        ),
        (
            "Sym(8) on 20 points + 13-cycle",
            PermutationGroup::new(
                20,
                vec![cycle(20, &[0, 1]), cycle(20, &[0, 1, 2, 3, 4, 5, 6, 7])],
            )
            .unwrap(),
            cycle(20, &(7..20).collect::<Vec<_>>()),
        ),
        (
            "C3 + transposition",
            PermutationGroup::new(5, vec![cycle(5, &[0, 1, 2])]).unwrap(),
            cycle(5, &[0, 1]),
        ),
        ("member of Sym(12)", symmetric(12), cycle(12, &[3, 7])),
        ("identity", wreath(3, 5), Permutation::identity(15).unwrap()),
    ];
    for (name, group, p) in cases {
        let mut grown = group.clone();
        let (result, total) = count_checkpoints(|| grown.adjoin_generator(p.clone()));
        let grew = result.unwrap();
        let mut expected_generators: Vec<Permutation> = group.generators().cloned().collect();
        expected_generators.push(p.clone());
        let expected = PermutationGroup::new(group.degree(), expected_generators).unwrap();
        assert_eq!(grown.order(), expected.order(), "{name}");
        assert_eq!(grew, grown.order() != group.order(), "{name}");
        for k in 1..=total + 1 {
            let context = format!("{name}: adjoin interrupted at checkpoint {k} of {total}");
            let mut interrupted = group.clone();
            let fault = FaultInjection::fail_at(k);
            let result = interrupted.adjoin_generator(p.clone());
            let fired = fault.fired();
            drop(fault);
            if k <= total {
                assert!(fired, "{context}: checkpoint not reached");
                assert!(is_interruption(&result), "{context}: {result:?}");
                assert_identical(&interrupted, &group, &context);
                interrupted.verify().unwrap();
                // The restored group can still be grown (growing costs as
                // much as the whole uninterrupted run, hence the stride).
                if !verify_at(k, total, true) {
                    continue;
                }
                assert_eq!(interrupted.adjoin_generator(p.clone()).unwrap(), grew);
            } else {
                assert!(!fired, "{context}");
                assert_eq!(result.unwrap(), grew, "{context}");
            }
            assert_eq!(interrupted.order(), expected.order(), "{context}");
            assert!(
                interrupted.input_generators().eq(grown.input_generators()),
                "{context}: inputs"
            );
            interrupted.verify().unwrap();
        }
    }
}

#[test]
fn interrupted_factorization_reports_a_resource_limit_or_the_exact_answer() {
    let pow = |base: u32, exponent: u32| {
        let mut x = GroupOrder::one();
        for _ in 0..exponent {
            x.multiply(base);
        }
        x
    };
    let mut cases = vec![
        GroupOrder::from_u128(99_991 * 100_003),
        GroupOrder::from_u128(2 * 3 * 65_521 * 65_537),
        GroupOrder::from_u128(1),
        pow(2, 600),
    ];
    let mut mixed = pow(3, 700);
    mixed.multiply_order(&pow(2, 300));
    mixed.multiply(49_999);
    mixed.multiply(50_021);
    cases.push(mixed);
    cases.push(symmetric(40).order());
    for value in cases {
        let (result, total) = count_checkpoints(|| value.try_factorize());
        let expected = result.unwrap();
        assert_eq!(expected, value.factorize());
        for n in 1..=total + 1 {
            let fault = FaultInjection::fail_at(n);
            let result = value.try_factorize();
            let fired = fault.fired();
            drop(fault);
            if n <= total {
                assert!(fired && is_interruption(&result), "{value} at {n}/{total}");
            } else {
                assert!(!fired, "{value}");
                assert_eq!(result.unwrap(), expected, "{value}");
            }
        }
    }
}
