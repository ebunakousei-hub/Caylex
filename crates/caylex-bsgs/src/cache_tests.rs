//! The completed transversal layout (`settle_caches`) under every budget:
//! rows are audited by `verify`, stay within the budget, follow the depth
//! order, and sifting through ancestors' rows answers as without rows.
use super::*;

fn cycle(n: usize, points: &[u32]) -> Permutation {
    Permutation::from_cycles(n, &[points]).unwrap()
}
fn random(n: usize, state: &mut u64) -> Permutation {
    let mut images: Vec<u32> = (0..n as u32).collect();
    for i in (1..n).rev() {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        images.swap(i, (*state >> 33) as usize % (i + 1));
    }
    Permutation::new(images).unwrap()
}

#[test]
fn settled_rows_follow_depth_within_every_budget() {
    let n = 40;
    let all: Vec<u32> = (0..n as u32).collect();
    let inputs = [
        vec![cycle(n, &[0, 1]), cycle(n, &all)],
        vec![cycle(n, &[0, 1, 2]), cycle(n, &all[1..])],
        vec![
            cycle(n, &[0, 1]),
            cycle(n, &all[..20]),
            cycle(n, &all[20..]),
        ],
    ];
    let mut state = 11;
    for generators in inputs {
        let reference = PermutationGroup::with_base_and_options(
            n,
            generators.clone(),
            &[],
            BuildOptions {
                transversal_cache_bytes: 0,
            },
        )
        .unwrap();
        assert_eq!(reference.retained_transversal_bytes(), 0);
        let samples: Vec<Permutation> = (0..30).map(|_| random(n, &mut state)).collect();
        let members: Vec<Permutation> = (0..30)
            .map(|_| {
                let mut p = Permutation::identity(n).unwrap();
                for _ in 0..25 {
                    let g = &generators[(state as usize >> 9) % generators.len()];
                    state = state
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add(1);
                    p = p.compose(g).unwrap();
                }
                p
            })
            .collect();
        for budget in [0, 200, 1_000, 5_000, 20_000, 100_000, 8 << 20] {
            let options = BuildOptions {
                transversal_cache_bytes: budget,
            };
            let group =
                PermutationGroup::with_base_and_options(n, generators.clone(), &[], options)
                    .unwrap();
            let prefix: Vec<u32> = random(n, &mut state).images()[..5].to_vec();
            let derived = [
                group.clone(),
                group.rebased(&prefix).unwrap(),
                group.pointwise_stabilizer(&prefix[..2]).unwrap(),
            ];
            for g in &derived {
                g.verify().unwrap();
                assert!(g.retained_transversal_bytes() <= budget, "{budget}");
                // Rows are taken by depth: no row at depth d while a point of
                // depth below d - 1 (at depth 2 or more) at any level lacks one.
                let mut deepest_row = 0;
                let mut shallowest_gap = u32::MAX;
                for level in &g.levels {
                    for (k, &d) in level.depths().iter().enumerate() {
                        if d < 2 {
                            continue;
                        }
                        if level.inverse_row(level.orbit[k]).is_some() {
                            deepest_row = deepest_row.max(d);
                        } else {
                            shallowest_gap = shallowest_gap.min(d);
                        }
                    }
                }
                if std::ptr::eq(g, &derived[0]) {
                    assert!(deepest_row <= shallowest_gap.saturating_add(1), "{budget}");
                }
                for p in samples.iter().chain(&members) {
                    let expected = reference.contains(p).unwrap();
                    let in_group = g.order() == reference.order();
                    if in_group {
                        assert_eq!(g.contains(p).unwrap(), expected, "{budget}");
                    }
                    let mut workspace = MembershipWorkspace::default();
                    assert_eq!(
                        g.contains_with_workspace(p, &mut workspace).unwrap(),
                        g.factorize(p).unwrap().is_some()
                    );
                }
            }
            assert_eq!(group.order(), reference.order());
        }
    }
}
