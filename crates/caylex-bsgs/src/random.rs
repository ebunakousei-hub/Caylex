//! Randomized Schreier–Sims and the giant test (0.6.6).
//!
//! Deterministic Schreier–Sims sifts every Schreier generator, and for large
//! degrees most of the work is spent on relations of a chain that is already
//! complete, or on the many strong generators those relations insert. Here
//! random elements of `G = <inputs>` are sifted instead, and each nontrivial
//! residue is inserted exactly as a seed would be, so the levels remain a
//! valid partial chain: level `i` holds elements of `G` fixing `base[..i]`,
//! and its orbit is contained in the basic orbit of `G^(i)`. The product of
//! the orbit lengths is therefore at most `|G|`, with equality only for a
//! complete chain (see `direct_strong_chain`). Random elements never decide
//! completeness: the chain is certified only when that product reaches an
//! order known to equal `|G|`, either a caller's bound (which is at least
//! `|G|`) or the order proved by the giant test; otherwise the deterministic
//! `close` finishes from the partial chain, as before.
//!
//! **Giant test.** If `G` is transitive on `n` points (or on its only orbit
//! of two or more points, all others being fixed) and some element of `G`
//! has a cycle of prime length `p` with `n/2 < p < n - 2`, then `G` contains
//! `Alt(n)`. The other cycles of that element are shorter than `p`, so its
//! power by their least common multiple (coprime to `p`) is a `p`-cycle. A
//! transitive group containing a `p`-cycle with `p > n/2` is primitive: a
//! block system with blocks of size `1 < b < n` would be permuted by the
//! cycle with order dividing `p`, so either `p <= n/b < n/2` blocks move or
//! every block is fixed and the cycle's support lies inside one block, of
//! size at least `p > n/2`. Jordan's theorem then gives `Alt(n) <= G` for a
//! primitive group with a `p`-cycle, `p <= n - 3`. So `|G| = n!/2` when every
//! input is even and `n!` otherwise. Random elements only search for the
//! witness; the conclusion is exact.
//!
//! The walk is product replacement with an accumulator, seeded by the
//! degree, so construction is deterministic. Every walk step records one
//! instruction of the input straight-line program, so inserted elements keep
//! their expressions in the input generators.
use super::*;

/// Product replacement over the input generators, with expressions.
pub(super) struct ProductReplacement {
    slots: Vec<(Vec<u32>, usize)>,
    accumulator: (Vec<u32>, usize),
    product: Vec<u32>,
    state: u64,
}
impl ProductReplacement {
    /// Ten slots (or one per generator), fifty warm-up steps.
    pub(super) fn new(group: &mut PermutationGroup, seed: u64) -> Option<Self> {
        let generators = group.original.clone();
        if generators.is_empty() {
            return None;
        }
        let arena = Arc::make_mut(&mut group.arena);
        let slots = (0..generators.len().max(10))
            .map(|i| {
                let id = generators[i % generators.len()];
                (arena.get(id).images().to_vec(), arena.expressions[id.0])
            })
            .collect();
        let identity = arena.recipes.len();
        arena.recipes.push(SlpInstruction::Identity);
        let mut walk = Self {
            slots,
            accumulator: ((0..group.degree as u32).collect(), identity),
            product: vec![0; group.degree],
            state: seed,
        };
        for _ in 0..50 {
            walk.step(arena);
        }
        Some(walk)
    }
    fn below(&mut self, bound: usize) -> usize {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % bound as u64) as usize
    }
    /// `slot[i] <- slot[i] * slot[j]` or `slot[j] * slot[i]`, then
    /// `accumulator <- accumulator * slot[i]` (right action: the left factor
    /// acts first).
    fn step(&mut self, arena: &mut GeneratorArena) {
        let r = self.slots.len();
        let i = self.below(r);
        let mut j = self.below(r - 1);
        if j >= i {
            j += 1;
        }
        let left = self.below(2) == 0;
        let (first, second) = if left { (j, i) } else { (i, j) };
        for x in 0..self.product.len() {
            self.product[x] = self.slots[second].0[self.slots[first].0[x] as usize];
        }
        let expression = arena.recipes.len();
        arena.recipes.push(SlpInstruction::Compose(
            self.slots[first].1,
            self.slots[second].1,
        ));
        self.slots[i].0.copy_from_slice(&self.product);
        self.slots[i].1 = expression;
        let slot = &self.slots[i].0;
        for x in self.accumulator.0.iter_mut() {
            *x = slot[*x as usize];
        }
        let expression = arena.recipes.len();
        arena
            .recipes
            .push(SlpInstruction::Compose(self.accumulator.1, self.slots[i].1));
        self.accumulator.1 = expression;
    }
    /// The next random element and its expression.
    pub(super) fn next(&mut self, arena: &mut GeneratorArena) -> (&[u32], usize) {
        self.step(arena);
        (&self.accumulator.0, self.accumulator.1)
    }
}

fn is_prime(p: usize) -> bool {
    p >= 2 && (2..).take_while(|d| d * d <= p).all(|d| p % d != 0)
}

/// Whether some cycle of `images` has prime length `p` with
/// `m/2 < p < m - 2`, `m` the size of the orbit it acts on.
fn has_jordan_cycle(images: &[u32], m: usize, seen: &mut [bool]) -> bool {
    let n = images.len();
    seen.fill(false);
    let mut found = false;
    for start in 0..n {
        if seen[start] {
            continue;
        }
        let mut length = 0;
        let mut x = start;
        while !seen[x] {
            seen[x] = true;
            x = images[x] as usize;
            length += 1;
        }
        found |= 2 * length > m && length + 2 < m && is_prime(length);
    }
    found
}

/// Random elements examined by the giant test. A random element of `Sym(n)`
/// or `Alt(n)` has such a cycle with probability about the sum of `1/p` over
/// the primes in `(n/2, n - 2)`, roughly `ln 2 / ln n` (about 0.1 for
/// `n = 1000`); a miss only costs the deterministic construction.
const GIANT_TRIES: usize = 160;
/// Consecutive random elements sifting to the identity before the phase
/// gives up on a bound it has not reached.
const RANDOM_PATIENCE: usize = 32;

impl PermutationGroup {
    /// `|G|` when the giant test proves `Alt(Ω) <= G` (see the module
    /// documentation), from the inputs alone. `Ω` is the only orbit of more
    /// than one point; every other point is fixed by `G`, so `G` acts
    /// faithfully on `Ω` and the test applies to that action.
    pub(super) fn giant_order(
        &mut self,
        walk: &mut ProductReplacement,
    ) -> Result<Option<GroupOrder>> {
        let n = self.degree;
        // The orbits, by a search over the input generators.
        let mut seen = vec![false; n];
        let mut stack = Vec::new();
        let mut support = 0;
        for start in 0..n {
            if seen[start] {
                continue;
            }
            seen[start] = true;
            stack.push(start as u32);
            let mut size = 0;
            while let Some(x) = stack.pop() {
                size += 1;
                for &id in &self.original {
                    let y = self.arena.get(id).images()[x as usize];
                    if !seen[y as usize] {
                        seen[y as usize] = true;
                        stack.push(y);
                    }
                }
            }
            if size > 1 {
                if support > 0 {
                    return Ok(None);
                }
                support = size;
            }
        }
        if support < 8 {
            return Ok(None);
        }
        for _ in 0..GIANT_TRIES {
            checkpoint()?;
            let arena = Arc::make_mut(&mut self.arena);
            let (images, _) = walk.next(arena);
            if has_jordan_cycle(images, support, &mut seen) {
                self.stats.giant_certificates += 1;
                let even = self.original.iter().all(|&id| self.arena.get(id).is_even());
                let mut order = GroupOrder::one();
                for k in 2..=support as u32 {
                    if !(even && k == 2) {
                        order.multiply(k);
                    }
                }
                return Ok(Some(order));
            }
        }
        Ok(None)
    }

    /// Sift random elements into the partial chain, inserting residues as
    /// seeds are (at every level down to the one where the sift stopped),
    /// until its order equals `target` (`true`; the caller certifies) or
    /// `RANDOM_PATIENCE` consecutive elements sift to the identity
    /// (`false`). Caches are refreshed once, at the end.
    pub(super) fn random_phase(
        &mut self,
        walk: &mut ProductReplacement,
        target: &GroupOrder,
    ) -> Result<bool> {
        let mut residue = Vec::with_capacity(self.degree);
        let mut sift_points = Vec::with_capacity(self.degree);
        let mut word = Vec::new();
        let mut quiet = 0;
        let mut checked_extensions = None;
        let reached = loop {
            checkpoint()?;
            if checked_extensions != Some(self.stats.orbit_extensions) {
                checked_extensions = Some(self.stats.orbit_extensions);
                if &self.order() == target {
                    break true;
                }
            }
            if quiet >= RANDOM_PATIENCE {
                break false;
            }
            let arena = Arc::make_mut(&mut self.arena);
            let (images, expression) = walk.next(arena);
            self.stats.random_elements += 1;
            residue.clear();
            residue.extend_from_slice(images);
            let depth = sift_record(&mut residue, &self.levels, &self.arena, 0, &mut sift_points);
            if is_identity(&residue) {
                quiet += 1;
                continue;
            }
            quiet = 0;
            // Keep the element itself (with its expression), so the residue's
            // word starts from it as a seed's does.
            let images = images.to_vec();
            let arena = Arc::make_mut(&mut self.arena);
            let (hash, existing) = arena.find_images(&images);
            let id = match existing {
                Some(id) => id,
                None => arena.insert_new(Permutation::new(images)?, hash, expression),
            };
            self.insert_residue(
                &residue,
                0,
                depth,
                ResidueSource::Seed { id, start: 0 },
                &sift_points,
                &mut word,
                false,
            )?;
            self.stats.random_insertions += 1;
        };
        self.refresh_caches();
        Ok(reached)
    }

    /// After the random phase has certified a complete chain, keep at level
    /// `i` the generators of level `i + 1` and, among its own, only those
    /// that extend the orbit of `base[i]` until it is the whole basic orbit
    /// `Δ_i` (deepest level first). The list generates a subgroup of `G^(i)`
    /// containing `G^(i+1)` and moving `base[i]` onto all of `Δ_i`, so it has
    /// order at least `|Δ_i| |G^(i+1)| = |G^(i)|` and equals `G^(i)`; nesting
    /// is kept. Random residues are otherwise entered at every level above
    /// their sifting depth, which leaves the top levels with about as many
    /// generators as the chain has residues. Cost:
    /// `O(sum_i |Δ_i| (|R_i| + |S_i|))` image lookups, `R_i` the kept list.
    pub(super) fn reduce_random_levels(&mut self) -> Result<()> {
        let mut kept: Vec<GeneratorId> = Vec::new();
        for i in (0..self.levels.len()).rev() {
            checkpoint()?;
            let target = self.levels[i].orbit.len();
            let mut level = Level::new(self.degree, self.base[i]);
            for &id in &kept {
                level.add_generator(id, &self.arena)?;
            }
            for &id in &self.levels[i].generators {
                if level.orbit.len() == target {
                    break;
                }
                let g = self.arena.get(id).images();
                if level.orbit.iter().any(|&x| !level.contains(g[x as usize])) {
                    level.add_generator(id, &self.arena)?;
                    kept.push(id);
                }
            }
            if level.orbit.len() != target {
                return Err(Error::Verification(
                    "reduced level lost part of its orbit".into(),
                ));
            }
            level.checked.fill(level.orbit.len());
            self.levels[i] = Arc::new(level);
            self.stats.level_allocations += 1;
        }
        self.refresh_caches();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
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
    fn factorial(n: u32, even: bool) -> GroupOrder {
        let mut order = GroupOrder::one();
        for k in 2..=n {
            if !(even && k == 2) {
                order.multiply(k);
            }
        }
        order
    }
    /// The exact Schreier check, membership of products of the inputs, and
    /// the input SLPs of strong generators and of a random permutation.
    fn check(group: &PermutationGroup, inputs: &[Permutation], state: &mut u64) {
        let report = group.verify().unwrap();
        assert_eq!(report.order, group.order());
        let mut p = Permutation::identity(group.degree()).unwrap();
        for k in 0..40 {
            p = p.compose(&inputs[k * 7 % inputs.len()]).unwrap();
            assert!(group.contains(&p).unwrap());
        }
        for s in group.strong_generators().take(12) {
            let slp = group.factorize_in_input_generators(s).unwrap().unwrap();
            assert_eq!(&group.evaluate_input_slp(&slp).unwrap(), s);
        }
        let q = random(group.degree(), state);
        let slp = group.factorize_in_input_generators(&q).unwrap();
        assert_eq!(slp.is_some(), group.contains(&q).unwrap());
        if let Some(slp) = slp {
            assert_eq!(group.evaluate_input_slp(&slp).unwrap(), q);
        }
    }

    #[test]
    fn giants_are_recognised_and_certified() {
        let mut state = 5;
        let mut certified = 0;
        for n in [8usize, 9, 13, 24, 40, 61] {
            let all: Vec<u32> = (0..n as u32).collect();
            let odd: Vec<u32> = if n % 2 == 1 {
                all.clone()
            } else {
                all[1..].to_vec()
            };
            // (inputs, size of the moved orbit)
            let cases: Vec<(Vec<Permutation>, usize)> = vec![
                (vec![cycle(n, &[0, 1]), cycle(n, &all)], n),
                (vec![cycle(n, &[0, 1, 2]), cycle(n, &odd)], n),
                (vec![cycle(n, &[0, 1]), cycle(n, &all[..n - 2])], n - 2),
                (vec![random(n, &mut state), random(n, &mut state)], 0),
            ];
            for (inputs, support) in cases {
                let group = PermutationGroup::new(n, inputs.clone()).unwrap();
                certified += group.stats().giant_certificates;
                let even = inputs.iter().all(Permutation::is_even);
                if support > 0 {
                    assert_eq!(group.order(), factorial(support as u32, even), "n = {n}");
                }
                if even {
                    assert!(!group.contains(&cycle(n, &[0, 1])).unwrap());
                }
                check(&group, &inputs, &mut state);
            }
        }
        assert!(certified >= 18, "{certified}");
    }

    #[test]
    fn large_random_giants_need_little_schreier_closure() {
        let mut state = 11;
        let n = 120;
        let inputs = vec![random(n, &mut state), random(n, &mut state)];
        let group = PermutationGroup::new(n, inputs.clone()).unwrap();
        let stats = group.stats();
        assert_eq!(stats.giant_certificates, 1);
        assert!(stats.random_insertions > 0);
        assert!(stats.schreier_candidates <= 4 * n as u64 + 64);
        let support = group.orbits().iter().map(Vec::len).max().unwrap() as u32;
        let even = inputs.iter().all(Permutation::is_even);
        assert_eq!(group.order(), factorial(support, even));
        // Fewer than n - i generators at level i after the reduction.
        for (i, count) in group.level_generator_counts().enumerate() {
            assert!(count < n - i, "level {i}: {count}");
        }
        check(&group, &inputs, &mut state);
    }

    #[test]
    fn groups_with_long_prime_cycles_that_are_not_giants() {
        // AGL(1, p) (p-cycles with p = n), PSL(2, 7) on 8 points (7-cycles,
        // 7 = n - 1) and two giants on separate orbits: the test must not
        // fire, and the construction gives the true order.
        let mut state = 3;
        for p in [11u32, 13, 29] {
            let n = p as usize;
            let shift = Permutation::new((0..p).map(|x| (x + 1) % p).collect()).unwrap();
            let primitive_root = (2..p)
                .find(|&a| {
                    let mut x = 1u32;
                    (1..p - 1).all(|_| {
                        x = x * a % p;
                        x != 1
                    })
                })
                .unwrap();
            let scale = Permutation::new((0..p).map(|x| x * primitive_root % p).collect()).unwrap();
            let inputs = vec![shift, scale];
            let group = PermutationGroup::new(n, inputs.clone()).unwrap();
            assert_eq!(group.stats().giant_certificates, 0);
            assert_eq!(group.order().to_string(), (p * (p - 1)).to_string());
            check(&group, &inputs, &mut state);
        }
        // PSL(2, 7) on the projective line {0, …, 6, ∞ = 7}.
        let inf = 7u32;
        let map = |f: &dyn Fn(u32) -> u32| Permutation::new((0..8).map(f).collect()).unwrap();
        let inverse = |x: u32| (1..7).find(|&y| x * y % 7 == 1).unwrap();
        let inputs = vec![
            map(&|x| if x == inf { inf } else { (x + 1) % 7 }),
            map(&|x| if x == inf { inf } else { 2 * x % 7 }),
            map(&|x| {
                if x == inf {
                    0
                } else if x == 0 {
                    inf
                } else {
                    (7 - inverse(x)) % 7
                }
            }),
        ];
        let group = PermutationGroup::new(8, inputs.clone()).unwrap();
        assert_eq!(group.stats().giant_certificates, 0);
        assert_eq!(group.order().to_string(), "168");
        check(&group, &inputs, &mut state);
        // Sym(10) x Sym(10) on two orbits.
        let n = 20;
        let a: Vec<u32> = (0..10).collect();
        let b: Vec<u32> = (10..20).collect();
        let inputs = vec![
            cycle(n, &[0, 1]),
            cycle(n, &a),
            cycle(n, &[10, 11]),
            cycle(n, &b),
        ];
        let group = PermutationGroup::new(n, inputs.clone()).unwrap();
        assert_eq!(group.stats().giant_certificates, 0);
        let mut order = factorial(10, false);
        order.multiply_order(&factorial(10, false));
        assert_eq!(group.order(), order);
        check(&group, &inputs, &mut state);
    }

    #[test]
    fn known_orders_use_random_elements_and_loose_bounds_fall_back() {
        let mut state = 17;
        let n = 60;
        let inputs = vec![random(n, &mut state), random(n, &mut state)];
        let reference = PermutationGroup::new(n, inputs.clone()).unwrap();
        let order = reference.order();
        let exact =
            PermutationGroup::with_base_and_exact_order(n, inputs.clone(), &[], Some(&order))
                .unwrap();
        assert_eq!(exact.order(), order);
        assert!(exact.stats().random_elements > 0);
        check(&exact, &inputs, &mut state);
        // A bound twice the order is never reached: the phase gives up and
        // the deterministic closure finds the true order.
        let mut loose = order.clone();
        loose.multiply(2);
        let bounded =
            PermutationGroup::with_base_and_order_bound(n, inputs.clone(), &[], &loose).unwrap();
        assert_eq!(bounded.order(), order);
        check(&bounded, &inputs, &mut state);
        // A bound below the order is rejected.
        let small = factorial(5, false);
        assert!(PermutationGroup::with_base_and_order_bound(n, inputs, &[], &small).is_err());
    }
}
