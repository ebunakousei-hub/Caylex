//! Base change by conjugation (0.6.6).
//!
//! Let the chain be complete and let `p` lie in the basic orbit of level
//! `i`, with `t` the transversal element of that level taking `base[i]` to
//! `p`. Since `t ∈ G^(i)`, conjugation by `t` maps `G^(i)` onto itself and
//! the stabilizer chain of `G^(i)` for the base `(base[i], base[i+1], …)`
//! onto a stabilizer chain of `G^(i)` for `(base[i]^t, base[i+1]^t, …)`,
//! whose first point is `p`. Levels above `i` are unchanged: their
//! subgroups `G^(j)`, `j < i`, are the same sets and their transversals are
//! still coset representatives of `G^(j+1)`. Each level from `i` on is
//! relabelled point by point (`x ↦ x^t`) and its generators `s` replaced by
//! `t^-1 s t`, in `O((levels - i) n + gens n)` image lookups. Bringing `p`
//! to position `i` by adjacent swaps instead costs one swap per position it
//! moves, each a search over two basic orbits. Conjugated generators keep
//! their input SLPs (`t` is a word of tree edges).
//!
//! Conjugation adds generators to the arena; when the arena has grown well
//! beyond what the chain references, [`PermutationGroup::compact_arena`]
//! rebuilds it with the referenced permutations only (the SLP recipes are
//! kept as they are).
use super::*;

impl PermutationGroup {
    /// Replace levels `position..` by their conjugates under the transversal
    /// element of level `position` taking its base point to `point`. The
    /// chain must be complete and `point` must be in that level's orbit.
    pub(super) fn conjugate_tail(&mut self, position: usize, point: u32) -> Result<()> {
        let n = self.degree;
        let level = &self.levels[position];
        debug_assert!(level.contains(point));
        let mut t = Vec::with_capacity(n);
        let mut path = Vec::new();
        level.transversal(point, &self.arena, &mut t, &mut path);
        let mut word = Vec::new();
        level.append_word(point, false, &self.arena, &mut word);
        let mut t_inverse = vec![0u32; n];
        for (x, &y) in t.iter().enumerate() {
            t_inverse[y as usize] = x as u32;
        }
        let arena = Arc::make_mut(&mut self.arena);
        let t_expression = arena.word_expression(&word);
        let t_inverse_expression = arena.recipes.len();
        arena.recipes.push(SlpInstruction::Inverse(t_expression));
        // Conjugates of every generator and tree edge of the tail, both
        // orientations, computed once (deeper levels share generators).
        // Indexed by arena id: every id looked up (a tail generator or tree
        // edge, or its inverse) is in the arena before the first conjugate is
        // added, so the table never needs to grow. (A hash map here cost a
        // quarter of conjugating the tail of `Sym(256)`; measured.)
        let mut conjugate: Vec<u32> = vec![u32::MAX; arena.permutations.len()];
        let mut images = vec![0u32; n];
        let mut map = |id: GeneratorId, arena: &mut GeneratorArena| -> Result<GeneratorId> {
            if conjugate[id.0] != u32::MAX {
                return Ok(GeneratorId(conjugate[id.0] as usize));
            }
            // x^(t^-1 s t): apply t^-1, then s, then t.
            let s = arena.get(id).images();
            for (x, image) in images.iter_mut().enumerate() {
                *image = t[s[t_inverse[x] as usize] as usize];
            }
            let (hash, existing) = arena.find_images(&images);
            let c = match existing {
                Some(c) => c,
                None => {
                    let inner = arena.recipes.len();
                    arena.recipes.push(SlpInstruction::Compose(
                        t_inverse_expression,
                        arena.expressions[id.0],
                    ));
                    let outer = arena.recipes.len();
                    arena
                        .recipes
                        .push(SlpInstruction::Compose(inner, t_expression));
                    arena.insert_new(Permutation::new(images.clone())?, hash, outer)
                }
            };
            conjugate[id.0] = edge_id(c);
            conjugate[arena.inverse(id).0] = edge_id(arena.inverse(c));
            Ok(c)
        };
        // The new tail is built aside and installed only once every level is
        // done: a resource limit inside this loop must leave the old (complete)
        // chain, not a mixture of conjugated and unconjugated levels, which
        // describes no stabilizer chain at all. New arena entries are harmless.
        let mut tail = Vec::with_capacity(self.levels.len() - position);
        for old in &self.levels[position..] {
            checkpoint()?;
            let arena = Arc::make_mut(&mut self.arena);
            let mut level = Level::new(n, t[old.base as usize]);
            level.generators = old
                .generators
                .iter()
                .map(|&id| map(id, arena))
                .collect::<Result<_>>()?;
            level.checked = old.checked.clone();
            level.orbit = old.orbit.iter().map(|&x| t[x as usize]).collect();
            level.tree_skips = old.tree_skips;
            level.index.fill(u32::MAX);
            level.parent.fill(u32::MAX);
            for &x in &old.orbit {
                let y = t[x as usize] as usize;
                level.index[y] = old.index[x as usize];
                level.parent[y] = t[old.parent[x as usize] as usize];
                let edge = old.edge[x as usize];
                if edge != u32::MAX {
                    level.edge[y] = edge_id(map(GeneratorId(edge as usize), arena)?);
                }
            }
            tail.push(Arc::new(level));
        }
        self.stats.level_allocations += tail.len() as u64;
        for (j, level) in (position..).zip(tail) {
            self.base[j] = level.base;
            self.levels[j] = level;
        }
        // The strong list must contain the new level generators: callers
        // that read it before `finish_storage` rebuilds it (the pointwise
        // stabilizer keeps the strong generators fixing its points) would
        // otherwise see only the old tail.
        let mut listed = vec![false; self.arena.permutations.len()];
        for id in &self.strong {
            listed[id.0] = true;
        }
        for level in &self.levels[position..] {
            for &id in &level.generators {
                // Either orientation already listed counts (an involution is
                // its own inverse).
                if !listed[id.0] && !listed[self.arena.inverse(id).0] {
                    listed[id.0] = true;
                    self.strong.push(id);
                }
            }
        }
        self.stats.conjugated_tails += 1;
        Ok(())
    }

    /// Rebuild the arena with the permutations the group references (inputs,
    /// original and strong generators, level generators and tree edges, with
    /// their inverses), when the arena holds more than twice as many.
    pub(super) fn compact_arena(&mut self) -> Result<()> {
        let mut referenced = vec![false; self.arena.permutations.len()];
        let mut mark = |id: GeneratorId, arena: &GeneratorArena| {
            referenced[id.0] = true;
            referenced[arena.inverse(id).0] = true;
        };
        for &id in self.inputs.iter().chain(&self.original).chain(&self.strong) {
            mark(id, &self.arena);
        }
        for level in &self.levels {
            for &id in &level.generators {
                mark(id, &self.arena);
            }
            for &x in &level.orbit {
                let edge = level.edge[x as usize];
                if edge != u32::MAX {
                    mark(GeneratorId(edge as usize), &self.arena);
                }
            }
        }
        let kept = referenced.iter().filter(|&&r| r).count();
        if self.arena.permutations.len() <= 2 * kept + 64 {
            return Ok(());
        }
        checkpoint()?;
        // An unshared arena gives up its recipes instead of copying them.
        let recipes = match Arc::get_mut(&mut self.arena) {
            Some(arena) => std::mem::take(&mut arena.recipes),
            None => self.arena.recipes.clone(),
        };
        let old = &self.arena;
        let mut arena = GeneratorArena {
            recipes,
            ..GeneratorArena::default()
        };
        let mut remap = vec![GeneratorId(usize::MAX); old.permutations.len()];
        for id in 0..old.permutations.len() {
            if !referenced[id] || remap[id].0 != usize::MAX {
                continue;
            }
            let p = old.permutations[id].clone();
            let (hash, existing) = arena.find_images(p.images());
            let new = existing.unwrap_or_else(|| arena.insert_new(p, hash, old.expressions[id]));
            remap[id] = new;
            remap[old.inverses[id].0] = arena.inverse(new);
        }
        let fix = |id: &mut GeneratorId| *id = remap[id.0];
        self.inputs.iter_mut().for_each(fix);
        self.original.iter_mut().for_each(fix);
        self.strong.iter_mut().for_each(fix);
        for level in &mut self.levels {
            let level = Arc::make_mut(level);
            level.generators.iter_mut().for_each(fix);
            for &x in &level.orbit {
                let edge = &mut level.edge[x as usize];
                if *edge != u32::MAX {
                    *edge = edge_id(remap[*edge as usize]);
                }
            }
        }
        self.arena = Arc::new(arena);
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
    /// Groups with long bases and nontrivial basic orbits at many levels, of
    /// degree at least `CONJUGATION_DEGREE` so that base changes conjugate.
    fn groups(state: &mut u64) -> Vec<PermutationGroup> {
        let wreath = |k: u32, m: u32| {
            let n = (k * m) as usize;
            let shift = Permutation::new((0..k * m).map(|x| (x + k) % (k * m)).collect()).unwrap();
            let block: Vec<u32> = (0..k).collect();
            PermutationGroup::new(n, vec![cycle(n, &[0, 1]), cycle(n, &block), shift]).unwrap()
        };
        let n = 64;
        let all: Vec<u32> = (0..n as u32).collect();
        vec![
            PermutationGroup::new(n, vec![cycle(n, &[0, 1]), cycle(n, &all)]).unwrap(),
            PermutationGroup::new(n, vec![cycle(n, &[0, 1, 2]), cycle(n, &all[1..])]).unwrap(),
            wreath(4, 16),
            wreath(8, 8),
            PermutationGroup::new(70, vec![random(70, state), random(70, state)]).unwrap(),
            // Intransitive: two giants on separate orbits.
            PermutationGroup::new(
                n,
                vec![
                    cycle(n, &[0, 1]),
                    cycle(n, &(0..40).collect::<Vec<_>>()),
                    cycle(n, &[40, 41, 42]),
                    cycle(n, &(41..64).collect::<Vec<_>>()),
                ],
            )
            .unwrap(),
        ]
    }

    #[test]
    fn conjugated_bases_describe_the_same_group() {
        let mut state = 21;
        let mut conjugations = 0;
        for group in groups(&mut state) {
            let n = group.degree();
            // Every case ends in `verify`, whose U_i audit is costly on
            // rebased incremental chains (no transversal caches) in debug
            // builds; release runs all repetitions.
            for _ in 0..if cfg!(debug_assertions) { 1 } else { 3 } {
                // A random prefix, extended one point at a time as a search
                // does, both in place and by `rebased`.
                let order: Vec<u32> = random(n, &mut state).images().to_vec();
                let depth = 1 + (state as usize >> 7) % (n - 1);
                let mut in_place = group.clone();
                for d in 1..=depth {
                    in_place.rebase(&order[..d]).unwrap();
                    assert!(in_place.base().starts_with(&order[..d]));
                }
                let fresh = group.rebased(&order[..depth]).unwrap();
                conjugations += in_place.stats().conjugated_tails + fresh.stats().conjugated_tails;
                for changed in [&in_place, &fresh] {
                    assert!(changed.base().starts_with(&order[..depth]));
                    assert_eq!(changed.order(), group.order());
                    changed.verify().unwrap();
                    for _ in 0..20 {
                        let p = random(n, &mut state);
                        assert_eq!(changed.contains(&p).unwrap(), group.contains(&p).unwrap());
                    }
                    for s in changed.strong_generators().take(16) {
                        assert!(group.contains(s).unwrap());
                        let slp = changed.factorize_in_input_generators(s).unwrap().unwrap();
                        assert_eq!(&changed.evaluate_input_slp(&slp).unwrap(), s);
                    }
                }
                let mut refreshed = in_place.clone();
                refreshed.refresh_transversal_caches().unwrap();
                refreshed.verify().unwrap();
            }
        }
        let expected = if cfg!(debug_assertions) { 10 } else { 30 };
        assert!(conjugations > expected, "{conjugations}");
    }

    #[test]
    fn pointwise_stabilizers_are_generated_by_their_generators() {
        // The stabilizer keeps the strong generators fixing its points; its
        // generating set must generate the whole stabilizer, not just have
        // the right orbit lengths.
        let mut state = 33;
        for group in groups(&mut state) {
            let n = group.degree();
            for _ in 0..2 {
                let order: Vec<u32> = random(n, &mut state).images().to_vec();
                for k in [1, 2, 5] {
                    let stabilizer = group.pointwise_stabilizer(&order[..k]).unwrap();
                    let generators: Vec<Permutation> = stabilizer.generators().cloned().collect();
                    for g in &generators {
                        assert!(order[..k].iter().all(|&x| g.images()[x as usize] == x));
                        assert!(group.contains(g).unwrap());
                    }
                    let generated = PermutationGroup::new(n, generators).unwrap();
                    assert_eq!(generated.order(), stabilizer.order(), "k = {k}");
                }
            }
        }
    }

    #[test]
    fn interrupted_conjugation_leaves_the_old_complete_chain() {
        // `rebase` promises a complete chain of the same group after a
        // resource error. Interrupt conjugations of Sym(n) at many points of
        // their tail loop and check membership of the group's own elements.
        use caylex_core::{ResourceLimits, ResourceScope};
        // Debug builds audit every giant certificate with `verify`, which is
        // far costlier than the rebase itself; a smaller degree suffices there.
        let n = if cfg!(debug_assertions) { 120 } else { 1000 };
        let all: Vec<u32> = (0..n as u32).collect();
        let inputs = vec![cycle(n, &[0, 1]), cycle(n, &all)];
        let group = PermutationGroup::new(n, inputs.clone()).unwrap();
        let order = group.order();
        let target = *group.base().last().unwrap();
        let mut state = 9;
        let samples: Vec<Permutation> = (0..4).map(|_| random(n, &mut state)).collect();
        // Time limits are the only interruption a test can inject; the sweep
        // stops at the first limit the rebase fits in (about 20 interruptions
        // on the development machine, so the old code failed reliably).
        for limit_ms in 1..=200u64 {
            let mut g = group.clone();
            let result = {
                let _scope = ResourceScope::enter(ResourceLimits {
                    time_limit_ms: Some(limit_ms),
                    memory_limit_bytes: None,
                })
                .unwrap();
                g.rebase(&[target])
            };
            match result {
                Ok(()) => break,
                Err(Error::TimeLimit { .. }) => {}
                Err(e) => panic!("{e}"),
            }
            assert_eq!(g.order(), order, "limit {limit_ms} ms");
            for p in inputs.iter().chain(&samples) {
                assert!(g.contains(p).unwrap(), "limit {limit_ms} ms");
            }
        }
    }

    #[test]
    fn deep_in_place_rebasing_keeps_the_arena_small() {
        let n = 120;
        let all: Vec<u32> = (0..n as u32).collect();
        let mut group = PermutationGroup::new(n, vec![cycle(n, &[0, 1]), cycle(n, &all)]).unwrap();
        let order: Vec<u32> = (0..n as u32).map(|i| (i * 7 + 3) % n as u32).collect();
        for d in 1..n - 1 {
            group.rebase(&order[..d]).unwrap();
        }
        assert!(group.stats().conjugated_tails > 50);
        // Conjugation adds the tail's generators each time; compaction keeps
        // the arena within a small multiple of what the chain references.
        let referenced: usize = group.strong_generators().count() + group.input_generators().len();
        assert!(
            group.arena.permutations.len() <= 4 * (2 * referenced + 64),
            "{}",
            group.arena.permutations.len()
        );
        group.verify().unwrap();
        assert_eq!(group.base(), &order[..n - 1]);
    }
}
