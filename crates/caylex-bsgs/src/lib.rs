//! Deterministic incremental Schreier–Sims, with exact closure and no sampling.
//!
//! Generator images live once in an arena (including inverse pairs). Each level
//! stores integer generator IDs and a Schreier tree, not a dense transversal.
use caylex_core::{Error, GroupOrder, Result, validate_degree};
use caylex_permutation::Permutation;
use std::collections::{HashMap, hash_map::DefaultHasher};
use std::hash::{Hash, Hasher};
use std::mem::size_of;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct GeneratorId(usize);

#[derive(Clone, Debug, Default)]
struct GeneratorArena {
    permutations: Vec<Permutation>,
    inverses: Vec<GeneratorId>,
    // Hash collisions are resolved by comparing images, never by trusting hashes.
    buckets: HashMap<u64, Vec<GeneratorId>>,
}

impl GeneratorArena {
    fn get(&self, id: GeneratorId) -> &Permutation {
        &self.permutations[id.0]
    }
    fn inverse(&self, id: GeneratorId) -> GeneratorId {
        self.inverses[id.0]
    }
    fn hash(p: &Permutation) -> u64 {
        let mut h = DefaultHasher::new();
        p.hash(&mut h);
        h.finish()
    }
    fn find(&self, p: &Permutation, hash: u64) -> Option<GeneratorId> {
        self.buckets
            .get(&hash)?
            .iter()
            .copied()
            .find(|&id| self.get(id) == p)
    }
    fn insert(&mut self, p: Permutation) -> GeneratorId {
        let hash = Self::hash(&p);
        if let Some(id) = self.find(&p, hash) {
            return id;
        }
        let inv = p.inverse();
        let involution = p == inv;
        let id = GeneratorId(self.permutations.len());
        self.permutations.push(p);
        self.buckets.entry(hash).or_default().push(id);
        if involution {
            self.inverses.push(id);
        } else {
            let inv_id = GeneratorId(self.permutations.len());
            self.buckets
                .entry(Self::hash(&inv))
                .or_default()
                .push(inv_id);
            self.permutations.push(inv);
            self.inverses.push(inv_id);
            self.inverses.push(id);
        }
        id
    }
}

#[derive(Clone, Debug)]
struct Level {
    base: u32,
    generators: Vec<GeneratorId>,
    orbit: Vec<u32>,
    parent: Vec<u32>,
    edge: Vec<GeneratorId>,
}

impl Level {
    fn new(degree: usize, base: u32, generators: Vec<GeneratorId>, arena: &GeneratorArena) -> Self {
        let mut result = Self {
            base,
            generators,
            orbit: vec![base],
            parent: vec![u32::MAX; degree],
            edge: vec![GeneratorId(usize::MAX); degree],
        };
        result.parent[base as usize] = base;
        let mut head = 0;
        while head < result.orbit.len() {
            let point = result.orbit[head];
            for &id in &result.generators {
                let image = arena.get(id).images()[point as usize];
                if result.parent[image as usize] == u32::MAX {
                    result.parent[image as usize] = point;
                    result.edge[image as usize] = id;
                    result.orbit.push(image);
                }
            }
            head += 1;
        }
        result
    }
    fn contains(&self, point: u32) -> bool {
        self.parent[point as usize] != u32::MAX
    }

    fn transversal(&self, mut point: u32, arena: &GeneratorArena) -> Vec<u32> {
        let mut path = Vec::new();
        while point != self.base {
            path.push(self.edge[point as usize]);
            point = self.parent[point as usize];
        }
        let mut images: Vec<u32> = (0..self.parent.len() as u32).collect();
        for &id in path.iter().rev() {
            multiply_images(&mut images, arena.get(id));
        }
        images
    }

    fn strip_transversal(&self, images: &mut [u32], mut point: u32, arena: &GeneratorArena) {
        while point != self.base {
            let id = self.edge[point as usize];
            multiply_images(images, arena.get(arena.inverse(id)));
            point = self.parent[point as usize];
        }
    }
}

fn multiply_images(images: &mut [u32], rhs: &Permutation) {
    for x in images {
        *x = rhs.images()[*x as usize];
    }
}
fn is_identity(images: &[u32]) -> bool {
    images.iter().enumerate().all(|(i, &x)| i == x as usize)
}
fn fixes(p: &Permutation, points: &[u32]) -> bool {
    points.iter().all(|&x| p.images()[x as usize] == x)
}

/// Return the first failed level; `images` is always the exact sift residue.
fn sift(images: &mut [u32], levels: &[Level], arena: &GeneratorArena, start: usize) -> usize {
    for (i, level) in levels.iter().enumerate().skip(start) {
        let image = images[level.base as usize];
        if !level.contains(image) {
            return i;
        }
        level.strip_transversal(images, image, arena);
    }
    levels.len()
}

/// Memory budget for temporary forward/inverse transversals at ONE level.
/// Set this to zero to retain only tree-word reconstruction. Persistent chains
/// always retain Schreier trees, irrespective of this construction-time budget.
#[derive(Clone, Copy, Debug)]
pub struct BuildOptions {
    pub transversal_cache_bytes: usize,
}

impl Default for BuildOptions {
    fn default() -> Self {
        Self {
            transversal_cache_bytes: 8 * 1024 * 1024,
        }
    }
}

struct TransversalCache {
    forward: Vec<u32>,
    inverse: Vec<u32>,
    index: Vec<usize>,
    degree: usize,
}

impl TransversalCache {
    fn new(level: &Level, arena: &GeneratorArena, budget: usize) -> Option<Self> {
        let degree = level.parent.len();
        let entries = degree.checked_mul(level.orbit.len())?;
        let bytes = entries
            .checked_mul(2 * size_of::<u32>())?
            .checked_add(degree.checked_mul(size_of::<usize>())?)?;
        if bytes > budget {
            return None;
        }
        let mut result = Self {
            forward: vec![0; entries],
            inverse: vec![0; entries],
            index: vec![usize::MAX; degree],
            degree,
        };
        // BFS parents precede their children. Build each transversal by one
        // array pass, rather than walking the entire tree path for each point.
        for (i, &point) in level.orbit.iter().enumerate() {
            result.index[point as usize] = i;
            let row = i * degree;
            if point == level.base {
                for x in 0..degree {
                    result.forward[row + x] = x as u32;
                    result.inverse[row + x] = x as u32;
                }
            } else {
                let parent_row = result.index[level.parent[point as usize] as usize] * degree;
                let generator = arena.get(level.edge[point as usize]).images();
                for x in 0..degree {
                    let image = generator[result.forward[parent_row + x] as usize];
                    result.forward[row + x] = image;
                    result.inverse[row + image as usize] = x as u32;
                }
            }
        }
        Some(result)
    }
    fn bytes(&self) -> usize {
        (self.forward.len() + self.inverse.len()) * size_of::<u32>()
            + self.index.len() * size_of::<usize>()
    }
    fn schreier_into(
        &self,
        point: u32,
        generator: &Permutation,
        image: u32,
        residue: &mut Vec<u32>,
    ) {
        let from = self.index[point as usize] * self.degree;
        let to = self.index[image as usize] * self.degree;
        residue.clear();
        residue.extend(
            self.forward[from..from + self.degree]
                .iter()
                .map(|&x| self.inverse[to + generator.images()[x as usize] as usize]),
        );
    }
}

#[derive(Clone, Debug, Default)]
pub struct BuildStats {
    pub schreier_candidates: u64,
    pub tree_edges_skipped: u64,
    pub inserted_residues: u64,
    pub chain_rebuilds: u64,
    pub peak_transversal_cache_bytes: usize,
}

#[derive(Clone, Debug, Default)]
pub struct MembershipWorkspace {
    images: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct VerificationReport {
    pub levels: usize,
    pub schreier_relations: u64,
    pub order: GroupOrder,
}

/// An immutable, complete BSGS. Clones and prefix stabilizers share the arena.
#[derive(Clone, Debug)]
pub struct PermutationGroup {
    degree: usize,
    arena: Arc<GeneratorArena>,
    original: Vec<GeneratorId>,
    strong: Vec<GeneratorId>,
    base: Vec<u32>,
    levels: Vec<Level>,
    stats: BuildStats,
    options: BuildOptions,
}

impl PermutationGroup {
    pub fn new(degree: usize, generators: Vec<Permutation>) -> Result<Self> {
        Self::with_base(degree, generators, &[])
    }

    /// A preferred prefix is useful for a stabilizer. Missing base points are
    /// chosen deterministically as the first point moved by a surviving residue.
    pub fn with_base(degree: usize, generators: Vec<Permutation>, prefix: &[u32]) -> Result<Self> {
        Self::with_base_and_options(degree, generators, prefix, BuildOptions::default())
    }

    pub fn with_base_and_options(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        options: BuildOptions,
    ) -> Result<Self> {
        validate_degree(degree)?;
        let mut used = vec![false; degree];
        for &point in prefix {
            if point as usize >= degree {
                return Err(Error::PointOutOfRange { point, degree });
            }
            if std::mem::replace(&mut used[point as usize], true) {
                return Err(Error::DuplicateBasePoint(point));
            }
        }
        let mut arena = GeneratorArena::default();
        let mut original = Vec::new();
        let mut strong = Vec::new();
        for p in generators {
            if p.degree() != degree {
                return Err(Error::DegreeMismatch {
                    expected: degree,
                    actual: p.degree(),
                });
            }
            if p.is_identity() {
                continue;
            }
            let id = arena.insert(p);
            if !original.contains(&id) {
                original.push(id);
            }
            for next in [id, arena.inverse(id)] {
                if !strong.contains(&next) {
                    strong.push(next);
                }
            }
        }
        let mut base = prefix.to_vec();
        let mut stats = BuildStats::default();
        let levels = loop {
            for &id in &strong {
                let p = arena.get(id);
                if fixes(p, &base) {
                    base.push(p.first_moved_point().expect("nonidentity generator"));
                }
            }
            let levels: Vec<Level> = base
                .iter()
                .enumerate()
                .map(|(i, &point)| {
                    let ids = strong
                        .iter()
                        .copied()
                        .filter(|&id| fixes(arena.get(id), &base[..i]))
                        .collect();
                    Level::new(degree, point, ids, &arena)
                })
                .collect();
            stats.chain_rebuilds += 1;
            // Insert only a sifted nontrivial residue, rather than accumulating
            // the exponentially redundant list of all Schreier generators.
            let mut new_residue = None;
            'closure: for (i, level) in levels.iter().enumerate().rev() {
                if level.generators.is_empty() {
                    continue;
                }
                // Both directions of every tree edge are trivial. When only a
                // few other relations remain (notably cyclic groups), lazy
                // reconstruction costs less than filling the dense cache.
                let remaining = level
                    .orbit
                    .len()
                    .saturating_mul(level.generators.len())
                    .saturating_sub(2 * (level.orbit.len() - 1));
                let cache = if remaining > level.orbit.len() / 4 {
                    TransversalCache::new(level, &arena, options.transversal_cache_bytes)
                } else {
                    None
                };
                if let Some(cache) = &cache {
                    stats.peak_transversal_cache_bytes =
                        stats.peak_transversal_cache_bytes.max(cache.bytes());
                }
                let mut residue = Vec::with_capacity(degree);
                for &point in &level.orbit {
                    let mut transversal = None;
                    for &id in &level.generators {
                        let image = arena.get(id).images()[point as usize];
                        let tree_edge = image != level.base
                            && level.parent[image as usize] == point
                            && level.edge[image as usize] == id;
                        let inverse_tree_edge = point != level.base
                            && level.parent[point as usize] == image
                            && arena.inverse(level.edge[point as usize]) == id;
                        if tree_edge || inverse_tree_edge {
                            stats.tree_edges_skipped += 1;
                            continue;
                        }
                        stats.schreier_candidates += 1;
                        if let Some(cache) = &cache {
                            cache.schreier_into(point, arena.get(id), image, &mut residue);
                        } else {
                            let word =
                                transversal.get_or_insert_with(|| level.transversal(point, &arena));
                            residue.clear();
                            residue.extend_from_slice(word);
                            multiply_images(&mut residue, arena.get(id));
                            level.strip_transversal(&mut residue, image, &arena);
                        }
                        if is_identity(&residue) {
                            continue;
                        }
                        sift(&mut residue, &levels, &arena, i + 1);
                        if !is_identity(&residue) {
                            new_residue = Some(Permutation::new(residue)?);
                            break 'closure;
                        }
                    }
                }
            }
            let Some(residue) = new_residue else {
                break levels;
            };
            let id = arena.insert(residue);
            if strong.contains(&id) {
                return Err(Error::Verification(
                    "closure failed to make progress".into(),
                ));
            }
            for next in [id, arena.inverse(id)] {
                if !strong.contains(&next) {
                    strong.push(next);
                }
            }
            stats.inserted_residues += 1;
        };
        Ok(Self {
            degree,
            arena: Arc::new(arena),
            original,
            strong,
            base,
            levels,
            stats,
            options,
        })
    }

    pub fn degree(&self) -> usize {
        self.degree
    }
    pub fn base(&self) -> &[u32] {
        &self.base
    }
    pub fn stats(&self) -> &BuildStats {
        &self.stats
    }
    pub fn generators(&self) -> impl Iterator<Item = &Permutation> {
        self.original.iter().map(|&id| self.arena.get(id))
    }
    pub fn strong_generators(&self) -> impl Iterator<Item = &Permutation> {
        self.strong.iter().map(|&id| self.arena.get(id))
    }
    pub fn orbit_sizes(&self) -> impl Iterator<Item = usize> + '_ {
        self.levels.iter().map(|level| level.orbit.len())
    }

    pub fn order(&self) -> GroupOrder {
        let mut order = GroupOrder::one();
        for level in &self.levels {
            order.multiply(level.orbit.len() as u32);
        }
        order
    }

    pub fn contains(&self, p: &Permutation) -> Result<bool> {
        self.contains_with_workspace(p, &mut MembershipWorkspace::default())
    }

    /// Repeated membership queries reuse a single dense residue allocation.
    pub fn contains_with_workspace(
        &self,
        p: &Permutation,
        workspace: &mut MembershipWorkspace,
    ) -> Result<bool> {
        if p.degree() != self.degree {
            return Err(Error::DegreeMismatch {
                expected: self.degree,
                actual: p.degree(),
            });
        }
        workspace.images.clear();
        workspace.images.extend_from_slice(p.images());
        let end = sift(&mut workspace.images, &self.levels, &self.arena, 0);
        Ok(end == self.levels.len() && is_identity(&workspace.images))
    }

    pub fn orbit(&self, point: u32) -> Result<Vec<u32>> {
        if point as usize >= self.degree {
            return Err(Error::PointOutOfRange {
                point,
                degree: self.degree,
            });
        }
        Ok(Level::new(self.degree, point, self.original.clone(), &self.arena).orbit)
    }

    pub fn point_stabilizer(&self, point: u32) -> Result<Self> {
        self.pointwise_stabilizer(&[point])
    }

    pub fn pointwise_stabilizer(&self, points: &[u32]) -> Result<Self> {
        if points.is_empty() {
            return Ok(self.clone());
        }
        let mut rebased = if self.base.starts_with(points) {
            self.clone()
        } else {
            Self::with_base_and_options(
                self.degree,
                self.generators().cloned().collect(),
                points,
                self.options,
            )?
        };
        rebased
            .strong
            .retain(|&id| fixes(rebased.arena.get(id), points));
        rebased.original = rebased.strong.clone();
        rebased.base.drain(..points.len());
        rebased.levels.drain(..points.len());
        Ok(rebased)
    }

    /// Recompute every orbit and check every Schreier relation by exact sifting.
    /// This audits a privately constructed chain, not an untrusted certificate.
    pub fn verify(&self) -> Result<VerificationReport> {
        let mut relations = 0;
        for (i, level) in self.levels.iter().enumerate() {
            if level.base != self.base[i] {
                return Err(Error::Verification("base mismatch".into()));
            }
            let expected: Vec<_> = self
                .strong
                .iter()
                .copied()
                .filter(|&id| fixes(self.arena.get(id), &self.base[..i]))
                .collect();
            if expected != level.generators {
                return Err(Error::Verification("level generator mismatch".into()));
            }
            let rebuilt = Level::new(self.degree, level.base, expected, &self.arena);
            if rebuilt.orbit != level.orbit
                || rebuilt.parent != level.parent
                || rebuilt.edge != level.edge
            {
                return Err(Error::Verification("Schreier tree mismatch".into()));
            }
            for &point in &level.orbit {
                let transversal = level.transversal(point, &self.arena);
                for &id in &level.generators {
                    let mut residue = transversal.clone();
                    let image = self.arena.get(id).images()[point as usize];
                    multiply_images(&mut residue, self.arena.get(id));
                    level.strip_transversal(&mut residue, image, &self.arena);
                    let end = sift(&mut residue, &self.levels, &self.arena, i + 1);
                    if end != self.levels.len() || !is_identity(&residue) {
                        return Err(Error::Verification(format!(
                            "nontrivial Schreier residue at level {i}"
                        )));
                    }
                    relations += 1;
                }
            }
        }
        for p in self.generators() {
            if !self.contains(p)? {
                return Err(Error::Verification("input generator rejected".into()));
            }
        }
        for &id in &self.strong {
            if fixes(self.arena.get(id), &self.base) {
                return Err(Error::Verification("nontrivial final stabilizer".into()));
            }
        }
        Ok(VerificationReport {
            levels: self.levels.len(),
            schreier_relations: relations,
            order: self.order(),
        })
    }

    /// Bytes in the main backing arrays. Excludes allocator/hash-table overhead,
    /// stack, temporaries and Arc sharing; this is NOT peak process memory.
    pub fn storage_bytes_lower_bound(&self) -> usize {
        let arena = &self.arena;
        arena.permutations.len() * self.degree * size_of::<u32>()
            + arena.inverses.len() * size_of::<GeneratorId>()
            + (self.original.len() + self.strong.len()) * size_of::<GeneratorId>()
            + self.base.len() * size_of::<u32>()
            + self
                .levels
                .iter()
                .map(|l| {
                    l.orbit.len() * size_of::<u32>()
                        + l.parent.len() * size_of::<u32>()
                        + l.edge.len() * size_of::<GeneratorId>()
                        + l.generators.len() * size_of::<GeneratorId>()
                })
                .sum::<usize>()
    }
}
