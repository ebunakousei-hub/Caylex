//! Incremental deterministic Schreier–Sims. Trees and checked relations survive
//! insertion; inverse edges are used for BFS, not duplicated in the SGS.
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
    buckets: HashMap<u64, Vec<GeneratorId>>,
}
impl GeneratorArena {
    fn get(&self, id: GeneratorId) -> &Permutation {
        &self.permutations[id.0]
    }
    fn inverse(&self, id: GeneratorId) -> GeneratorId {
        self.inverses[id.0]
    }
    fn insert(&mut self, p: Permutation) -> GeneratorId {
        let mut h = DefaultHasher::new();
        p.hash(&mut h);
        let hash = h.finish();
        if let Some(id) = self
            .buckets
            .get(&hash)
            .and_then(|ids| ids.iter().copied().find(|&id| self.get(id) == &p))
        {
            return id;
        }
        let inverse = p.inverse();
        let same = p == inverse;
        let id = GeneratorId(self.permutations.len());
        self.permutations.push(p);
        self.buckets.entry(hash).or_default().push(id);
        if same {
            self.inverses.push(id);
        } else {
            let inv = GeneratorId(self.permutations.len());
            let mut h = DefaultHasher::new();
            inverse.hash(&mut h);
            self.buckets.entry(h.finish()).or_default().push(inv);
            self.permutations.push(inverse);
            self.inverses.push(inv);
            self.inverses.push(id);
        }
        id
    }
}

#[derive(Clone, Debug, Default)]
struct Transversals {
    forward: Vec<u32>,
    inverse: Vec<u32>,
}
impl Transversals {
    fn bytes(&self) -> usize {
        (self.forward.len() + self.inverse.len()) * size_of::<u32>()
    }
}

#[derive(Clone, Debug)]
struct Level {
    base: u32,
    // One orientation per selected generator; inverse IDs are only tree edges.
    generators: Vec<GeneratorId>,
    checked: Vec<usize>,
    orbit: Vec<u32>,
    index: Vec<usize>,
    parent: Vec<u32>,
    edge: Vec<GeneratorId>,
    cache: Transversals,
}
impl Level {
    fn new(degree: usize, base: u32) -> Self {
        let mut parent = vec![u32::MAX; degree];
        parent[base as usize] = base;
        let mut index = vec![usize::MAX; degree];
        index[base as usize] = 0;
        Self {
            base,
            generators: vec![],
            checked: vec![],
            orbit: vec![base],
            index,
            parent,
            edge: vec![GeneratorId(usize::MAX); degree],
            cache: Transversals::default(),
        }
    }
    fn discover(&mut self, point: u32, id: GeneratorId, arena: &GeneratorArena) {
        let image = arena.get(id).images()[point as usize];
        if self.parent[image as usize] == u32::MAX {
            self.parent[image as usize] = point;
            self.edge[image as usize] = id;
            self.index[image as usize] = self.orbit.len();
            self.orbit.push(image);
        }
    }
    fn add_generator(&mut self, id: GeneratorId, arena: &GeneratorArena) -> bool {
        if self.generators.contains(&id) || self.generators.contains(&arena.inverse(id)) {
            return false;
        }
        let old_len = self.orbit.len();
        self.generators.push(id);
        self.checked.push(0);
        // Old points need only the newly added edges. Old representatives remain
        // unchanged, which is essential for keeping already checked relations.
        for i in 0..old_len {
            let point = self.orbit[i];
            self.discover(point, id, arena);
            self.discover(point, arena.inverse(id), arena);
        }
        let mut head = old_len;
        while head < self.orbit.len() {
            let point = self.orbit[head];
            for j in 0..self.generators.len() {
                let id = self.generators[j];
                self.discover(point, id, arena);
                self.discover(point, arena.inverse(id), arena);
            }
            head += 1;
        }
        true
    }
    fn contains(&self, point: u32) -> bool {
        self.parent[point as usize] != u32::MAX
    }
    fn grow_cache(&mut self, arena: &GeneratorArena, budget: usize) {
        let n = self.parent.len();
        let row_bytes = n.saturating_mul(2 * size_of::<u32>());
        if row_bytes == 0 {
            return;
        }
        let rows = self.orbit.len().min(budget / row_bytes);
        let old_rows = self.cache.forward.len() / n;
        if rows <= old_rows {
            return;
        }
        let additional = (rows - old_rows) * n;
        self.cache.forward.reserve_exact(additional);
        self.cache.inverse.reserve_exact(additional);
        self.cache.forward.resize(rows * n, 0);
        self.cache.inverse.resize(rows * n, 0);
        for i in old_rows..rows {
            let point = self.orbit[i];
            let row = i * n;
            if point == self.base {
                for x in 0..n {
                    self.cache.forward[row + x] = x as u32;
                    self.cache.inverse[row + x] = x as u32;
                }
            } else {
                let parent_row = self.index[self.parent[point as usize] as usize] * n;
                let generator = arena.get(self.edge[point as usize]).images();
                for x in 0..n {
                    let image = generator[self.cache.forward[parent_row + x] as usize];
                    self.cache.forward[row + x] = image;
                    self.cache.inverse[row + image as usize] = x as u32;
                }
            }
        }
    }
    fn transversal(
        &self,
        mut point: u32,
        arena: &GeneratorArena,
        out: &mut Vec<u32>,
        path: &mut Vec<GeneratorId>,
    ) {
        let n = self.parent.len();
        let row = self.index[point as usize] * n;
        out.clear();
        if row + n <= self.cache.forward.len() {
            out.extend_from_slice(&self.cache.forward[row..row + n]);
            return;
        }
        out.extend(0..n as u32);
        path.clear();
        while point != self.base {
            path.push(self.edge[point as usize]);
            point = self.parent[point as usize];
        }
        for &id in path.iter().rev() {
            multiply_images(out, arena.get(id));
        }
    }
    fn strip(&self, images: &mut [u32], mut point: u32, arena: &GeneratorArena) {
        if point == self.base {
            return;
        }
        let n = self.parent.len();
        let row = self.index[point as usize] * n;
        if row + n <= self.cache.inverse.len() {
            let inverse = &self.cache.inverse[row..row + n];
            for x in images {
                *x = inverse[*x as usize];
            }
        } else {
            while point != self.base {
                let id = self.edge[point as usize];
                multiply_images(images, arena.get(arena.inverse(id)));
                point = self.parent[point as usize];
            }
        }
    }
    fn pending(&mut self) -> Option<(u32, GeneratorId)> {
        for j in 0..self.generators.len() {
            if self.checked[j] < self.orbit.len() {
                let point = self.orbit[self.checked[j]];
                self.checked[j] += 1;
                return Some((point, self.generators[j]));
            }
        }
        None
    }
    fn tree_relation(
        &self,
        point: u32,
        id: GeneratorId,
        image: u32,
        arena: &GeneratorArena,
    ) -> bool {
        (image != self.base
            && self.parent[image as usize] == point
            && self.edge[image as usize] == id)
            || (point != self.base
                && self.parent[point as usize] == image
                && arena.inverse(self.edge[point as usize]) == id)
    }
}
fn multiply_images(images: &mut [u32], p: &Permutation) {
    for x in images {
        *x = p.images()[*x as usize];
    }
}
fn is_identity(images: &[u32]) -> bool {
    images.iter().enumerate().all(|(i, &x)| i == x as usize)
}
fn fixes(p: &Permutation, points: &[u32]) -> bool {
    points.iter().all(|&x| p.images()[x as usize] == x)
}
fn sift(images: &mut [u32], levels: &[Arc<Level>], arena: &GeneratorArena, start: usize) -> usize {
    for (i, level) in levels.iter().enumerate().skip(start) {
        let image = images[level.base as usize];
        if !level.contains(image) {
            return i;
        }
        level.strip(images, image, arena);
    }
    levels.len()
}

/// Total budget for retained forward/inverse transversals across ALL levels.
/// These tables accelerate construction and later membership. Zero uses trees.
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
#[derive(Clone, Debug, Default)]
pub struct BuildStats {
    pub schreier_candidates: u64,
    pub tree_edges_skipped: u64,
    pub inserted_residues: u64,
    /// Initial chain creation only; residues never rebuild a chain.
    pub chain_rebuilds: u64,
    pub level_allocations: u64,
    pub orbit_extensions: u64,
    pub peak_transversal_cache_bytes: usize,
    pub known_order_early_exits: u64,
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

/// Complete chains share immutable arenas AND levels when cloned or taking a
/// prefix stabilizer. Incremental insertion copies only shared, affected levels.
#[derive(Clone, Debug)]
pub struct PermutationGroup {
    degree: usize,
    arena: Arc<GeneratorArena>,
    original: Vec<GeneratorId>,
    strong: Vec<GeneratorId>,
    base: Vec<u32>,
    levels: Vec<Arc<Level>>,
    stats: BuildStats,
    options: BuildOptions,
}
impl PermutationGroup {
    pub fn new(degree: usize, generators: Vec<Permutation>) -> Result<Self> {
        Self::with_base(degree, generators, &[])
    }
    pub fn with_base(degree: usize, generators: Vec<Permutation>, prefix: &[u32]) -> Result<Self> {
        Self::with_base_and_options(degree, generators, prefix, BuildOptions::default())
    }
    fn empty(
        degree: usize,
        prefix: &[u32],
        options: BuildOptions,
        arena: Arc<GeneratorArena>,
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
        let levels = prefix
            .iter()
            .map(|&p| Arc::new(Level::new(degree, p)))
            .collect();
        Ok(Self {
            degree,
            arena,
            original: vec![],
            strong: vec![],
            base: prefix.to_vec(),
            levels,
            stats: BuildStats {
                chain_rebuilds: 1,
                level_allocations: prefix.len() as u64,
                ..BuildStats::default()
            },
            options,
        })
    }
    pub fn with_base_and_options(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        options: BuildOptions,
    ) -> Result<Self> {
        let mut group = Self::empty(degree, prefix, options, Arc::new(GeneratorArena::default()))?;
        for p in generators {
            group.validate_permutation(&p)?;
            if p.is_identity() {
                continue;
            }
            let id = Arc::make_mut(&mut group.arena).insert(p);
            if !group.original.contains(&id) {
                group.original.push(id);
            }
            group.seed(id)?;
        }
        group.close(None)?;
        Ok(group)
    }
    fn validate_permutation(&self, p: &Permutation) -> Result<()> {
        if p.degree() != self.degree {
            return Err(Error::DegreeMismatch {
                expected: self.degree,
                actual: p.degree(),
            });
        }
        Ok(())
    }
    fn seed(&mut self, id: GeneratorId) -> Result<bool> {
        let mut residue = self.arena.get(id).images().to_vec();
        let depth = sift(&mut residue, &self.levels, &self.arena, 0);
        if is_identity(&residue) {
            return Ok(false);
        }
        self.insert_residue(residue, 0, depth)?;
        Ok(true)
    }
    fn insert_residue(&mut self, residue: Vec<u32>, first: usize, depth: usize) -> Result<()> {
        if depth == self.levels.len() {
            let point = residue
                .iter()
                .enumerate()
                .find(|&(i, &x)| i != x as usize)
                .unwrap()
                .0 as u32;
            self.base.push(point);
            self.levels.push(Arc::new(Level::new(self.degree, point)));
            self.stats.level_allocations += 1;
        }
        let id = Arc::make_mut(&mut self.arena).insert(Permutation::new(residue)?);
        if !self.strong.contains(&id) && !self.strong.contains(&self.arena.inverse(id)) {
            self.strong.push(id);
        }
        // A Schreier residue from level i is already in that level's subgroup.
        // Add it only to i+1..=depth, preserving subgroup nesting without piling
        // all deeper generators into every ancestor (in particular the root).
        for i in first..=depth {
            if Arc::make_mut(&mut self.levels[i]).add_generator(id, &self.arena) {
                self.stats.orbit_extensions += 1;
            }
        }
        self.refresh_caches();
        self.stats.inserted_residues += 1;
        Ok(())
    }
    fn refresh_caches(&mut self) {
        let mut used: usize = self.levels.iter().map(|l| l.cache.bytes()).sum();
        for level in &mut self.levels {
            let previous = level.cache.bytes();
            let budget = self
                .options
                .transversal_cache_bytes
                .saturating_sub(used - previous);
            let n = self.degree;
            let desired = level.orbit.len().min(if n == 0 {
                0
            } else {
                budget / (n * 2 * size_of::<u32>())
            });
            if desired * n > level.cache.forward.len() {
                Arc::make_mut(level).grow_cache(&self.arena, budget);
                used = used - previous + level.cache.bytes();
            }
        }
        self.stats.peak_transversal_cache_bytes = self.stats.peak_transversal_cache_bytes.max(used);
    }
    fn close(&mut self, known_order: Option<&GroupOrder>) -> Result<()> {
        let mut transversal = Vec::with_capacity(self.degree);
        let mut path = Vec::new();
        let mut residue = Vec::with_capacity(self.degree);
        loop {
            if known_order.is_some_and(|order| &self.order() == order) {
                self.stats.known_order_early_exits += 1;
                return Ok(());
            }
            let pending_level = (0..self.levels.len()).rev().find(|&i| {
                self.levels[i]
                    .checked
                    .iter()
                    .any(|&count| count < self.levels[i].orbit.len())
            });
            let pending =
                pending_level.map(|i| (i, Arc::make_mut(&mut self.levels[i]).pending().unwrap()));
            let Some((i, (point, id))) = pending else {
                return Ok(());
            };
            let level = &self.levels[i];
            let image = self.arena.get(id).images()[point as usize];
            if level.tree_relation(point, id, image, &self.arena) {
                self.stats.tree_edges_skipped += 1;
                continue;
            }
            self.stats.schreier_candidates += 1;
            level.transversal(point, &self.arena, &mut transversal, &mut path);
            residue.clear();
            residue.extend_from_slice(&transversal);
            multiply_images(&mut residue, self.arena.get(id));
            level.strip(&mut residue, image, &self.arena);
            if is_identity(&residue) {
                continue;
            }
            let depth = sift(&mut residue, &self.levels, &self.arena, i + 1);
            if !is_identity(&residue) {
                self.insert_residue(std::mem::take(&mut residue), i + 1, depth)?;
            }
        }
    }
    /// Adjoin one generator to an existing complete chain, without reconstructing
    /// its old trees or rechecking old Schreier pairs. Returns whether it grew.
    pub fn adjoin_generator(&mut self, p: Permutation) -> Result<bool> {
        self.validate_permutation(&p)?;
        if p.is_identity() {
            return Ok(false);
        }
        let id = Arc::make_mut(&mut self.arena).insert(p);
        if !self.original.contains(&id) {
            self.original.push(id);
        }
        let grew = self.seed(id)?;
        if grew {
            self.close(None)?;
        }
        Ok(grew)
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
    pub fn level_generator_counts(&self) -> impl Iterator<Item = usize> + '_ {
        self.levels.iter().map(|l| l.generators.len())
    }
    pub fn orbit_sizes(&self) -> impl Iterator<Item = usize> + '_ {
        self.levels.iter().map(|l| l.orbit.len())
    }
    pub fn order(&self) -> GroupOrder {
        let mut n = GroupOrder::one();
        for l in &self.levels {
            n.multiply(l.orbit.len() as u32);
        }
        n
    }
    pub fn contains(&self, p: &Permutation) -> Result<bool> {
        self.contains_with_workspace(p, &mut MembershipWorkspace::default())
    }
    pub fn contains_with_workspace(
        &self,
        p: &Permutation,
        workspace: &mut MembershipWorkspace,
    ) -> Result<bool> {
        self.validate_permutation(p)?;
        workspace.images.clear();
        workspace.images.extend_from_slice(p.images());
        let depth = sift(&mut workspace.images, &self.levels, &self.arena, 0);
        Ok(depth == self.levels.len() && is_identity(&workspace.images))
    }
    pub fn orbit(&self, point: u32) -> Result<Vec<u32>> {
        if point as usize >= self.degree {
            return Err(Error::PointOutOfRange {
                point,
                degree: self.degree,
            });
        }
        let mut level = Level::new(self.degree, point);
        for &id in &self.original {
            level.add_generator(id, &self.arena);
        }
        Ok(level.orbit)
    }
    /// Sift the existing SGS against a preferred base; known exact order permits
    /// early completion. This is not an adjacent-base-swap implementation.
    pub fn rebased(&self, prefix: &[u32]) -> Result<Self> {
        if self.base.starts_with(prefix) {
            return Ok(self.clone());
        }
        let mut group = Self::empty(self.degree, prefix, self.options, self.arena.clone())?;
        let order = self.order();
        for &id in &self.strong {
            group.original.push(id);
            group.seed(id)?;
            if group.order() == order {
                break;
            }
        }
        group.close(Some(&order))?;
        if group.order() != order {
            return Err(Error::Verification("rebase changed known order".into()));
        }
        Ok(group)
    }
    pub fn point_stabilizer(&self, point: u32) -> Result<Self> {
        self.pointwise_stabilizer(&[point])
    }
    pub fn pointwise_stabilizer(&self, points: &[u32]) -> Result<Self> {
        if points.is_empty() {
            return Ok(self.clone());
        }
        let mut g = self.rebased(points)?;
        g.strong.retain(|&id| fixes(g.arena.get(id), points));
        g.original = g.strong.clone();
        g.base.drain(..points.len());
        g.levels.drain(..points.len());
        Ok(g)
    }
    pub fn verify(&self) -> Result<VerificationReport> {
        let mut relations = 0;
        let mut transversal = Vec::new();
        let mut path = Vec::new();
        for (i, l) in self.levels.iter().enumerate() {
            if l.base != self.base[i] {
                return Err(Error::Verification("base mismatch".into()));
            }
            let mut rebuilt = Level::new(self.degree, l.base);
            for &id in &l.generators {
                if !fixes(self.arena.get(id), &self.base[..i]) {
                    return Err(Error::Verification(
                        "generator moves an earlier base point".into(),
                    ));
                }
                rebuilt.add_generator(id, &self.arena);
            }
            // Incremental tree paths need not equal a fresh BFS's paths. Audit
            // every edge and orbit instead of assuming identical representatives.
            if (0..self.degree).any(|p| rebuilt.contains(p as u32) != l.contains(p as u32)) {
                return Err(Error::Verification("orbit mismatch".into()));
            }
            for &point in &l.orbit {
                if point != l.base {
                    let parent = l.parent[point as usize];
                    if l.index[parent as usize] >= l.index[point as usize]
                        || self.arena.get(l.edge[point as usize]).images()[parent as usize] != point
                    {
                        return Err(Error::Verification("invalid Schreier tree edge".into()));
                    }
                }
                l.transversal(point, &self.arena, &mut transversal, &mut path);
                if transversal[l.base as usize] != point {
                    return Err(Error::Verification("invalid transversal".into()));
                }
                let mut identity = transversal.clone();
                l.strip(&mut identity, point, &self.arena);
                if !is_identity(&identity) {
                    return Err(Error::Verification("inverse cache mismatch".into()));
                }
                for &id in &l.generators {
                    let mut r = transversal.clone();
                    let image = self.arena.get(id).images()[point as usize];
                    multiply_images(&mut r, self.arena.get(id));
                    l.strip(&mut r, image, &self.arena);
                    let end = sift(&mut r, &self.levels, &self.arena, i + 1);
                    if end != self.levels.len() || !is_identity(&r) {
                        return Err(Error::Verification(format!(
                            "Schreier closure at level {i}"
                        )));
                    }
                    relations += 1;
                }
            }
        }
        for p in self.generators().chain(self.strong_generators()) {
            if !self.contains(p)? {
                return Err(Error::Verification("generator rejected".into()));
            }
        }
        if self
            .strong
            .iter()
            .any(|&id| fixes(self.arena.get(id), &self.base))
        {
            return Err(Error::Verification("nontrivial final stabilizer".into()));
        }
        Ok(VerificationReport {
            levels: self.levels.len(),
            schreier_relations: relations,
            order: self.order(),
        })
    }
    /// Main array payload, including retained transversals; not process RSS.
    pub fn storage_bytes_lower_bound(&self) -> usize {
        self.arena.permutations.len() * self.degree * size_of::<u32>()
            + (self.arena.inverses.len() + self.original.len() + self.strong.len())
                * size_of::<GeneratorId>()
            + self.base.len() * size_of::<u32>()
            + self
                .levels
                .iter()
                .map(|l| {
                    l.cache.bytes()
                        + l.orbit.len() * size_of::<u32>()
                        + l.parent.len() * size_of::<u32>()
                        + (l.index.len() + l.edge.len() + l.generators.len() + l.checked.len())
                            * size_of::<usize>()
                })
                .sum::<usize>()
    }
}
