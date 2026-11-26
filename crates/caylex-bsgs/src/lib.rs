//! Incremental deterministic Schreier–Sims. Trees and checked relations survive
//! insertion; inverse edges are used for BFS, not duplicated in the SGS.
//! Random elements and the giant test (`random`) shorten construction when
//! the order is known or provable, without weakening the certificate.
mod random;
mod rebase;
mod slp;
use caylex_core::resources::checkpoint;
use caylex_core::{Error, GroupOrder, Result, validate_degree};
use caylex_permutation::Permutation;
pub use slp::{InputGeneratorSlp, SlpInstruction};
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
    buckets: HashMap<u64, GeneratorId>,
    next_in_bucket: Vec<GeneratorId>,
    expressions: Vec<usize>,
    recipes: Vec<SlpInstruction>,
}
impl GeneratorArena {
    fn get(&self, id: GeneratorId) -> &Permutation {
        &self.permutations[id.0]
    }
    fn inverse(&self, id: GeneratorId) -> GeneratorId {
        self.inverses[id.0]
    }
    fn find_images(&self, images: &[u32]) -> (u64, Option<GeneratorId>) {
        let mut h = DefaultHasher::new();
        images.hash(&mut h);
        let hash = h.finish();
        let mut cur = self
            .buckets
            .get(&hash)
            .copied()
            .unwrap_or(GeneratorId(usize::MAX));
        while cur.0 != usize::MAX {
            if self.get(cur).images() == images {
                return (hash, Some(cur));
            }
            cur = self.next_in_bucket[cur.0];
        }
        (hash, None)
    }
    fn insert(&mut self, p: Permutation, input: usize) -> GeneratorId {
        let (hash, existing) = self.find_images(p.images());
        if let Some(id) = existing {
            return id;
        }
        let expression = self.recipes.len();
        self.recipes.push(SlpInstruction::Input(input));
        self.insert_new(p, hash, expression)
    }
    // The caller has already looked up these images and computed their hash.
    fn insert_new(&mut self, p: Permutation, hash: u64, expression: usize) -> GeneratorId {
        let inverse = p.inverse();
        let same = p == inverse;
        let id = GeneratorId(self.permutations.len());
        self.permutations.push(p);
        self.expressions.push(expression);
        let prev = self
            .buckets
            .insert(hash, id)
            .unwrap_or(GeneratorId(usize::MAX));
        self.next_in_bucket.push(prev);
        if same {
            self.inverses.push(id);
        } else {
            let inv = GeneratorId(self.permutations.len());
            let mut h = DefaultHasher::new();
            inverse.images().hash(&mut h);
            let prev_inv = self
                .buckets
                .insert(h.finish(), inv)
                .unwrap_or(GeneratorId(usize::MAX));
            self.next_in_bucket.push(prev_inv);
            self.permutations.push(inverse);
            self.expressions.push(self.recipes.len());
            self.recipes.push(SlpInstruction::Inverse(expression));
            self.inverses.push(inv);
            self.inverses.push(id);
        }
        id
    }
    fn word_expression(&mut self, word: &[GeneratorId]) -> usize {
        let Some((&first, tail)) = word.split_first() else {
            let index = self.recipes.len();
            self.recipes.push(SlpInstruction::Identity);
            return index;
        };
        let mut expression = self.expressions[first.0];
        for &id in tail {
            let next = self.recipes.len();
            self.recipes
                .push(SlpInstruction::Compose(expression, self.expressions[id.0]));
            expression = next;
        }
        expression
    }
}

/// Base changes that would move a point through at least this many levels
/// conjugate the tail instead of swapping.
const CONJUGATION_DISTANCE: usize = 4;
/// Below this degree a conjugation's new generators (allocated in the
/// arena) cost more than the few swaps of a short base (measured on the
/// realization of `K8.8.8`, degree 24).
const CONJUGATION_DEGREE: usize = 64;

/// Seed of the product-replacement walk (constructions are deterministic).
const RANDOM_SEED: u64 = 0x5EED_C4A7_1E00_0001;

/// Random elements sifted through every chain certified by an untrusted order
/// bound (see [`OrderCertificate`]). If the bound was false, a uniform sample
/// escapes with probability at most `1/2` each.
pub const CERTIFIED_AUDIT_SAMPLES: usize = 12;

/// Where an order used as a completeness certificate comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum OrderCertificate {
    /// Code whose correctness is established independently of the input:
    /// the engine's structural formulas and searches whose refiners are all
    /// certified equivariant (audited and differentially tested). The chain
    /// is trusted without sampling; debug builds still `verify` it.
    Trusted,
    /// Anything else, for example a search with a user-defined refiner. A
    /// chain the bound certified is sampled with [`CERTIFIED_AUDIT_SAMPLES`]
    /// elements, so a false bound is an error instead of a wrong group.
    /// Sampling costs `O(n)` per element, several times the cost of a direct
    /// chain on long bases (measured: 3.6 us to 80 us at degree 2000).
    Untrusted,
}
const CERTIFIED_AUDIT_SEED: u64 = 0xA0D1_7CE7_5EED_0001;

/// Up to this many generators, the direct chain scans every level generator
/// at each orbit point instead of building a point-to-generator table.
const DIRECT_SCAN_GENERATORS: usize = 4;

/// Outcome of entering the generators directly as a strong generating set.
enum DirectChain {
    /// No generators: the ordinary construction is trivial.
    NotTried,
    /// The orbit product attained the bound: the chain is complete.
    Complete,
    /// A partial chain was installed; Schreier–Sims must close it.
    Partial,
}

#[derive(Clone, Copy)]
enum ResidueSource {
    Seed {
        id: GeneratorId,
        start: usize,
    },
    Schreier {
        level: usize,
        point: u32,
        generator: GeneratorId,
        image: u32,
    },
}

#[derive(Clone, Debug, Default)]
struct Transversals {
    forward: Vec<u32>,
    inverse: Vec<u32>,
    // Empty while building dense tables; after completion maps orbit indices
    // to retained inverse rows (u32::MAX means use the tree directly).
    inverse_rows: Vec<u32>,
}
impl Transversals {
    fn bytes(&self) -> usize {
        (self.forward.len() + self.inverse.len() + self.inverse_rows.len()) * size_of::<u32>()
    }
}

#[derive(Clone, Debug)]
struct Level {
    base: u32,
    // One orientation per selected generator; inverse IDs are only tree edges.
    generators: Vec<GeneratorId>,
    checked: Vec<usize>,
    orbit: Vec<u32>,
    // Orbit position of each point (u32::MAX outside the orbit) and the
    // arena id of the tree edge into it. Both are u32: every level holds
    // degree-sized arrays, so long bases pay for their width in page faults.
    index: Vec<u32>,
    parent: Vec<u32>,
    edge: Vec<u32>,
    cache: Transversals,
    tree_skips: usize,
}
impl Level {
    fn new(degree: usize, base: u32) -> Self {
        let mut parent = vec![u32::MAX; degree];
        parent[base as usize] = base;
        let mut index = vec![u32::MAX; degree];
        index[base as usize] = 0;
        Self {
            base,
            generators: vec![],
            checked: vec![],
            orbit: vec![base],
            index,
            parent,
            edge: vec![u32::MAX; degree],
            cache: Transversals::default(),
            tree_skips: 0,
        }
    }
    fn discover(&mut self, point: u32, id: GeneratorId, arena: &GeneratorArena) {
        let image = arena.get(id).images()[point as usize];
        if self.parent[image as usize] == u32::MAX {
            self.parent[image as usize] = point;
            self.edge[image as usize] = edge_id(id);
            self.tree_skips += if arena.inverse(id) == id { 2 } else { 1 };
            self.index[image as usize] = self.orbit.len() as u32;
            self.orbit.push(image);
        }
    }
    fn add_generator(&mut self, id: GeneratorId, arena: &GeneratorArena) -> Result<bool> {
        self.add_generator_within(id, arena, usize::MAX)
    }
    /// `add_generator` for a generator whose orbit through the base cannot
    /// exceed `limit` points: when the orbit already has `limit` points the
    /// search over it would find nothing new, so it is skipped.
    fn add_generator_within(
        &mut self,
        id: GeneratorId,
        arena: &GeneratorArena,
        limit: usize,
    ) -> Result<bool> {
        if self.generators.contains(&id) || self.generators.contains(&arena.inverse(id)) {
            return Ok(false);
        }
        if self.orbit.len() >= limit {
            self.generators.push(id);
            self.checked.push(0);
            return Ok(true);
        }
        let old_len = self.orbit.len();
        self.generators.push(id);
        self.checked.push(0);
        // Old points need only the newly added edges. Old representatives remain
        // unchanged, which is essential for keeping already checked relations.
        for i in 0..old_len {
            if i & 255 == 0 {
                checkpoint()?;
            }
            let point = self.orbit[i];
            self.discover(point, id, arena);
            self.discover(point, arena.inverse(id), arena);
        }
        let mut head = old_len;
        while head < self.orbit.len() {
            if head & 255 == 0 {
                checkpoint()?;
            }
            let point = self.orbit[head];
            for j in 0..self.generators.len() {
                let id = self.generators[j];
                self.discover(point, id, arena);
                self.discover(point, arena.inverse(id), arena);
            }
            head += 1;
        }
        Ok(true)
    }
    fn contains(&self, point: u32) -> bool {
        self.parent[point as usize] != u32::MAX
    }
    fn edge_at(&self, point: u32) -> GeneratorId {
        GeneratorId(self.edge[point as usize] as usize)
    }
    fn index_at(&self, point: u32) -> usize {
        self.index[point as usize] as usize
    }
    /// Reuse a Schreier tree when the new root lies in the same orbit. Reverse
    /// just the root path, then put that path before the remaining old BFS
    /// order so every parent still precedes its children.
    fn rerooted(&self, base: u32, arena: &GeneratorArena) -> Self {
        let mut level = Self::new(self.parent.len(), base);
        level.reroot_from(self, base, arena);
        level
    }
    fn reroot_from(&mut self, source: &Self, base: u32, arena: &GeneratorArena) {
        debug_assert!(source.contains(base));
        self.base = base;
        self.generators.clone_from(&source.generators);
        self.checked.resize(source.generators.len(), 0);
        self.checked.fill(0);
        self.parent.copy_from_slice(&source.parent);
        self.edge.copy_from_slice(&source.edge);
        self.index.fill(u32::MAX);
        self.index[base as usize] = 0;
        self.orbit.clear();
        self.orbit.push(base);
        self.cache = Transversals::default();
        self.parent[base as usize] = base;
        let mut point = base;
        while point != source.base {
            let parent = source.parent[point as usize];
            self.parent[parent as usize] = point;
            self.edge[parent as usize] = edge_id(arena.inverse(source.edge_at(point)));
            self.index[parent as usize] = self.orbit.len() as u32;
            self.orbit.push(parent);
            point = parent;
        }
        for &point in &source.orbit {
            if self.index[point as usize] == u32::MAX {
                self.index[point as usize] = self.orbit.len() as u32;
                self.orbit.push(point);
            }
        }
        self.tree_skips = source.tree_skips;
    }
    fn append_word(
        &self,
        mut point: u32,
        inverse: bool,
        arena: &GeneratorArena,
        out: &mut Vec<GeneratorId>,
    ) {
        let start = out.len();
        while point != self.base {
            let id = self.edge_at(point);
            out.push(if inverse { arena.inverse(id) } else { id });
            point = self.parent[point as usize];
        }
        if !inverse {
            out[start..].reverse();
        }
    }
    fn grow_cache(&mut self, arena: &GeneratorArena, budget: usize) {
        if !self.cache.inverse_rows.is_empty() {
            self.cache = Transversals::default();
        }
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
                let parent_row = self.index_at(self.parent[point as usize]) * n;
                let generator = arena.get(self.edge_at(point)).images();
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
        out.clear();
        if point == self.base {
            out.extend(0..n as u32);
            return;
        }
        if self.parent[point as usize] == self.base {
            out.extend_from_slice(arena.get(self.edge_at(point)).images());
            return;
        }
        let row = self.index_at(point) * n;
        if row + n <= self.cache.forward.len() {
            out.extend_from_slice(&self.cache.forward[row..row + n]);
            return;
        }
        out.extend(0..n as u32);
        path.clear();
        while point != self.base {
            path.push(self.edge_at(point));
            point = self.parent[point as usize];
        }
        for &id in path.iter().rev() {
            multiply_images(out, arena.get(id));
        }
    }
    /// The cached inverse transversal row of an orbit point, if any: row
    /// `index` of the dense table during construction, or the row the
    /// compacted layout maps it to.
    fn inverse_row(&self, point: u32) -> Option<&[u32]> {
        let n = self.parent.len();
        let index = self.index_at(point);
        let row = if self.cache.inverse_rows.is_empty() {
            index
        } else {
            match self.cache.inverse_rows.get(index) {
                Some(&r) if r != u32::MAX => r as usize,
                _ => return None,
            }
        };
        self.cache.inverse.get(row * n..(row + 1) * n)
    }
    fn inverse_image(&self, mut point: u32, mut target: u32, arena: &GeneratorArena) -> u32 {
        if let Some(row) = self.inverse_row(point) {
            return row[target as usize];
        }
        while point != self.base {
            let id = self.edge_at(point);
            target = arena.get(arena.inverse(id)).images()[target as usize];
            point = self.parent[point as usize];
        }
        target
    }
    // True proves identity after a nontrivial strip; the base-point no-op
    // deliberately avoids scanning images and returns false.
    fn strip<const CHECK_IDENTITY: bool>(
        &self,
        images: &mut [u32],
        mut point: u32,
        arena: &GeneratorArena,
    ) -> bool {
        if point == self.base {
            return false;
        }
        // A one-edge representative is already in the shared generator arena.
        if self.parent[point as usize] == self.base {
            return strip_images::<CHECK_IDENTITY>(
                images,
                arena.get(arena.inverse(self.edge_at(point))).images(),
            );
        }
        if let Some(inverse) = self.inverse_row(point) {
            return strip_images::<CHECK_IDENTITY>(images, inverse);
        }
        while point != self.base {
            let id = self.edge_at(point);
            point = self.parent[point as usize];
            let inverse = arena.get(arena.inverse(id));
            if point == self.base {
                return strip_images::<CHECK_IDENTITY>(images, inverse.images());
            }
            multiply_images(images, inverse);
        }
        false
    }
    /// The layout `compact_cache` leaves behind, built without forward rows:
    /// one inverse row for each point whose tree path has length at least
    /// two, in BFS order until `budget` bytes are used. With `t_x = t_p * e`
    /// for the tree edge `e` from the parent `p`, `t_x^-1 = e^-1 * t_p^-1`,
    /// so a row is one gather from the parent's row (or the parent's edge).
    fn build_inverse_cache(&mut self, arena: &GeneratorArena, budget: usize) {
        self.cache = Transversals::default();
        let n = self.parent.len();
        let row_bytes = n * size_of::<u32>();
        if row_bytes == 0 {
            return;
        }
        let deep = self
            .orbit
            .iter()
            .filter(|&&x| x != self.base && self.parent[x as usize] != self.base)
            .count();
        let rows = deep.min(budget / row_bytes);
        if rows == 0 {
            return;
        }
        let mut map = vec![u32::MAX; self.orbit.len()];
        let mut inverse = Vec::with_capacity(rows * n);
        let mut written = 0;
        for (i, &x) in self.orbit.iter().enumerate() {
            if written == rows {
                break;
            }
            let parent = self.parent[x as usize];
            if x == self.base || parent == self.base {
                continue;
            }
            let edge_inverse = arena.get(arena.inverse(self.edge_at(x))).images();
            let start = inverse.len();
            let parent_index = self.index_at(parent);
            if self.parent[parent as usize] == self.base {
                // t_p is the single edge into p.
                let p_inverse = arena.get(arena.inverse(self.edge_at(parent))).images();
                inverse.extend(edge_inverse.iter().map(|&z| p_inverse[z as usize]));
            } else {
                let row = map[parent_index];
                if row == u32::MAX {
                    // Parents precede children in BFS order, so only an
                    // exhausted budget leaves a parent without a row.
                    break;
                }
                let from = row as usize * n;
                for z in 0..n {
                    let value = inverse[from + edge_inverse[z] as usize];
                    inverse.push(value);
                }
            }
            debug_assert_eq!(inverse.len(), start + n);
            map[i] = written as u32;
            written += 1;
        }
        if written > 0 {
            self.cache = Transversals {
                forward: Vec::new(),
                inverse,
                inverse_rows: map,
            };
        }
    }
    fn compact_cache(&mut self) {
        if self.cache.forward.is_empty() || self.cache.inverse.is_empty() {
            return;
        }
        let n = self.parent.len();
        let rows = self.cache.inverse.len() / n;
        let mut map = vec![u32::MAX; self.orbit.len()];
        let mut written = 0;
        for (i, &point) in self.orbit.iter().enumerate().take(rows) {
            if point == self.base || self.parent[point as usize] == self.base {
                continue;
            }
            map[i] = written as u32;
            self.cache
                .inverse
                .copy_within(i * n..(i + 1) * n, written * n);
            written += 1;
        }
        self.cache.forward = Vec::new();
        self.cache.inverse.truncate(written * n);
        self.cache = if written == 0 {
            Transversals::default()
        } else {
            Transversals {
                forward: Vec::new(),
                inverse: std::mem::take(&mut self.cache.inverse),
                inverse_rows: map,
            }
        };
    }
    fn pending(&mut self) -> Option<(u32, GeneratorId, usize)> {
        for j in 0..self.generators.len() {
            if self.checked[j] < self.orbit.len() {
                let point = self.orbit[self.checked[j]];
                self.checked[j] += 1;
                return Some((point, self.generators[j], j));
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
        (image != self.base && self.parent[image as usize] == point && self.edge_at(image) == id)
            || (point != self.base
                && self.parent[point as usize] == image
                && arena.inverse(self.edge_at(point)) == id)
    }
}
/// Arena ids are stored as u32 inside levels.
fn edge_id(id: GeneratorId) -> u32 {
    debug_assert!(id.0 < u32::MAX as usize);
    id.0 as u32
}
fn multiply_images(images: &mut [u32], p: &Permutation) {
    for x in images {
        *x = p.images()[*x as usize];
    }
}
fn strip_images<const CHECK_IDENTITY: bool>(images: &mut [u32], inverse: &[u32]) -> bool {
    let mut diff = 0;
    for (i, x) in images.iter_mut().enumerate() {
        *x = inverse[*x as usize];
        if CHECK_IDENTITY {
            diff |= *x ^ i as u32;
        }
    }
    CHECK_IDENTITY && diff == 0
}
/// Union-find root with path halving.
fn find_root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}
/// Whether the bijection `images` is an even permutation:
/// `n - (number of cycles)` transpositions.
fn is_even(images: &[u32], seen: &mut Vec<bool>) -> bool {
    seen.clear();
    seen.resize(images.len(), false);
    let mut transpositions = 0;
    for start in 0..images.len() {
        let mut x = start;
        let mut length = 0usize;
        while !seen[x] {
            seen[x] = true;
            x = images[x] as usize;
            length += 1;
        }
        transpositions += length.saturating_sub(1);
    }
    transpositions % 2 == 0
}
fn is_identity(images: &[u32]) -> bool {
    images.iter().enumerate().all(|(i, &x)| i == x as usize)
}
fn fixes(p: &Permutation, points: &[u32]) -> bool {
    points.iter().all(|&x| p.images()[x as usize] == x)
}
fn sift<const EARLY_IDENTITY: bool>(
    images: &mut [u32],
    levels: &[Arc<Level>],
    arena: &GeneratorArena,
    start: usize,
) -> usize {
    for (i, level) in levels.iter().enumerate().skip(start) {
        let image = images[level.base as usize];
        if !level.contains(image) {
            return i;
        }
        let identity = level.strip::<EARLY_IDENTITY>(images, image, arena);
        if identity {
            return levels.len();
        }
    }
    levels.len()
}
fn sift_record(
    images: &mut [u32],
    levels: &[Arc<Level>],
    arena: &GeneratorArena,
    start: usize,
    sift_points: &mut Vec<u32>,
) -> usize {
    sift_points.clear();
    for (i, level) in levels.iter().enumerate().skip(start) {
        let image = images[level.base as usize];
        if !level.contains(image) {
            return i;
        }
        sift_points.push(image);
        let identity = level.strip::<true>(images, image, arena);
        if identity {
            sift_points.extend(levels[i + 1..].iter().map(|l| l.base));
            return levels.len();
        }
    }
    levels.len()
}

/// Total dense-transversal budget across all levels during construction.
/// Completion drops forward rows and one-edge inverse rows. Zero disables
/// dense tables; regular cyclic coordinates remain an O(n) representation.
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
    /// Relations equal to an already sifted base relation by tree commutation.
    pub commuting_relations_skipped: u64,
    pub inserted_residues: u64,
    /// Initial chain creation only; residues never rebuild a chain.
    pub chain_rebuilds: u64,
    pub level_allocations: u64,
    /// Level updates that actually increased the orbit length.
    pub orbit_extensions: u64,
    pub peak_transversal_cache_bytes: usize,
    pub known_order_early_exits: u64,
    pub adjacent_base_swaps: u64,
    pub base_swap_candidates: u64,
    pub jerrum_filters: u64,
    pub generators_removed: u64,
    /// Chains entered directly from a strong generating set by one
    /// breadth-first search per level, with no sifting (certified by order).
    pub direct_strong_chains: u64,
    /// Random elements sifted by the randomized phase (0.6.6).
    pub random_elements: u64,
    /// Residues of random elements inserted into the chain.
    pub random_insertions: u64,
    /// Orders proved by the giant test (`Alt(n) <= G`).
    pub giant_certificates: u64,
    /// Base changes done by conjugating the tail of the chain.
    pub conjugated_tails: u64,
}
#[derive(Clone, Debug, Default)]
pub struct MembershipWorkspace {
    images: Vec<u32>,
}
/// How [`PermutationGroup::verify`] proved that the accepted set is a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerificationMethod {
    /// Every Schreier relation of every level was sifted.
    SchreierClosure,
    /// The accepted set lies in a Young subgroup (possibly intersected with
    /// `Alt(n)`) of the same order, so it is that subgroup. No Schreier
    /// relation was sifted.
    YoungOvergroup,
}
impl VerificationMethod {
    /// A stable snake-case name, as the CLI reports it.
    pub fn name(self) -> &'static str {
        match self {
            Self::SchreierClosure => "schreier_closure",
            Self::YoungOvergroup => "young_overgroup",
        }
    }
}
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct VerificationReport {
    pub levels: usize,
    /// Schreier relations sifted; zero for [`VerificationMethod::YoungOvergroup`].
    pub schreier_relations: u64,
    pub order: GroupOrder,
    pub method: VerificationMethod,
}

/// Buffers shared by the per-point checks of `verify`.
#[derive(Default)]
struct AuditScratch {
    transversal: Vec<u32>,
    residue: Vec<u32>,
    path: Vec<GeneratorId>,
    seen: Vec<bool>,
}

/// How `verify` shows that the accepted set is closed (see its comment).
enum LevelAudit {
    Overgroup(YoungOvergroup),
    Schreier(SchreierAudit),
}

/// The Young subgroup `Y = ∏ Sym(Ω_j)` of the orbits `Ω_j` of the chain's
/// `generators()`, or `Y ∩ Alt(n)`, whichever has exactly the chain's order.
///
/// Every generator lies in `Y`, and when all generators are even, in
/// `Y ∩ Alt(n)`; so `<generators()>` lies in the chosen group. A chain whose
/// transversals all lie in it and whose order equals its order accepts
/// exactly that group (see [`PermutationGroup::verify`]).
struct YoungOvergroup {
    /// The root of each point's orbit.
    orbit_of: Vec<u32>,
    /// Whether the group is `Y ∩ Alt(n)` rather than `Y`.
    even: bool,
}
impl YoungOvergroup {
    fn matching(group: &PermutationGroup) -> Option<Self> {
        let n = group.degree;
        let mut parent: Vec<usize> = (0..n).collect();
        let mut seen = Vec::new();
        let mut all_even = true;
        for g in group.generators() {
            for (x, &y) in g.images().iter().enumerate() {
                let (a, b) = (
                    find_root(&mut parent, x),
                    find_root(&mut parent, y as usize),
                );
                if a != b {
                    parent[a] = b;
                }
            }
            all_even &= is_even(g.images(), &mut seen);
        }
        let orbit_of: Vec<u32> = (0..n).map(|x| find_root(&mut parent, x) as u32).collect();
        let mut sizes = vec![0u32; n];
        for &root in &orbit_of {
            sizes[root as usize] += 1;
        }
        let mut young = GroupOrder::one();
        for size in sizes {
            for factor in 2..=size {
                young.multiply(factor);
            }
        }
        let order = group.order();
        if order == young {
            return Some(Self {
                orbit_of,
                even: false,
            });
        }
        // `Y` contains a transposition unless it is trivial, so then
        // `|Y ∩ Alt(n)| = |Y| / 2`.
        let (half, rest) = young.div_rem_u32(2)?;
        (all_even && rest == 0 && order == half).then_some(Self {
            orbit_of,
            even: true,
        })
    }
    /// Whether the bijection `images` lies in the group.
    fn contains(&self, images: &[u32], seen: &mut Vec<bool>) -> bool {
        images
            .iter()
            .enumerate()
            .all(|(x, &y)| self.orbit_of[x] == self.orbit_of[y as usize])
            && (!self.even || is_even(images, seen))
    }
}

/// The Schreier-closure audit of `verify`: `U_i` as levels are entered from
/// the deepest, and the relations sifted so far.
struct SchreierAudit {
    /// `U_i`, one orientation per generator.
    union: Vec<GeneratorId>,
    /// Membership of both orientations in `union`.
    in_union: Vec<bool>,
    residue: Vec<u32>,
    relations: u64,
}
impl SchreierAudit {
    fn new(group: &PermutationGroup) -> Self {
        Self {
            union: Vec::new(),
            in_union: vec![false; group.arena.permutations.len()],
            residue: vec![0; group.degree],
            relations: 0,
        }
    }
    /// Extends `U_{i+1}` to `U_i` and checks that the level's orbit is the
    /// orbit of `<U_i>` and that its tree edges lie in `U_i`.
    fn enter_level(&mut self, group: &PermutationGroup, i: usize, l: &Level) -> Result<()> {
        let arena = &group.arena;
        for &id in &l.generators {
            if !self.in_union[id.0] {
                self.in_union[id.0] = true;
                self.in_union[arena.inverse(id).0] = true;
                self.union.push(id);
            }
        }
        let mut rebuilt = Level::new(group.degree, group.base[i]);
        for &id in &self.union {
            rebuilt.add_generator(id, arena)?;
        }
        // The shape audit matched the orbit list with the membership array.
        if rebuilt.orbit.len() != l.orbit.len() || !rebuilt.orbit.iter().all(|&p| l.contains(p)) {
            return Err(Error::Verification("orbit mismatch".into()));
        }
        // Incremental tree paths need not equal a fresh BFS's paths, so the
        // edges are audited instead of assuming identical representatives.
        if l.orbit[1..].iter().any(|&p| !self.in_union[l.edge_at(p).0]) {
            return Err(Error::Verification("invalid Schreier tree edge".into()));
        }
        Ok(())
    }
    /// Sifts `t_x u t_{x^u}^-1` through levels `i + 1..` for every `u ∈ U_i`,
    /// where `transversal` is `t_x`. A finite set closed under right
    /// multiplication by `u` is closed under `u^-1`, so one orientation of
    /// each generator suffices.
    fn relations_at(
        &mut self,
        group: &PermutationGroup,
        i: usize,
        l: &Level,
        point: u32,
        transversal: &[u32],
    ) -> Result<()> {
        for &id in &self.union {
            let u = group.arena.get(id).images();
            for (r, &t) in self.residue.iter_mut().zip(transversal) {
                *r = u[t as usize];
            }
            l.strip::<false>(&mut self.residue, u[point as usize], &group.arena);
            let end = sift::<false>(&mut self.residue, &group.levels, &group.arena, i + 1);
            if end != group.levels.len() || !is_identity(&self.residue) {
                return Err(Error::Verification(format!(
                    "Schreier closure at level {i}"
                )));
            }
            self.relations += 1;
        }
        Ok(())
    }
}

/// Complete chains share immutable arenas AND levels when cloned or taking a
/// prefix stabilizer. Incremental insertion copies only shared, affected levels.
#[derive(Clone, Debug)]
pub struct PermutationGroup {
    degree: usize,
    arena: Arc<GeneratorArena>,
    original: Vec<GeneratorId>,
    inputs: Vec<GeneratorId>,
    strong: Vec<GeneratorId>,
    base: Vec<u32>,
    levels: Vec<Arc<Level>>,
    stats: BuildStats,
    options: BuildOptions,
    cyclic: Option<RegularCyclic>,
}

/// Coordinates for any regular cyclic action, including conjugated n-cycles.
/// This uses O(n) storage instead of n dense inverse permutations.
#[derive(Clone, Debug)]
struct RegularCyclic {
    cycle: Vec<u32>,
    index: Vec<u32>,
}
impl RegularCyclic {
    fn contains(&self, p: &Permutation) -> bool {
        let n = self.cycle.len();
        let shift = self.index[p.images()[self.cycle[0] as usize] as usize] as usize;
        self.cycle[..n - shift]
            .iter()
            .zip(&self.cycle[shift..])
            .chain(self.cycle[n - shift..].iter().zip(&self.cycle[..shift]))
            .all(|(&x, &y)| p.images()[x as usize] == y)
    }
}
impl PermutationGroup {
    pub fn with_resource_limits(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        options: BuildOptions,
        limits: caylex_core::ResourceLimits,
    ) -> Result<Self> {
        let _scope = caylex_core::ResourceScope::enter(limits)?;
        let group = Self::with_base_and_options(degree, generators, prefix, options)?;
        checkpoint()?;
        Ok(group)
    }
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
            inputs: vec![],
            strong: vec![],
            base: prefix.to_vec(),
            levels,
            stats: BuildStats {
                chain_rebuilds: 1,
                level_allocations: prefix.len() as u64,
                ..BuildStats::default()
            },
            options,
            cyclic: None,
        })
    }
    pub fn with_base_and_options(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        options: BuildOptions,
    ) -> Result<Self> {
        Self::build(degree, generators, prefix, options, None)
    }
    /// Build a complete chain, using a proven upper bound on the group order
    /// as a completeness certificate.
    ///
    /// **Contract:** `order_upper_bound >= |<generators>|` must be a theorem
    /// about the input (for example an exact order established by a search or
    /// by a structural formula), not an estimate. Every level of a partial
    /// chain is generated by elements of the group fixing the earlier base
    /// points, so the product of its orbit lengths counts distinct group
    /// elements and never exceeds the true order. When that product reaches
    /// the bound, both inequalities are equalities: the chain is complete and
    /// the remaining Schreier relations need not be examined.
    ///
    /// A bound that is merely not tight costs nothing but the ordinary
    /// closure. A closure that finishes above the bound is reported as an
    /// error. A bound below the true order is a contract violation (a search
    /// whose refiner breaks equivariance can undercount); it cannot always be
    /// detected exactly without [`PermutationGroup::verify`]. The bound is
    /// [`OrderCertificate::Untrusted`]: whenever it certified the chain,
    /// [`CERTIFIED_AUDIT_SAMPLES`] random elements of `<generators>` are
    /// sifted through it ([`PermutationGroup::audit_sample`]):
    /// a chain certified by a false bound accepts a set of at most half the
    /// group, so each sample exposes it with probability about `1/2` or more,
    /// and the build fails with `Error::Verification` instead of returning a
    /// wrong group. A correct chain accepts every sample.
    ///
    /// With a nonempty `prefix`, the generators are first tried as a strong
    /// generating set for it (extended by first moved points where needed):
    /// one tree search per level, no sifting. If the orbit product reaches
    /// the bound that chain is complete (`BuildStats::direct_strong_chains`);
    /// otherwise Schreier–Sims closure continues from those levels. Search
    /// results and the structural products are usually strong for the base
    /// they report.
    pub fn with_base_and_order_bound(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        order_upper_bound: &GroupOrder,
    ) -> Result<Self> {
        Self::bounded(
            degree,
            generators,
            prefix,
            order_upper_bound,
            OrderCertificate::Untrusted,
        )
    }
    fn bounded(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        order_upper_bound: &GroupOrder,
        source: OrderCertificate,
    ) -> Result<Self> {
        let group = Self::build(
            degree,
            generators,
            prefix,
            BuildOptions::default(),
            Some(order_upper_bound),
        )?;
        // Only a chain whose closure the bound cut short relies on it.
        if source == OrderCertificate::Untrusted && group.stats.known_order_early_exits > 0 {
            group.audit_sample(CERTIFIED_AUDIT_SAMPLES, CERTIFIED_AUDIT_SEED)?;
        }
        Ok(group)
    }
    /// Build the group generated by `generators` whose order a search or a
    /// structural theorem has established to be exactly `order`.
    ///
    /// The order is used as the completeness certificate of
    /// [`PermutationGroup::with_base_and_order_bound`] and is then compared
    /// with the finished chain; any disagreement is an error, never a silently
    /// different group. With `order = None` this is `with_base`. Debug builds,
    /// and release builds with the `audit-certificates` feature, additionally
    /// audit every certified chain with the full Schreier check
    /// ([`PermutationGroup::CERTIFICATES_AUDITED`]). The order is
    /// [`OrderCertificate::Untrusted`]; see
    /// [`PermutationGroup::with_base_and_exact_order_from`].
    pub fn with_base_and_exact_order(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        order: Option<&GroupOrder>,
    ) -> Result<Self> {
        Self::with_base_and_exact_order_from(
            degree,
            generators,
            prefix,
            order,
            OrderCertificate::Untrusted,
        )
    }
    /// [`PermutationGroup::with_base_and_exact_order`] with the origin of the
    /// order stated: an [`OrderCertificate::Trusted`] order skips the sampled
    /// audit of the certified chain.
    pub fn with_base_and_exact_order_from(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        order: Option<&GroupOrder>,
        source: OrderCertificate,
    ) -> Result<Self> {
        let Some(order) = order else {
            return Self::with_base(degree, generators, prefix);
        };
        let group = Self::bounded(degree, generators, prefix, order, source)?;
        if &group.order() != order {
            return Err(Error::Verification(format!(
                "generated group has order {}, but order {order} was certified",
                group.order()
            )));
        }
        if Self::CERTIFICATES_AUDITED {
            group.verify()?;
        }
        Ok(group)
    }
    fn certify_complete(&mut self) {
        for level in &mut self.levels {
            if level
                .checked
                .iter()
                .any(|&count| count != level.orbit.len())
            {
                let level = Arc::make_mut(level);
                level.checked.fill(level.orbit.len());
            }
        }
        self.stats.known_order_early_exits += 1;
    }
    fn build(
        degree: usize,
        generators: Vec<Permutation>,
        prefix: &[u32],
        options: BuildOptions,
        order_upper_bound: Option<&GroupOrder>,
    ) -> Result<Self> {
        let mut group = Self::empty(degree, prefix, options, Arc::new(GeneratorArena::default()))?;
        checkpoint()?;
        // Arena ids already in `original` (the arena merges equal inputs).
        let mut is_original = Vec::new();
        for p in generators {
            checkpoint()?;
            group.validate_permutation(&p)?;
            let identity = p.is_identity();
            let id = Arc::make_mut(&mut group.arena).insert(p, group.inputs.len());
            group.inputs.push(id);
            if identity {
                continue;
            }
            if is_original.len() <= id.0 {
                is_original.resize(id.0 + 1, false);
            }
            if !is_original[id.0] {
                is_original[id.0] = true;
                group.original.push(id);
            }
        }
        if let Some(bound) = order_upper_bound {
            match group.direct_strong_chain(bound)? {
                DirectChain::Complete => {
                    group.finish_storage()?;
                    return Ok(group);
                }
                DirectChain::Partial => {
                    // The levels are a valid partial chain; random elements,
                    // then Schreier–Sims, continue from them instead of
                    // sifting every input again.
                    group.refresh_caches();
                    group.complete_with_order(bound, None)?;
                    if &group.order() > bound {
                        return Err(Error::Verification(
                            "group order exceeds the supplied upper bound".into(),
                        ));
                    }
                    group.finish_storage()?;
                    return Ok(group);
                }
                DirectChain::NotTried => {}
            }
        }
        let mut seeds = group.original.clone();
        let filter_seeds = seeds.len() > degree.saturating_sub(1);
        let mut admitted = Vec::new();
        seeds.sort_by_key(|&id| {
            let p = group.arena.get(id);
            (
                p.first_moved_point(),
                p.images()
                    .iter()
                    .enumerate()
                    .filter(|&(i, &x)| i != x as usize)
                    .count(),
            )
        });
        let mut residue = Vec::with_capacity(degree);
        let mut sift_points = Vec::with_capacity(degree);
        let mut word = Vec::new();
        for id in seeds {
            checkpoint()?;
            if group.seed_with_scratch(id, true, &mut residue, &mut sift_points, &mut word)?
                && filter_seeds
            {
                admitted.push(id);
            }
        }
        // Orbit lengths of a partial chain are lower bounds on the true
        // stabilizer indices. Reaching n! proves G = S_n and completes the
        // chain; no Schreier relation can add anything. A sole transitive
        // generator is an n-cycle, whose order n likewise certifies closure.
        let symmetric = degree > 1
            && group.levels.len() >= degree - 1
            && group
                .levels
                .iter()
                .enumerate()
                .all(|(i, level)| level.orbit.len() == degree - i);
        let regular_cycle = group.original.len() == 1
            && group
                .levels
                .first()
                .is_some_and(|l| l.orbit.len() == degree);
        let mut proved_giant = false;
        if symmetric || regular_cycle {
            group.certify_complete();
        } else {
            // A known order (the caller's bound, or the giant test's) lets
            // random elements complete the chain; `close` certifies and
            // returns as soon as the partial chain reaches it, and otherwise
            // checks every Schreier relation.
            let mut walk = None;
            let mut giant = None;
            if order_upper_bound.is_none() {
                walk = random::ProductReplacement::new(&mut group, RANDOM_SEED);
                if let Some(walk) = walk.as_mut() {
                    giant = group.giant_order(walk)?;
                    proved_giant = giant.is_some();
                }
            }
            match order_upper_bound.or(giant.as_ref()) {
                Some(order) => group.complete_with_order(order, walk.as_mut())?,
                None => group.close(None)?,
            }
        }
        if order_upper_bound.is_some_and(|bound| &group.order() > bound) {
            return Err(Error::Verification(
                "group order exceeds the supplied upper bound".into(),
            ));
        }
        if filter_seeds && !admitted.is_empty() {
            // Inputs that already sifted to identity are generated by earlier
            // admitted seeds. Filter that generating set, not every raw input.
            let ids = group.filter_ids(&admitted)?;
            let mut root = Level::new(degree, group.base[0]);
            for id in ids {
                root.add_generator(id, &group.arena)?;
            }
            if root.orbit.len() != group.levels[0].orbit.len() {
                return Err(Error::Verification(
                    "seed filter changed the root orbit".into(),
                ));
            }
            root.checked.fill(root.orbit.len());
            group.levels[0] = Arc::new(root);
            group.stats.level_allocations += 1;
            group.refresh_caches_where(true);
        }
        group.finish_storage()?;
        if proved_giant && Self::CERTIFICATES_AUDITED {
            group.verify()?;
        }
        Ok(group)
    }
    /// Enter the generators as a strong generating set for the base, without
    /// sifting anything; the order decides whether the chain is complete.
    ///
    /// Level `i` receives every generator fixing `base[..i]`, and its tree is
    /// grown by breadth-first search. A nonidentity generator fixing the whole
    /// base appends its first moved point, as insertion would. Let `S_i` be
    /// the generators of level `i` and `G^(i)` the pointwise stabilizer of
    /// `base[..i]` in `G`. Since `<S_i> <= G^(i)`, the orbit of `base[i]` under
    /// `<S_i>` has at most `[G^(i) : G^(i+1)]` points, so the product of the
    /// orbit lengths is at most `|G| / |G^(k)| <= |G| <= bound`. Equality with
    /// the bound forces every orbit to be a full basic orbit and `G^(k) = 1`:
    /// the tree words are transversals of `G^(i) / G^(i+1)`, so every element
    /// of `G` sifts to the identity. Applying the same count to `<S_i>` gives
    /// `|<S_i>| >= |G^(i)|`, hence `<S_i> = G^(i)` and each level subgroup is
    /// the true stabilizer, as for an incrementally built chain.
    ///
    /// Cost: one search per level, `O(sum_i |orbit_i| * |S_i| * n)` image
    /// lookups at most. When the orbit product falls short (the generators
    /// are not strong for this base, or the bound is not attained) the levels
    /// are kept as a partial chain with every Schreier relation unchecked,
    /// which is a valid starting state for `close`.
    fn direct_strong_chain(&mut self, bound: &GroupOrder) -> Result<DirectChain> {
        // Without a prefix there is no base the generators could be strong
        // for; a greedily chosen one would only make closure work harder.
        if self.original.is_empty() || self.base.is_empty() {
            return Ok(DirectChain::NotTried);
        }
        let n = self.degree;
        let mut base = self.base.clone();
        // One orientation per generator, as `Level::add_generator` keeps.
        let mut selected: Vec<GeneratorId> = Vec::with_capacity(self.original.len());
        let mut depths: Vec<usize> = Vec::with_capacity(self.original.len());
        // Arena ids already selected: the linear `selected.contains` this
        // replaces made searches that return every automorphism quadratic.
        let mut is_selected = vec![false; self.arena.permutations.len()];
        for &id in &self.original {
            checkpoint()?;
            if is_selected[self.arena.inverse(id).0] {
                continue;
            }
            is_selected[id.0] = true;
            let images = self.arena.get(id).images();
            let depth = match base.iter().position(|&b| images[b as usize] != b) {
                Some(depth) => depth,
                None => {
                    let point = images
                        .iter()
                        .enumerate()
                        .find(|&(i, &x)| i != x as usize)
                        .expect("identities are not retained")
                        .0 as u32;
                    base.push(point);
                    base.len() - 1
                }
            };
            selected.push(id);
            depths.push(depth);
        }
        // Point -> generators moving it. A tree search at a point only needs
        // these: every other generator, and its inverse, fixes the point.
        // The table costs O(n + sum of supports); with a handful of
        // generators scanning all of them at each point is cheaper.
        let indexed = selected.len() > DIRECT_SCAN_GENERATORS;
        let mut offsets = Vec::new();
        let mut moving = Vec::new();
        if indexed {
            offsets = vec![0usize; n + 1];
            for &id in &selected {
                for (x, &y) in self.arena.get(id).images().iter().enumerate() {
                    if x != y as usize {
                        offsets[x + 1] += 1;
                    }
                }
            }
            for x in 0..n {
                offsets[x + 1] += offsets[x];
            }
            let mut fill = offsets.clone();
            moving = vec![0u32; offsets[n]];
            for (j, &id) in selected.iter().enumerate() {
                for (x, &y) in self.arena.get(id).images().iter().enumerate() {
                    if x != y as usize {
                        moving[fill[x]] = j as u32;
                        fill[x] += 1;
                    }
                }
            }
        }
        // The prefix levels made by `empty` are fresh and private: reuse
        // their degree-sized arrays.
        let mut fresh = std::mem::take(&mut self.levels).into_iter();
        let mut levels = Vec::with_capacity(base.len());
        let mut order = GroupOrder::one();
        for (i, &b) in base.iter().enumerate() {
            let mut level = fresh
                .next()
                .and_then(|level| Arc::try_unwrap(level).ok())
                .filter(|level| level.base == b && level.generators.is_empty())
                .unwrap_or_else(|| Level::new(n, b));
            for (j, &id) in selected.iter().enumerate() {
                if depths[j] >= i {
                    level.generators.push(id);
                }
            }
            level.checked = vec![0; level.generators.len()];
            let mut head = 0;
            while head < level.orbit.len() {
                if head & 255 == 0 {
                    checkpoint()?;
                }
                let x = level.orbit[head];
                if indexed {
                    for &j in &moving[offsets[x as usize]..offsets[x as usize + 1]] {
                        if depths[j as usize] >= i {
                            let id = selected[j as usize];
                            level.discover(x, id, &self.arena);
                            level.discover(x, self.arena.inverse(id), &self.arena);
                        }
                    }
                } else {
                    for j in 0..level.generators.len() {
                        let id = level.generators[j];
                        level.discover(x, id, &self.arena);
                        level.discover(x, self.arena.inverse(id), &self.arena);
                    }
                }
                head += 1;
            }
            order.multiply(level.orbit.len() as u32);
            levels.push(level);
        }
        let complete = &order == bound;
        self.stats.orbit_extensions += levels.iter().filter(|l| l.orbit.len() > 1).count() as u64;
        self.stats.level_allocations += (base.len() - self.base.len()) as u64;
        self.base = base;
        self.strong = selected;
        if !complete {
            // Level i holds every generator fixing base[..i], so the levels
            // are nested and form a valid partial chain with no relation
            // examined yet. The caller's closure continues from here.
            self.levels = levels.into_iter().map(Arc::new).collect();
            return Ok(DirectChain::Partial);
        }
        let mut remaining = self.options.transversal_cache_bytes;
        let mut used = 0;
        self.levels = Vec::with_capacity(levels.len());
        for mut level in levels {
            checkpoint()?;
            level.checked.fill(level.orbit.len());
            // No Schreier relation will be examined, so no forward row is
            // ever needed: build the completed layout (inverse rows of tree
            // paths of length at least two) directly, within the same budget.
            level.build_inverse_cache(&self.arena, remaining);
            used += level.cache.bytes();
            remaining = remaining.saturating_sub(level.cache.bytes());
            self.levels.push(Arc::new(level));
        }
        self.stats.peak_transversal_cache_bytes = self.stats.peak_transversal_cache_bytes.max(used);
        self.stats.known_order_early_exits += 1;
        self.stats.direct_strong_chains += 1;
        Ok(DirectChain::Complete)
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
    fn seed(&mut self, id: GeneratorId, use_seed_tree: bool) -> Result<bool> {
        let mut residue = Vec::with_capacity(self.degree);
        let mut sift_points = Vec::with_capacity(self.levels.len());
        let mut word = Vec::new();
        self.seed_with_scratch(id, use_seed_tree, &mut residue, &mut sift_points, &mut word)
    }
    fn seed_with_scratch(
        &mut self,
        id: GeneratorId,
        use_seed_tree: bool,
        residue: &mut Vec<u32>,
        sift_points: &mut Vec<u32>,
        word: &mut Vec<GeneratorId>,
    ) -> Result<bool> {
        self.seed_from_with_scratch(
            id,
            0,
            use_seed_tree,
            use_seed_tree,
            residue,
            sift_points,
            word,
        )
    }
    #[allow(clippy::too_many_arguments)]
    fn seed_from_with_scratch(
        &mut self,
        id: GeneratorId,
        start: usize,
        use_seed_tree: bool,
        refresh: bool,
        residue: &mut Vec<u32>,
        sift_points: &mut Vec<u32>,
        word: &mut Vec<GeneratorId>,
    ) -> Result<bool> {
        residue.clear();
        residue.extend_from_slice(self.arena.get(id).images());
        let depth = sift_record(residue, &self.levels, &self.arena, start, sift_points);
        if is_identity(residue) {
            return Ok(false);
        }
        // External generators can provide shorter root tree paths (e.g. a
        // long cycle). Rebasing already consumes an SGS: adjoining just its
        // residues avoids retaining redundant seeds. This generates the same
        // group because all stripping representatives already belong to it.
        let first = if depth > start && use_seed_tree {
            if !self.strong.contains(&id) && !self.strong.contains(&self.arena.inverse(id)) {
                self.strong.push(id);
            }
            let root = Arc::make_mut(&mut self.levels[start]);
            let old_len = root.orbit.len();
            root.add_generator(id, &self.arena)?;
            if root.orbit.len() != old_len {
                self.stats.orbit_extensions += 1;
            }
            start + 1
        } else {
            start
        };
        self.insert_residue(
            residue,
            first,
            depth,
            ResidueSource::Seed { id, start },
            sift_points,
            word,
            refresh,
        )?;
        Ok(true)
    }
    #[allow(clippy::too_many_arguments)]
    fn insert_residue(
        &mut self,
        residue: &[u32],
        first: usize,
        depth: usize,
        source: ResidueSource,
        sift_points: &[u32],
        word: &mut Vec<GeneratorId>,
        refresh: bool,
    ) -> Result<()> {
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
        // Only the retained generator owns a fresh buffer; the caller keeps
        // its scratch allocation for the next Schreier relation.
        // If a seed fixed every earlier base point, its residue was never
        // stripped and is still the exact seed generator in the arena.
        let unstripped_seed = match source {
            ResidueSource::Seed { id, start }
                if self.levels[start..depth]
                    .iter()
                    .zip(sift_points)
                    .all(|(l, &pt)| pt == l.base) =>
            {
                Some(id)
            }
            _ => None,
        };
        let id = if let Some(id) = unstripped_seed {
            id
        } else {
            let (hash, existing) = self.arena.find_images(residue);
            if let Some(id) = existing {
                id
            } else {
                self.residue_word(source, depth, sift_points, word);
                let arena = Arc::make_mut(&mut self.arena);
                let expression = arena.word_expression(word);
                arena.insert_new(Permutation::new(residue.to_vec())?, hash, expression)
            }
        };
        if !self.strong.contains(&id) && !self.strong.contains(&self.arena.inverse(id)) {
            self.strong.push(id);
        }
        // A Schreier residue from level i is already in that level's subgroup.
        // Add it only to i+1..=depth, preserving subgroup nesting without piling
        // all deeper generators into every ancestor (in particular the root).
        for i in first..=depth {
            let level = Arc::make_mut(&mut self.levels[i]);
            let old_len = level.orbit.len();
            // The residue fixes base[..i], so the orbit stays within the
            // other n - i points; a level holding all of them cannot grow.
            level.add_generator_within(id, &self.arena, self.degree - i)?;
            if level.orbit.len() != old_len {
                self.stats.orbit_extensions += 1;
            }
        }
        if refresh {
            self.refresh_caches();
        }
        self.stats.inserted_residues += 1;
        Ok(())
    }
    // Replay only newly retained residues to record their provenance. Ordinary
    // membership and rejected Schreier relations never allocate expression nodes.
    fn residue_word(
        &self,
        source: ResidueSource,
        depth: usize,
        sift_points: &[u32],
        word: &mut Vec<GeneratorId>,
    ) {
        word.clear();
        let start = match source {
            ResidueSource::Seed { id, start } => {
                word.push(id);
                start
            }
            ResidueSource::Schreier {
                level,
                point,
                generator,
                image,
            } => {
                self.levels[level].append_word(point, false, &self.arena, word);
                word.push(generator);
                self.levels[level].append_word(image, true, &self.arena, word);
                level + 1
            }
        };
        for (level, &point) in self.levels[start..depth].iter().zip(sift_points) {
            level.append_word(point, true, &self.arena, word);
        }
    }
    fn refresh_caches(&mut self) {
        self.refresh_caches_where(false);
    }
    fn refresh_caches_where(&mut self, unshared_only: bool) {
        let mut used: usize = self.levels.iter().map(|l| l.cache.bytes()).sum();
        for level in &mut self.levels {
            if unshared_only && Arc::strong_count(level) > 1 {
                continue;
            }
            let remaining = level
                .orbit
                .len()
                .saturating_mul(level.generators.len())
                .saturating_sub(level.tree_skips);
            if remaining <= level.orbit.len() / 4
                || level.generators.is_empty()
                || level
                    .orbit
                    .iter()
                    .all(|&pt| pt == level.base || level.parent[pt as usize] == level.base)
            {
                continue;
            }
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
        self.close_limited(known_order, u64::MAX).map(|_| ())
    }
    /// Complete a partial chain of a group of order at most `order`, which
    /// certifies it as soon as the orbit product reaches `order`. Schreier
    /// relations are checked first, up to `4n + 64` candidates (enough when
    /// they are sparse, as for a transposition and a long cycle); then
    /// random elements are sifted (dense generators make deterministic
    /// relations insert many dense residues); and if they do not reach
    /// `order`, every remaining relation is checked.
    fn complete_with_order(
        &mut self,
        order: &GroupOrder,
        walk: Option<&mut random::ProductReplacement>,
    ) -> Result<()> {
        let budget = 4 * self.degree as u64 + 64;
        if self.close_limited(Some(order), budget)? {
            return Ok(());
        }
        let mut fresh;
        let walk = match walk {
            Some(walk) => Some(walk),
            None => {
                fresh = random::ProductReplacement::new(self, RANDOM_SEED);
                fresh.as_mut()
            }
        };
        if let Some(walk) = walk {
            if self.random_phase(walk, order)? {
                self.certify_complete();
                return self.reduce_random_levels();
            }
        }
        self.close(Some(order))
    }
    /// `close`, stopping (with `false`) after `limit` Schreier candidates.
    fn close_limited(&mut self, known_order: Option<&GroupOrder>, limit: u64) -> Result<bool> {
        let mut candidates = 0u64;
        let mut transversal = Vec::with_capacity(self.degree);
        let mut path = Vec::new();
        let mut residue = Vec::with_capacity(self.degree);
        let mut sift_points = Vec::with_capacity(self.degree);
        let mut word = Vec::new();
        let mut checked_extensions = None;
        let mut commuting: Vec<Vec<Option<(usize, bool)>>> = Vec::new();
        loop {
            checkpoint()?;
            if let Some(order) = known_order {
                if checked_extensions != Some(self.stats.orbit_extensions) {
                    checked_extensions = Some(self.stats.orbit_extensions);
                    if &self.order() == order {
                        self.certify_complete();
                        return Ok(true);
                    }
                }
            }
            let pending_level = (0..self.levels.len()).rev().find(|&i| {
                self.levels[i]
                    .checked
                    .iter()
                    .any(|&count| count < self.levels[i].orbit.len())
            });
            let pending =
                pending_level.map(|i| (i, Arc::make_mut(&mut self.levels[i]).pending().unwrap()));
            let Some((i, (point, id, generator_index))) = pending else {
                return Ok(true);
            };
            if candidates >= limit {
                return Ok(false);
            }
            let level = &self.levels[i];
            if point != level.base && self.arena.get(id).images()[level.base as usize] == level.base
            {
                if commuting.len() <= i {
                    commuting.resize_with(i + 1, Vec::new);
                }
                commuting[i].resize(level.generators.len(), None);
                let cached = commuting[i][generator_index];
                let is_commuting = match cached {
                    Some((_, false)) => false,
                    Some((size, true)) if size == level.orbit.len() => true,
                    _ => {
                        let mut tree_generators = Vec::new();
                        for &v in &level.orbit[1..] {
                            let edge = level.edge_at(v);
                            if !tree_generators.contains(&edge) {
                                tree_generators.push(edge);
                            }
                        }
                        let g = self.arena.get(id).images();
                        let answer = tree_generators.iter().all(|&edge| {
                            let t = self.arena.get(edge).images();
                            (0..self.degree).all(|x| g[t[x] as usize] == t[g[x] as usize])
                        });
                        commuting[i][generator_index] = Some((level.orbit.len(), answer));
                        answer
                    }
                };
                if is_commuting {
                    // The base relation (equal to id) was processed first.
                    // Every tree representative commutes with id, fixes its
                    // orbit points, and gives the same Schreier relation id.
                    let count = level.orbit.len() - level.checked[generator_index] + 1;
                    self.stats.commuting_relations_skipped += count as u64;
                    Arc::make_mut(&mut self.levels[i]).checked[generator_index] =
                        self.levels[i].orbit.len();
                    continue;
                }
            }
            let image = self.arena.get(id).images()[point as usize];
            if level.tree_relation(point, id, image, &self.arena) {
                self.stats.tree_edges_skipped += 1;
                continue;
            }
            self.stats.schreier_candidates += 1;
            candidates += 1;
            level.transversal(point, &self.arena, &mut transversal, &mut path);
            residue.clear();
            residue.extend_from_slice(&transversal);
            multiply_images(&mut residue, self.arena.get(id));
            let identity = level.strip::<true>(&mut residue, image, &self.arena);
            if identity || (image == level.base && is_identity(&residue)) {
                continue;
            }
            let depth = sift_record(
                &mut residue,
                &self.levels,
                &self.arena,
                i + 1,
                &mut sift_points,
            );
            if !is_identity(&residue) {
                self.insert_residue(
                    &residue,
                    i + 1,
                    depth,
                    ResidueSource::Schreier {
                        level: i,
                        point,
                        generator: id,
                        image,
                    },
                    &sift_points,
                    &mut word,
                    true,
                )?;
            }
        }
    }
    /// Adjoin one generator to an existing complete chain, without reconstructing
    /// its old trees or rechecking old Schreier pairs. Returns whether it grew.
    /// A resource-limit error restores the original complete group.
    pub fn adjoin_generator(&mut self, p: Permutation) -> Result<bool> {
        checkpoint()?;
        // The arena is append-only and ids are stable, so the old chain stays
        // valid over the grown arena: the backup leaves it out. Sharing it
        // would make the insertion below deep-copy every stored permutation.
        let backup = caylex_core::resources::budget_active().then(|| Self {
            arena: Arc::default(),
            ..self.clone()
        });
        let result = self.adjoin_in_place(p).and_then(|grew| {
            checkpoint()?;
            Ok(grew)
        });
        if result.is_err() {
            if let Some(backup) = backup {
                *self = Self {
                    arena: std::mem::take(&mut self.arena),
                    ..backup
                };
            }
        }
        result
    }
    fn adjoin_in_place(&mut self, p: Permutation) -> Result<bool> {
        self.validate_permutation(&p)?;
        let identity = p.is_identity();
        let id = Arc::make_mut(&mut self.arena).insert(p, self.inputs.len());
        self.inputs.push(id);
        if identity {
            return Ok(false);
        }
        if !self.original.contains(&id) {
            self.original.push(id);
        }
        let grew = self.seed(id, true)?;
        if grew {
            self.close(None)?;
        }
        self.finish_storage()?;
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
    /// Constructor inputs followed by adjoined inputs, including identities and
    /// duplicates. Stabilizers and rebased groups retain the parent's input sequence.
    pub fn input_generators(&self) -> impl ExactSizeIterator<Item = &Permutation> {
        self.inputs.iter().map(|&id| self.arena.get(id))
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
    /// Prime factorization of the group order as `(prime, exponent)` pairs in
    /// increasing order of the prime.
    ///
    /// The order of a complete chain is the product of its orbit lengths, and
    /// every orbit length is at most the degree. Each length is factored with
    /// a smallest-prime-factor sieve and the exponents are added; the large
    /// product itself is never formed or divided. This is exact for every
    /// group, and unlike `GroupOrder::factorize` it is a statement about this
    /// chain rather than a general integer algorithm.
    pub fn order_factorization(&self) -> Vec<(u32, u32)> {
        let limit = self.levels.iter().map(|l| l.orbit.len()).max().unwrap_or(1);
        let mut smallest = vec![0u32; limit + 1];
        for p in 2..=limit {
            if smallest[p] == 0 {
                for multiple in (p..=limit).step_by(p) {
                    if smallest[multiple] == 0 {
                        smallest[multiple] = p as u32;
                    }
                }
            }
        }
        let mut exponents = vec![0u32; limit + 1];
        for level in &self.levels {
            let mut rest = level.orbit.len();
            while rest > 1 {
                let p = smallest[rest] as usize;
                exponents[p] += 1;
                rest /= p;
            }
        }
        exponents
            .iter()
            .enumerate()
            .filter(|&(_, &e)| e > 0)
            .map(|(p, &e)| (p as u32, e))
            .collect()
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
        if let Some(cyclic) = &self.cyclic {
            return Ok(cyclic.contains(p));
        }
        if p.is_identity() {
            return Ok(true);
        }
        workspace.images.clear();
        workspace.images.extend_from_slice(p.images());
        let depth = sift::<true>(&mut workspace.images, &self.levels, &self.arena, 0);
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
            level.add_generator(id, &self.arena)?;
        }
        Ok(level.orbit)
    }
    /// Exchange adjacent base points, sharing every unaffected level and cache.
    pub fn with_adjacent_base_swap(&self, index: usize) -> Result<Self> {
        if index >= self.levels.len().saturating_sub(1) {
            return Err(Error::InvalidConstraint(
                "adjacent base index out of range".into(),
            ));
        }
        let mut group = self.clone();
        group.swap_adjacent_base(index, true)?;
        group.finish_storage()?;
        Ok(group)
    }

    fn swap_adjacent_base(&mut self, index: usize, grow_caches: bool) -> Result<()> {
        checkpoint()?;
        let a = self.base[index];
        let b = self.base[index + 1];
        let old = Arc::clone(&self.levels[index]);
        let pair_order = old.orbit.len() as u64 * self.levels[index + 1].orbit.len() as u64;
        let new_top = if old.contains(b) {
            None
        } else {
            let mut level = Level::new(self.degree, b);
            for &id in &old.generators {
                level.add_generator(id, &self.arena)?;
            }
            Some(level)
        };
        let top_orbit_len = new_top
            .as_ref()
            .map_or(old.orbit.len(), |level| level.orbit.len());
        if pair_order % top_orbit_len as u64 != 0 {
            return Err(Error::Verification(
                "invalid orbit product during base swap".into(),
            ));
        }
        let target = (pair_order / top_orbit_len as u64) as usize;
        let mut bottom = Level::new(self.degree, a);
        // K = G_{prefix,a,b} is unchanged. Include its full generators so
        // reaching the known orbit length proves bottom = G_{prefix,b}.
        if let Some(lower) = self.levels[index + 2..]
            .iter()
            .find(|l| !l.generators.is_empty())
        {
            for &id in &lower.generators {
                bottom.add_generator(id, &self.arena)?;
            }
        }
        for &id in &old.generators {
            if bottom.orbit.len() == target {
                break;
            }
            let imgs = self.arena.get(id).images();
            if imgs[b as usize] == b && !bottom.contains(imgs[a as usize]) {
                bottom.add_generator(id, &self.arena)?;
            }
        }
        let mut residue = Vec::with_capacity(self.degree);
        let mut path = Vec::new();
        let mut word = Vec::new();
        for &point in &old.orbit {
            checkpoint()?;
            if bottom.orbit.len() == target {
                break;
            }
            if bottom.contains(point) {
                continue;
            }
            self.stats.base_swap_candidates += 1;
            // t maps a to point. A member u*t of the coset G_a*t fixes b
            // exactly when b^u = b^(t^-1). Obtain u from the old second level.
            let image = old.inverse_image(point, b, &self.arena);
            let second = &self.levels[index + 1];
            if !second.contains(image) {
                continue;
            }
            second.transversal(image, &self.arena, &mut residue, &mut path);
            let n = self.degree;
            let row = old.index_at(point) * n;
            if row + n <= old.cache.forward.len() {
                strip_images::<false>(&mut residue, &old.cache.forward[row..row + n]);
            } else {
                path.clear();
                let mut cur = point;
                while cur != old.base {
                    path.push(old.edge_at(cur));
                    cur = old.parent[cur as usize];
                }
                for &id in path.iter().rev() {
                    multiply_images(&mut residue, self.arena.get(id));
                }
            }
            let (hash, existing) = self.arena.find_images(&residue);
            let generator = if let Some(existing) = existing {
                existing
            } else {
                word.clear();
                second.append_word(image, false, &self.arena, &mut word);
                old.append_word(point, false, &self.arena, &mut word);
                let arena = Arc::make_mut(&mut self.arena);
                let expression = arena.word_expression(&word);
                arena.insert_new(Permutation::new(residue.clone())?, hash, expression)
            };
            bottom.add_generator(generator, &self.arena)?;
            self.stats.orbit_extensions += 1;
            self.stats.inserted_residues += 1;
            if !self.strong.contains(&generator)
                && !self.strong.contains(&self.arena.inverse(generator))
            {
                self.strong.push(generator);
            }
        }
        if bottom.orbit.len() != target {
            return Err(Error::Verification(
                "local base swap did not reach the known stabilizer order".into(),
            ));
        }
        // The unchanged lower chain is complete; the orbit product proves
        // closure of both new levels without revisiting the rest of the chain.
        self.stats.known_order_early_exits += 1;
        bottom.checked.fill(bottom.orbit.len());
        // The old second level is no longer needed. During a bubble-up it is
        // usually private, so reuse its degree-sized arrays for the new top.
        let mut old_second = std::mem::replace(&mut self.levels[index + 1], Arc::new(bottom));
        let mut allocations = 1;
        let mut top = if let Some(level) = new_top {
            allocations += 1;
            Arc::new(level)
        } else if let Some(level) = Arc::get_mut(&mut old_second) {
            level.reroot_from(&old, b, &self.arena);
            old_second
        } else {
            allocations += 1;
            Arc::new(old.rerooted(b, &self.arena))
        };
        let top_level = Arc::get_mut(&mut top).expect("new or private top level");
        top_level.checked.fill(top_level.orbit.len());
        if grow_caches {
            let unchanged_bytes: usize = self
                .levels
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != index && i != index + 1)
                .map(|(_, level)| level.cache.bytes())
                .sum();
            let budget = self
                .options
                .transversal_cache_bytes
                .saturating_sub(unchanged_bytes);
            top_level.grow_cache(&self.arena, budget);
            let bottom = Arc::get_mut(&mut self.levels[index + 1]).expect("new bottom level");
            bottom.grow_cache(&self.arena, budget.saturating_sub(top_level.cache.bytes()));
            self.stats.peak_transversal_cache_bytes = self
                .stats
                .peak_transversal_cache_bytes
                .max(unchanged_bytes + top_level.cache.bytes() + bottom.cache.bytes());
        }
        self.base.swap(index, index + 1);
        self.levels[index] = top;
        self.stats.level_allocations += allocations;
        self.stats.adjacent_base_swaps += 1;
        Ok(())
    }

    /// Align a preferred prefix by local adjacent exchanges, preserving all
    /// levels outside each exchanged pair. No full-chain SGS resift is needed.
    pub fn rebased(&self, prefix: &[u32]) -> Result<Self> {
        let mut group = self.rebased_raw(prefix)?;
        group.compact_arena()?;
        group.refresh_caches_where(true);
        group.finish_storage()?;
        Ok(group)
    }
    /// [`Self::rebased`] in place, for a caller that replaces its group
    /// anyway (as a search does at every new prefix): nothing is cloned, and
    /// the dense transversal tables of the changed levels are not rebuilt
    /// (sifting walks their trees) unless [`Self::refresh_transversal_caches`]
    /// is called, which pays off before many membership tests.
    /// Every step keeps the chain complete, so after an error (a resource
    /// limit) the group is still a complete chain of the same group whose
    /// base may start with only part of `prefix`.
    pub fn rebase(&mut self, prefix: &[u32]) -> Result<()> {
        if self.base.starts_with(prefix) {
            return Ok(());
        }
        self.rebase_raw(prefix)?;
        self.compact_arena()?;
        self.finish_storage()
    }
    /// Rebuild the dense transversal caches of levels not shared with other
    /// groups, within the construction budget (see [`BuildOptions`]).
    pub fn refresh_transversal_caches(&mut self) -> Result<()> {
        self.refresh_caches_where(true);
        self.finish_storage()
    }
    fn rebased_raw(&self, prefix: &[u32]) -> Result<Self> {
        let mut group = self.clone();
        group.rebase_raw(prefix)?;
        Ok(group)
    }
    fn rebase_raw(&mut self, prefix: &[u32]) -> Result<()> {
        let mut used = vec![false; self.degree];
        for &point in prefix {
            if point as usize >= self.degree {
                return Err(Error::PointOutOfRange {
                    point,
                    degree: self.degree,
                });
            }
            if std::mem::replace(&mut used[point as usize], true) {
                return Err(Error::DuplicateBasePoint(point));
            }
        }
        let common = self
            .base
            .iter()
            .zip(prefix)
            .take_while(|(a, b)| a == b)
            .count();
        if common == prefix.len() {
            return Ok(());
        }
        let group = self;
        let degree = group.degree;
        for (position, &point) in prefix.iter().enumerate().skip(common) {
            // A point of the basic orbit that would travel through several
            // levels is brought to `position` by one conjugation of the tail
            // (see `rebase`). Short moves, and small degrees, keep swaps,
            // which leave the deeper levels (and their sharing) untouched.
            let distance = group
                .base
                .iter()
                .position(|&p| p == point)
                .unwrap_or(group.base.len())
                .saturating_sub(position);
            if distance >= CONJUGATION_DISTANCE
                && degree >= CONJUGATION_DEGREE
                && group
                    .levels
                    .get(position)
                    .is_some_and(|l| l.contains(point))
            {
                group.conjugate_tail(position, point)?;
                continue;
            }
            let mut current = if let Some(i) = group.base.iter().position(|&p| p == point) {
                i
            } else {
                // The terminal stabilizer is trivial, so appending a fixed
                // point preserves completeness before it is bubbled upward.
                group.base.push(point);
                group.levels.push(Arc::new(Level::new(degree, point)));
                group.stats.level_allocations += 1;
                group.base.len() - 1
            };
            while current > position {
                group.swap_adjacent_base(current - 1, false)?;
                current -= 1;
            }
        }
        Ok(())
    }
    pub fn point_stabilizer(&self, point: u32) -> Result<Self> {
        self.pointwise_stabilizer(&[point])
    }
    pub fn pointwise_stabilizer(&self, points: &[u32]) -> Result<Self> {
        if points.is_empty() {
            return Ok(self.clone());
        }
        let mut g = self.rebased_raw(points)?;
        g.strong.retain(|&id| fixes(g.arena.get(id), points));
        g.original = g.strong.clone();
        g.base.drain(..points.len());
        g.levels.drain(..points.len());
        g.refresh_caches_where(true);
        g.finish_storage()?;
        Ok(g)
    }
    /// Exact audit of the chain, independent of how it was built.
    ///
    /// Let `T_i` be the transversal of level `i` (the elements sifting strips)
    /// and `A_i = A_{i+1} T_i` (`A_k = {1}`) the set the levels `i..` accept.
    /// Every level is first checked for its shape (see `audit_level_shape`
    /// and `audit_transversal`): the orbit is a list of distinct points that
    /// matches the membership array, tree edges lead from earlier points, and
    /// each `t_x ∈ T_i` maps `base[i]` to `x`, fixes `base[..i]`, is the
    /// inverse of the row sifting uses, and `t_{base[i]} = 1`. Then elements
    /// of `A_0` have pairwise distinct base images, so `|A_0| = ∏ |orbit_i|`,
    /// and the elements of `A_0` fixing `base[..i]` are exactly `A_i`.
    /// Whether `A_0` is a group is decided in one of two ways
    /// ([`VerificationMethod`]):
    ///
    /// - **Young overgroup.** Let `Y` be the Young subgroup `∏ Sym(Ω_j)` of
    ///   the orbits `Ω_j` of `<generators()>`, or `Y ∩ Alt(n)` when every
    ///   generator is even, chosen so that `|Y|` equals the chain's order. If
    ///   every `t_x` lies in `Y`, then `A_0 ⊆ Y` and `|A_0| = |Y|`, so
    ///   `A_0 = Y` is a group. Cost: one pass over each transversal; no
    ///   Schreier relation is sifted. A correct chain always passes, because
    ///   its `t_x` lie in `<generators()> ⊆ Y`.
    /// - **Schreier closure.** Let `S_i` be the generators of level `i` and
    ///   `U_i = S_i ∪ S_{i+1} ∪ …`. Deepest level first: every `u ∈ U_i`
    ///   fixes `base[..i]`; the orbit of `base[i]` under `<U_i>` is the
    ///   level's orbit; every tree edge lies in `U_i`; and every Schreier
    ///   element `t_x u t_{x^u}^-1` is accepted by `A_{i+1}`. If
    ///   `A_{i+1} = <U_{i+1}>`, the last condition gives `A_i u ⊆ A_i` for
    ///   every `u`, so `A_i ⊇ <U_i>`; the tree words give `A_i ⊆ <U_i>`.
    ///   Checking only `u ∈ S_i` would not do: with `S_0 = {(0 1)}` and
    ///   `S_1 = {(1 2)}` on base `(0, 1)` the accepted set has 4 elements and
    ///   is not a group.
    ///
    /// Finally the level and strong generators and `generators()` must lie in
    /// the group `A_0` and, conversely, `generators()` must generate a group
    /// of the same order (one construction certified by that order), so the
    /// chain describes exactly `<generators()>`.
    pub fn verify(&self) -> Result<VerificationReport> {
        let method = match YoungOvergroup::matching(self) {
            Some(overgroup) => LevelAudit::Overgroup(overgroup),
            None => LevelAudit::Schreier(SchreierAudit::new(self)),
        };
        self.verify_by(method)
    }
    fn verify_by(&self, mut method: LevelAudit) -> Result<VerificationReport> {
        checkpoint()?;
        if self.levels.len() != self.base.len() {
            return Err(Error::Verification("base mismatch".into()));
        }
        let mut scratch = AuditScratch::default();
        for (i, l) in self.levels.iter().enumerate().rev() {
            checkpoint()?;
            self.audit_level_shape(i, l)?;
            if let LevelAudit::Schreier(audit) = &mut method {
                audit.enter_level(self, i, l)?;
            }
            for &point in &l.orbit {
                self.audit_transversal(i, l, point, &mut scratch)?;
                match &mut method {
                    LevelAudit::Overgroup(overgroup) => {
                        if !overgroup.contains(&scratch.transversal, &mut scratch.seen) {
                            return Err(Error::Verification(
                                "transversal outside the Young overgroup".into(),
                            ));
                        }
                    }
                    LevelAudit::Schreier(audit) => {
                        audit.relations_at(self, i, l, point, &scratch.transversal)?;
                    }
                }
            }
        }
        self.audit_generation(&mut scratch.transversal)?;
        let (method, schreier_relations) = match method {
            LevelAudit::Overgroup(_) => (VerificationMethod::YoungOvergroup, 0),
            LevelAudit::Schreier(audit) => (VerificationMethod::SchreierClosure, audit.relations),
        };
        Ok(VerificationReport {
            levels: self.levels.len(),
            schreier_relations,
            order: self.order(),
            method,
        })
    }
    /// The shape of level `i`: its base point, generators fixing
    /// `base[..i]`, an orbit list of distinct points (position `k` holds the
    /// point whose index is `k`) that is exactly the set the level reports as
    /// members, and tree edges from earlier orbit points that map the parent
    /// to the child. Earlier parents make every tree path finite.
    fn audit_level_shape(&self, i: usize, l: &Level) -> Result<()> {
        if l.base != self.base[i] || l.orbit.first() != Some(&l.base) {
            return Err(Error::Verification("base mismatch".into()));
        }
        for &id in &l.generators {
            if !fixes(self.arena.get(id), &self.base[..i]) {
                return Err(Error::Verification(
                    "generator moves an earlier base point".into(),
                ));
            }
        }
        let listed = l
            .orbit
            .iter()
            .enumerate()
            .all(|(k, &point)| l.contains(point) && l.index_at(point) == k);
        let members = (0..self.degree as u32).filter(|&p| l.contains(p)).count();
        if !listed || members != l.orbit.len() {
            return Err(Error::Verification("orbit mismatch".into()));
        }
        for &point in &l.orbit[1..] {
            let parent = l.parent[point as usize];
            if !l.contains(parent)
                || l.index_at(parent) >= l.index_at(point)
                || self.arena.get(l.edge_at(point)).images()[parent as usize] != point
            {
                return Err(Error::Verification("invalid Schreier tree edge".into()));
            }
        }
        Ok(())
    }
    /// Leaves `t_x` in `scratch.transversal` after checking that it maps
    /// `base[i]` to `x`, fixes `base[..i]`, and that stripping it at `x`
    /// gives the identity (so it is the inverse of the row sifting uses, a
    /// bijection, and `t_{base[i]} = 1`).
    fn audit_transversal(
        &self,
        i: usize,
        l: &Level,
        point: u32,
        scratch: &mut AuditScratch,
    ) -> Result<()> {
        l.transversal(
            point,
            &self.arena,
            &mut scratch.transversal,
            &mut scratch.path,
        );
        let t = &scratch.transversal;
        if t[l.base as usize] != point || self.base[..i].iter().any(|&b| t[b as usize] != b) {
            return Err(Error::Verification("invalid transversal".into()));
        }
        scratch.residue.clone_from(t);
        l.strip::<false>(&mut scratch.residue, point, &self.arena);
        if !is_identity(&scratch.residue) {
            return Err(Error::Verification("inverse cache mismatch".into()));
        }
        Ok(())
    }
    /// With `A_0` a group: every level, strong and input generator lies in
    /// it, and `generators()` generate all of it.
    fn audit_generation(&self, images: &mut Vec<u32>) -> Result<()> {
        // Sift directly: `contains` may answer from the cyclic coordinates,
        // which this audit does not cover. A level generator fixes
        // `base[..i]` (shape audit), so lying in `A_0` puts it in `A_i`.
        let level_generators = self.levels.iter().flat_map(|l| &l.generators);
        let members = self
            .generators()
            .chain(self.strong_generators())
            .chain(level_generators.map(|&id| self.arena.get(id)));
        for p in members {
            images.clear();
            images.extend_from_slice(p.images());
            let end = sift::<false>(images, &self.levels, &self.arena, 0);
            if end != self.levels.len() || !is_identity(images) {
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
        // `<generators()> ⊆ A_0` is shown; the orbit product of a chain of
        // `<generators()>` reaches `|A_0|` only if the two groups are equal.
        // The bound `|A_0|` is proved above, so it needs no sampling. (A bound
        // is passed, so this construction never calls `verify`.)
        let order = self.order();
        let generated = Self::bounded(
            self.degree,
            self.generators().cloned().collect(),
            &self.base,
            &order,
            OrderCertificate::Trusted,
        )?;
        if generated.order() != order {
            return Err(Error::Verification(format!(
                "the generators generate a group of order {}, not the chain's {order}",
                generated.order()
            )));
        }
        Ok(())
    }
    /// Whether every order-certified chain is audited by [`Self::verify`] when
    /// it is built: always in debug builds, and in release builds with the
    /// `audit-certificates` feature (of this crate or of the `caylex` facade).
    pub const CERTIFICATES_AUDITED: bool =
        cfg!(any(debug_assertions, feature = "audit-certificates"));

    /// A cheap probabilistic audit of completeness: sift `samples` random
    /// elements of the group generated by the input generators.
    ///
    /// Elements come from the product-replacement walk, deterministic for a
    /// given `seed`. A complete chain accepts every element of the group. If
    /// the chain is incomplete (for instance because an order certificate was
    /// wrong: a user-defined Refiner that breaks equivariance can make a
    /// search over-count), the elements it accepts are the `N` products of
    /// its transversals, fewer than the true order `|G|`, so a uniformly
    /// random element is rejected with probability at least `1 - N/|G|`.
    /// The walk is only approximately uniform, so this is evidence, not a
    /// proof; [`Self::verify`] is the exact check. Cost: one sift per sample
    /// plus a fixed warm-up of the walk. Returns the number of elements
    /// sifted, or `Error::Verification` naming the first rejected one.
    pub fn audit_sample(&self, samples: usize, seed: u64) -> Result<usize> {
        checkpoint()?;
        let generators: Vec<&Permutation> =
            self.original.iter().map(|&id| self.arena.get(id)).collect();
        if generators.is_empty() || samples == 0 {
            return Ok(0);
        }
        let mut state = seed;
        let mut next = move |bound: usize| -> usize {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ (z >> 31)) % bound as u64) as usize
        };
        // Product replacement: slots hold group elements, the accumulator is
        // the sample. Ten slots and fifty warm-up steps are the usual choice.
        let slots = generators.len().max(10);
        let mut pool: Vec<Vec<u32>> = (0..slots)
            .map(|i| generators[i % generators.len()].images().to_vec())
            .collect();
        let mut accumulator: Vec<u32> = (0..self.degree as u32).collect();
        let mut product = vec![0u32; self.degree];
        let mut inverse = vec![0u32; self.degree];
        let mut step = |pool: &mut [Vec<u32>], accumulator: &mut [u32]| {
            let i = next(slots);
            let mut j = next(slots - 1);
            if j >= i {
                j += 1;
            }
            // pool[i] <- pool[i] * pool[j]^(+-1); accumulator <- accumulator * pool[i]
            // (right action: apply the left factor first).
            let factor: &[u32] = if next(2) == 1 {
                for (z, &w) in pool[j].iter().enumerate() {
                    inverse[w as usize] = z as u32;
                }
                &inverse
            } else {
                &pool[j]
            };
            for (out, &y) in product.iter_mut().zip(&pool[i]) {
                *out = factor[y as usize];
            }
            pool[i].copy_from_slice(&product);
            for x in accumulator.iter_mut() {
                *x = pool[i][*x as usize];
            }
        };
        for _ in 0..50 {
            step(&mut pool, &mut accumulator);
        }
        let mut images = Vec::with_capacity(self.degree);
        for sample in 0..samples {
            checkpoint()?;
            step(&mut pool, &mut accumulator);
            images.clear();
            images.extend_from_slice(&accumulator);
            let depth = sift::<false>(&mut images, &self.levels, &self.arena, 0);
            if depth != self.levels.len() || !is_identity(&images) {
                return Err(Error::Verification(format!(
                    "sampled element {sample} of the generated group is rejected: the chain is incomplete"
                )));
            }
        }
        Ok(samples)
    }

    /// Main array payload, including retained transversals; not process RSS.
    pub fn storage_bytes_lower_bound(&self) -> usize {
        self.arena.permutations.len() * self.degree * size_of::<u32>()
            + (self.arena.inverses.len()
                + self.arena.next_in_bucket.len()
                + self.original.len()
                + self.inputs.len()
                + self.strong.len())
                * size_of::<GeneratorId>()
            + self.arena.expressions.len() * size_of::<usize>()
            + self.arena.recipes.len() * size_of::<SlpInstruction>()
            + self.base.len() * size_of::<u32>()
            + self
                .cyclic
                .as_ref()
                .map_or(0, |c| (c.cycle.len() + c.index.len()) * size_of::<u32>())
            + self
                .levels
                .iter()
                .map(|l| {
                    l.cache.bytes()
                        + l.orbit.len() * size_of::<u32>()
                        + l.parent.len() * size_of::<u32>()
                        + (l.index.len() + l.edge.len()) * size_of::<u32>()
                        + (l.generators.len() + l.checked.len()) * size_of::<usize>()
                })
                .sum::<usize>()
    }

    fn filter_ids(&mut self, ids: &[GeneratorId]) -> Result<Vec<GeneratorId>> {
        let generators: Vec<_> = ids.iter().map(|&id| self.arena.get(id).clone()).collect();
        let roots: Vec<_> = ids.iter().map(|id| self.arena.expressions[id.0]).collect();
        let arena = Arc::make_mut(&mut self.arena);
        let reduced = jerrum_with_recipes(self.degree, &generators, &roots, &mut arena.recipes)?;
        let mut result = Vec::with_capacity(reduced.len());
        for (p, expression) in reduced {
            let (hash, existing) = arena.find_images(p.images());
            result.push(existing.unwrap_or_else(|| arena.insert_new(p, hash, expression)));
        }
        self.stats.jerrum_filters += 1;
        self.stats.generators_removed += ids.len().saturating_sub(result.len()) as u64;
        Ok(result)
    }
    fn finish_storage(&mut self) -> Result<()> {
        checkpoint()?;
        // Reduce complete level subgroups independently. Products retain their
        // input SLP lineage. Rebuild only oversized levels, never the chain.
        for i in 0..self.levels.len() {
            if self.levels[i].generators.len() > self.degree.saturating_sub(i + 1) {
                let ids = self.levels[i].generators.clone();
                let ids = self.filter_ids(&ids)?;
                let mut level = Level::new(self.degree, self.base[i]);
                for id in ids {
                    level.add_generator(id, &self.arena)?;
                }
                if level.orbit.len() != self.levels[i].orbit.len() {
                    return Err(Error::Verification("filter changed the level orbit".into()));
                }
                level.checked.fill(level.orbit.len());
                self.levels[i] = Arc::new(level);
                self.stats.level_allocations += 1;
            }
        }
        // A base swap may retire generators. All surviving tree edge labels
        // belong to the level generating lists, including inverse orientations.
        // Deeper levels repeat their ancestors' generators, so mark arena
        // ids instead of searching the list (O(levels * generators) total).
        self.strong.clear();
        let mut seen = vec![false; self.arena.permutations.len()];
        for level in &self.levels {
            for &id in &level.generators {
                let inverse = self.arena.inverse(id);
                if !seen[id.0] && !seen[inverse.0] {
                    seen[id.0] = true;
                    self.strong.push(id);
                }
            }
        }
        for level in &mut self.levels {
            checkpoint()?;
            if !level.cache.forward.is_empty() {
                Arc::make_mut(level).compact_cache();
            }
        }
        self.cyclic = None;
        if self.degree > 1
            && self
                .levels
                .first()
                .is_some_and(|l| l.orbit.len() == self.degree)
            && self.levels.iter().skip(1).all(|l| l.orbit.len() == 1)
        {
            let root = &self.levels[0];
            let try_cycle = |images: &[u32]| -> Option<RegularCyclic> {
                let mut cycle = Vec::with_capacity(self.degree);
                let mut index = vec![0; self.degree];
                let mut point = 0;
                while cycle.len() < self.degree {
                    index[point as usize] = cycle.len() as u32;
                    cycle.push(point);
                    point = images[point as usize];
                    if point == 0 {
                        break;
                    }
                }
                if cycle.len() != self.degree || point != 0 {
                    return None;
                }
                let rc = RegularCyclic { cycle, index };
                root.generators
                    .iter()
                    .all(|&id| rc.contains(self.arena.get(id)))
                    .then_some(rc)
            };
            self.cyclic = root
                .generators
                .iter()
                .find_map(|&id| try_cycle(self.arena.get(id).images()))
                .or_else(|| {
                    if self.degree > 256 {
                        return None;
                    }
                    let mut trans = Vec::with_capacity(self.degree);
                    let mut path = Vec::new();
                    for &pt in &root.orbit {
                        if pt == root.base {
                            continue;
                        }
                        root.transversal(pt, &self.arena, &mut trans, &mut path);
                        if let Some(rc) = try_cycle(&trans) {
                            return Some(rc);
                        }
                    }
                    None
                });
        }
        Ok(())
    }
    pub fn retained_transversal_bytes(&self) -> usize {
        self.levels.iter().map(|l| l.cache.bytes()).sum()
    }
    /// Full orbit decomposition, with points and orbits in least-point order.
    pub fn orbits(&self) -> Vec<Vec<u32>> {
        let labels = self.stabilizer_orbit_labels(0).expect("valid root level");
        let mut orbits = vec![vec![]; labels.iter().max().map_or(0, |&x| x as usize + 1)];
        for (point, &label) in labels.iter().enumerate() {
            orbits[label as usize].push(point as u32);
        }
        orbits
    }
    /// True for a nonempty domain with exactly one orbit.
    pub fn is_transitive(&self) -> bool {
        self.degree == 1
            || self
                .levels
                .first()
                .is_some_and(|l| l.orbit.len() == self.degree)
    }
    /// The normalizer in Sym(n) of a regular cyclic action is its holomorph:
    /// x -> a*x+b in cycle coordinates, with gcd(a,n)=1. None means this
    /// representation is unavailable, rather than that the group is not cyclic.
    pub fn regular_cyclic_normalizer(&self) -> Result<Option<Self>> {
        let Some(coordinates) = &self.cyclic else {
            return Ok(None);
        };
        let n = self.degree;
        let image = |a: usize, b: usize| -> Result<Permutation> {
            let mut images = vec![0; n];
            for i in 0..n {
                let j = ((a as u64 * i as u64 + b as u64) % n as u64) as usize;
                images[coordinates.cycle[i] as usize] = coordinates.cycle[j];
            }
            Permutation::new(images)
        };
        let mut generators = vec![image(1, 1)?];
        let mut known = vec![false; n];
        known[1] = true;
        let mut units = vec![1usize];
        for a in 2..n {
            if known[a] {
                continue;
            }
            let (mut x, mut y) = (a, n);
            while y != 0 {
                (x, y) = (y, x % y);
            }
            if x != 1 {
                continue;
            }
            generators.push(image(a, 0)?);
            // Extend the multiplicative subgroup already generated. Only add
            // multipliers that are not generated by earlier ones.
            let mut head = 0;
            while head < units.len() {
                let value = (units[head] as u64 * a as u64 % n as u64) as usize;
                if !known[value] {
                    known[value] = true;
                    units.push(value);
                }
                head += 1;
            }
        }
        Ok(Some(Self::with_base_and_options(
            n,
            generators,
            &[coordinates.cycle[0], coordinates.cycle[1]],
            self.options,
        )?))
    }
    /// Exact orbit labels for the pointwise stabilizer at an existing level.
    /// The normalizer in `Sym(n)` of a regular elementary abelian `p`-group of
    /// rank `d >= 2`, constructed directly as `AGL(d, p)`.
    ///
    /// The normalizer in the symmetric group of a regular group `H` is its
    /// holomorph `H x| Aut(H)`, the point stabilizer acting on `H` (identified
    /// with the points) as `Aut(H)`. For `H = (C_p)^d` this is the affine
    /// group: identify the points with `F_p^d` by `v -> 0^{t_v}`; then `H`
    /// is the group of translations and the stabilizer of `0` is `GL(d, p)`.
    ///
    /// Returns `None` unless every hypothesis is verified exactly: the action
    /// is regular (transitive of order `n`), the generators commute and have
    /// order `p`, and `n = p^d` with `d >= 2`. Rank 1 belongs to
    /// [`PermutationGroup::regular_cyclic_normalizer`]. `None` is also
    /// returned when the `d^2` generators would be unreasonably large.
    ///
    /// The generators are strong for the base `0, e_1, .., e_d`: the matrices
    /// fixing `e_1..e_{k-1}` are those whose first `k-1` rows are unit rows,
    /// generated by the transvections and scalings of the later rows. The
    /// chain is certified by `|AGL(d,p)| = p^d * prod_i (p^d - p^i)`.
    pub fn regular_elementary_abelian_normalizer(&self) -> Result<Option<Self>> {
        let n = self.degree;
        if n < 4 || self.order().to_u128() != Some(n as u128) || !self.is_transitive() {
            return Ok(None);
        }
        let p = (2..=n).find(|q| n % q == 0).expect("n >= 4 has a divisor");
        let mut d = 0usize;
        let mut power = 1usize;
        while power < n {
            power *= p;
            d += 1;
        }
        if power != n || d < 2 || d.saturating_mul(d).saturating_mul(n) > 1 << 24 {
            return Ok(None);
        }
        if !self.is_abelian() {
            return Ok(None);
        }
        // Order p: in a regular action every cycle of g has the order of g.
        for g in self.generators() {
            let images = g.images();
            let mut point = images[0];
            for _ in 1..p {
                point = images[point as usize];
            }
            if point != 0 || images[0] == 0 {
                return Ok(None);
            }
        }
        checkpoint()?;
        // Coordinates: the point 0^{h_1^{a_1} .. h_d^{a_d}} has code
        // sum a_i p^i, for a basis h_1..h_d picked from the generators.
        let mut code = vec![u32::MAX; n];
        let mut point_of = vec![0u32; n];
        code[0] = 0;
        let mut span = vec![0u32];
        let mut translations = Vec::with_capacity(d);
        let mut step = 1u32;
        for g in self.generators() {
            let images = g.images();
            if code[images[0] as usize] != u32::MAX {
                continue; // already in the span of the earlier basis elements
            }
            for index in 0..span.len() {
                let start = span[index];
                let mut point = start;
                for k in 1..p as u32 {
                    point = images[point as usize];
                    code[point as usize] = code[start as usize] + k * step;
                    span.push(point);
                }
            }
            translations.push(g.clone());
            step *= p as u32;
        }
        if span.len() != n || translations.len() != d {
            return Ok(None);
        }
        for (point, &c) in code.iter().enumerate() {
            point_of[c as usize] = point as u32;
        }
        let powers: Vec<u32> = (0..d).map(|i| (p as u32).pow(i as u32)).collect();
        // point(v) -> point(f(v)) for a linear map f given on codes.
        let linear = |f: &dyn Fn(u32) -> u32| -> Result<Permutation> {
            let mut images = vec![0u32; n];
            for point in 0..n {
                images[point] = point_of[f(code[point]) as usize];
            }
            Permutation::new(images)
        };
        let p32 = p as u32;
        let mut generators = translations;
        for i in 0..d {
            checkpoint()?;
            for j in 0..d {
                if i != j {
                    // Transvection: add coordinate i to coordinate j.
                    generators.push(linear(&|v| {
                        let (a, b) = (v / powers[i] % p32, v / powers[j] % p32);
                        v - b * powers[j] + (a + b) % p32 * powers[j]
                    })?);
                }
            }
        }
        if p > 2 {
            // A primitive root: its powers p-1 over each prime factor differ from 1.
            let power_mod = |mut base: u64, mut exponent: u64| {
                let mut result = 1u64;
                while exponent > 0 {
                    if exponent & 1 == 1 {
                        result = result * base % p as u64;
                    }
                    base = base * base % p as u64;
                    exponent >>= 1;
                }
                result
            };
            let root = (2..p as u64)
                .find(|&w| {
                    (2..p as u64)
                        .filter(|q| (p as u64 - 1) % q == 0)
                        .all(|q| power_mod(w, (p as u64 - 1) / q) != 1)
                })
                .expect("a prime has a primitive root") as u32;
            for &unit in &powers {
                // Scale one coordinate by the primitive root.
                generators.push(linear(&|v| {
                    let a = v / unit % p32;
                    v - a * unit + a * root % p32 * unit
                })?);
            }
        }
        let mut order = GroupOrder::one();
        order.multiply(n as u32);
        for &q in &powers {
            order.multiply(n as u32 - q);
        }
        let mut base = vec![0u32];
        base.extend(powers.iter().map(|&q| point_of[q as usize]));
        // |AGL(d, p)| is a theorem, not a count.
        Ok(Some(Self::with_base_and_exact_order_from(
            n,
            generators,
            &base,
            Some(&order),
            OrderCertificate::Trusted,
        )?))
    }
    /// Orbits of the pointwise stabilizer at `depth` as a union-find forest
    /// over the points (`find` gives a root), with the size of each root's
    /// orbit. One union per generator image: `O(|S| n α(n))`.
    fn stabilizer_orbit_forest(&self, depth: usize) -> Result<(Vec<usize>, Vec<usize>)> {
        if depth > self.levels.len() {
            return Err(Error::InvalidConstraint(
                "stabilizer depth exceeds base".into(),
            ));
        }
        let mut parent: Vec<_> = (0..self.degree).collect();
        let mut sizes = vec![1usize; self.degree];
        if let Some(level) = self.levels.get(depth) {
            for &id in &level.generators {
                for (a, &b) in self.arena.get(id).images().iter().enumerate() {
                    let mut x = find_root(&mut parent, a);
                    let mut y = find_root(&mut parent, b as usize);
                    if x == y {
                        continue;
                    }
                    if sizes[x] < sizes[y] {
                        std::mem::swap(&mut x, &mut y);
                    }
                    parent[y] = x;
                    sizes[x] += sizes[y];
                }
            }
        }
        Ok((parent, sizes))
    }

    /// Orbit labels of the pointwise stabilizer at `depth`, numbered by least point.
    pub fn stabilizer_orbit_labels(&self, depth: usize) -> Result<Vec<u32>> {
        let (mut parent, _) = self.stabilizer_orbit_forest(depth)?;
        let mut labels = vec![u32::MAX; self.degree];
        let mut next = 0;
        Ok((0..self.degree)
            .map(|v| {
                let r = find_root(&mut parent, v);
                if labels[r] == u32::MAX {
                    labels[r] = next;
                    next += 1;
                }
                labels[r]
            })
            .collect())
    }

    /// Exact orbit sizes for each point under the pointwise stabilizer at `depth`.
    pub fn stabilizer_orbit_sizes(&self, depth: usize) -> Result<Vec<u32>> {
        let (mut parent, sizes) = self.stabilizer_orbit_forest(depth)?;
        Ok((0..self.degree)
            .map(|v| sizes[find_root(&mut parent, v)] as u32)
            .collect())
    }

    /// Orbit length of `base()[depth]` at `depth`, or 1 if `depth >= levels.len()`.
    pub fn level_orbit_size(&self, depth: usize) -> usize {
        self.levels.get(depth).map_or(1, |l| l.orbit.len())
    }

    /// True if the pointwise stabilizer at `depth` has at least one generator.
    pub fn has_stabilizer_generators(&self, depth: usize) -> bool {
        self.levels
            .get(depth)
            .is_some_and(|l| !l.generators.is_empty())
    }

    /// Factor `p` into a word over `strong_generators()`, using 1-based signed
    /// indices (`+k` for `strong_generators()[k - 1]`, `-k` for its inverse).
    /// Returns `Ok(None)` if `p` is not in the group.
    pub fn factorize(&self, p: &Permutation) -> Result<Option<Vec<isize>>> {
        checkpoint()?;
        self.validate_permutation(p)?;
        if p.is_identity() {
            checkpoint()?;
            return Ok(Some(vec![]));
        }
        let mut images = p.images().to_vec();
        let mut level_words: Vec<Vec<GeneratorId>> = Vec::with_capacity(self.levels.len());
        for level in &self.levels {
            checkpoint()?;
            let point = images[level.base as usize];
            if !level.contains(point) {
                return Ok(None);
            }
            let mut path = Vec::new();
            let mut cur = point;
            while cur != level.base {
                checkpoint()?;
                let id = level.edge_at(cur);
                path.push(id);
                multiply_images(&mut images, self.arena.get(self.arena.inverse(id)));
                cur = level.parent[cur as usize];
            }
            path.reverse();
            level_words.push(path);
        }
        checkpoint()?;
        if !is_identity(&images) {
            return Ok(None);
        }
        let mut word: Vec<isize> = Vec::new();
        for path in level_words.into_iter().rev() {
            checkpoint()?;
            for id in path {
                let lit = if let Some(idx) = self.strong.iter().position(|&s| s == id) {
                    (idx as isize) + 1
                } else if let Some(idx) = self
                    .strong
                    .iter()
                    .position(|&s| self.arena.inverse(s) == id)
                {
                    -((idx as isize) + 1)
                } else {
                    return Err(Error::Verification(
                        "Schreier tree edge missing from strong generating set".into(),
                    ));
                };
                if word.last().copied() == Some(-lit) {
                    word.pop();
                } else {
                    word.push(lit);
                }
            }
        }
        checkpoint()?;
        Ok(Some(word))
    }

    /// Construct a shared expression over `input_generators()`, or None for a
    /// nonmember. Unlike `factorize`, indices refer to the original input order.
    pub fn factorize_in_input_generators(
        &self,
        p: &Permutation,
    ) -> Result<Option<InputGeneratorSlp>> {
        let Some(word) = self.factorize(p)? else {
            return Ok(None);
        };
        let mut roots = Vec::with_capacity(word.len());
        for lit in word {
            let id = self.strong[lit.unsigned_abs() - 1];
            let id = if lit < 0 { self.arena.inverse(id) } else { id };
            roots.push(self.arena.expressions[id.0]);
        }
        let slp = InputGeneratorSlp::extract_chain(
            &self.arena.recipes,
            &roots,
            self.degree,
            self.inputs.len(),
        )?;
        checkpoint()?;
        Ok(Some(slp))
    }

    /// Evaluate an `InputGeneratorSlp` against this group's `input_generators()`.
    pub fn evaluate_input_slp(&self, slp: &InputGeneratorSlp) -> Result<Permutation> {
        let inputs: Vec<Permutation> = self.input_generators().cloned().collect();
        slp.evaluate(&inputs)
    }

    /// Reduce this group's generating set to at most `degree - 1` generators
    /// via Jerrum's acyclic forest filter while preserving the generated group.
    pub fn jerrum_reduced_generators(&self) -> Result<Vec<Permutation>> {
        let gens: Vec<Permutation> = self.strong_generators().cloned().collect();
        jerrum_filter(self.degree, &gens)
    }

    /// Construct the right coset `self * representative`.
    pub fn right_coset(&self, representative: Permutation) -> Result<RightCoset> {
        RightCoset::new(self.clone(), representative)
    }

    /// Evaluate a 1-based signed word over `strong_generators()`.
    pub fn evaluate_word(&self, word: &[isize]) -> Result<Permutation> {
        checkpoint()?;
        let mut images: Vec<u32> = (0..self.degree as u32).collect();
        for (i, &lit) in word.iter().enumerate() {
            if i % 256 == 0 {
                checkpoint()?;
            }
            let idx = lit
                .checked_abs()
                .and_then(|v| usize::try_from(v).ok())
                .filter(|&v| v >= 1 && v <= self.strong.len())
                .ok_or_else(|| {
                    Error::InvalidConstraint("generator word index out of range".into())
                })?
                - 1;
            let id = if lit > 0 {
                self.strong[idx]
            } else {
                self.arena.inverse(self.strong[idx])
            };
            multiply_images(&mut images, self.arena.get(id));
        }
        let result = Permutation::new(images)?;
        checkpoint()?;
        Ok(result)
    }

    /// Compute the lexicographically smallest image of `tuple` under this group
    /// and a group element mapping `tuple` to that canonical image.
    pub fn canonical_tuple(&self, tuple: &[u32]) -> Result<(Vec<u32>, Permutation)> {
        checkpoint()?;
        for (i, &point) in tuple.iter().enumerate() {
            if i % 256 == 0 {
                checkpoint()?;
            }
            if point as usize >= self.degree {
                return Err(Error::PointOutOfRange {
                    point,
                    degree: self.degree,
                });
            }
        }
        let mut witness: Vec<u32> = (0..self.degree as u32).collect();
        let mut current = self.clone();
        let mut fixed_prefix: Vec<u32> = Vec::with_capacity(tuple.len());
        let mut canonical = Vec::with_capacity(tuple.len());
        let mut trans = Vec::with_capacity(self.degree);
        let mut path = Vec::new();
        for (idx, &point) in tuple.iter().enumerate() {
            if idx % 256 == 0 {
                checkpoint()?;
            }
            let cur_pt = witness[point as usize];
            if fixed_prefix.contains(&cur_pt) {
                canonical.push(cur_pt);
                continue;
            }
            let depth = fixed_prefix.len();
            let Some(stab_level) = current.levels.get(depth) else {
                fixed_prefix.push(cur_pt);
                canonical.push(cur_pt);
                continue;
            };
            if stab_level.generators.is_empty() {
                fixed_prefix.push(cur_pt);
                canonical.push(cur_pt);
                continue;
            }
            let mut orbit_level = Level::new(self.degree, cur_pt);
            for &id in &stab_level.generators {
                orbit_level.add_generator(id, &current.arena)?;
            }
            let min_pt = *orbit_level.orbit.iter().min().expect("nonempty orbit");
            if min_pt != cur_pt {
                orbit_level.transversal(min_pt, &current.arena, &mut trans, &mut path);
                let step = Permutation::new(trans.clone())?;
                multiply_images(&mut witness, &step);
            }
            fixed_prefix.push(min_pt);
            canonical.push(min_pt);
            if idx + 1 < tuple.len() {
                current.rebase(&fixed_prefix)?;
            }
        }
        let witness = Permutation::new(witness)?;
        checkpoint()?;
        Ok((canonical, witness))
    }
    /// Enumerate the whole group only if its exact order is at most `limit`.
    /// Never return a truncated enumeration as a complete result.
    pub fn elements(&self, limit: usize) -> Result<Option<Vec<Permutation>>> {
        checkpoint()?;
        if self
            .order()
            .to_u128()
            .is_none_or(|order| order > limit as u128)
        {
            return Ok(None);
        }
        let mut elements = vec![Permutation::identity(self.degree)?];
        let mut representative = Vec::new();
        let mut word = Vec::new();
        for level in self.levels.iter().rev() {
            checkpoint()?;
            let mut next = Vec::with_capacity(elements.len() * level.orbit.len());
            for &point in &level.orbit {
                checkpoint()?;
                level.transversal(point, &self.arena, &mut representative, &mut word);
                let representative = Permutation::new(representative.clone())?;
                for (i, element) in elements.iter().enumerate() {
                    if i % 256 == 0 {
                        checkpoint()?;
                    }
                    next.push(element.compose(&representative)?);
                }
            }
            elements = next;
        }
        checkpoint()?;
        Ok(Some(elements))
    }

    /// True if this group contains only the identity permutation.
    pub fn is_trivial(&self) -> bool {
        // A preferred base may retain singleton levels even for the identity
        // group. The complete SGS contains only nonidentity generators.
        self.strong.is_empty()
    }

    /// True if all generators commute pairwise.
    pub fn is_abelian(&self) -> bool {
        for (i, &a_id) in self.original.iter().enumerate() {
            let a = self.arena.get(a_id).images();
            for &b_id in &self.original[i + 1..] {
                let b = self.arena.get(b_id).images();
                if (0..self.degree).any(|x| b[a[x] as usize] != a[b[x] as usize]) {
                    return false;
                }
            }
        }
        true
    }

    /// True if every generator is an even permutation (`self <= Alt(n)`).
    pub fn is_even(&self) -> bool {
        self.generators().all(Permutation::is_even)
    }

    /// Exact degree of transitivity `k` (`0` if intransitive, `n` for `Sym(n)`).
    pub fn transitivity(&self) -> Result<usize> {
        let n = self.degree;
        if n == 0 || !self.is_transitive() {
            return Ok(0);
        }
        if n == 1 {
            return Ok(1);
        }
        let mut current = self.clone();
        let mut prefix = Vec::with_capacity(n);
        for k in 0..n {
            prefix.push(k as u32);
            current.rebase(&prefix)?;
            let orb_len = current
                .levels
                .get(k)
                .filter(|l| l.base == k as u32)
                .map_or(1, |l| l.orbit.len());
            if orb_len != n - k {
                return Ok(k);
            }
        }
        Ok(n)
    }

    /// Check whether `self` is a subgroup of `ambient`.
    pub fn is_subgroup_of(&self, ambient: &Self) -> Result<bool> {
        if self.degree != ambient.degree {
            return Err(Error::DegreeMismatch {
                expected: ambient.degree,
                actual: self.degree,
            });
        }
        let mut ws = MembershipWorkspace::default();
        for g in self.generators() {
            if !ambient.contains_with_workspace(g, &mut ws)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lagrange index `[self : subgroup] = |self| / |subgroup|`, or `None` if
    /// `subgroup` is not contained in `self`.
    pub fn index_of(&self, subgroup: &Self) -> Result<Option<GroupOrder>> {
        if !subgroup.is_subgroup_of(self)? {
            return Ok(None);
        }
        Ok(self.order().div_exact(&subgroup.order()))
    }

    /// Check whether `subgroup` is a normal subgroup of `self` (`subgroup <| self`).
    pub fn is_normal(&self, subgroup: &Self) -> Result<bool> {
        if !subgroup.is_subgroup_of(self)? {
            return Ok(false);
        }
        let mut ws = MembershipWorkspace::default();
        for g in self.generators() {
            for h in subgroup.generators() {
                let conj = h.conjugate_by(g)?;
                if !subgroup.contains_with_workspace(&conj, &mut ws)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Smallest normal subgroup of `<self, subgroup>` containing `subgroup`.
    pub fn normal_closure(&self, subgroup: &Self) -> Result<Self> {
        if self.degree != subgroup.degree {
            return Err(Error::DegreeMismatch {
                expected: self.degree,
                actual: subgroup.degree,
            });
        }
        let seeds: Vec<Permutation> = subgroup.generators().cloned().collect();
        let mut closure = Self::new(self.degree, seeds.clone())?;
        if closure.is_trivial() || self.is_trivial() {
            return Ok(closure);
        }
        let mut conjugators: Vec<Permutation> = Vec::with_capacity(self.original.len() * 2);
        for &id in &self.original {
            conjugators.push(self.arena.get(id).clone());
            let inv_id = self.arena.inverse(id);
            if inv_id != id {
                conjugators.push(self.arena.get(inv_id).clone());
            }
        }
        let mut queue: std::collections::VecDeque<Permutation> = seeds.into_iter().collect();
        while let Some(h) = queue.pop_front() {
            for g in &conjugators {
                let conj = h.conjugate_by(g)?;
                if !conj.is_identity() && closure.adjoin_generator(conj.clone())? {
                    if closure.order() == self.order() && self.is_subgroup_of(&closure)? {
                        return Ok(closure);
                    }
                    queue.push_back(conj);
                }
            }
        }
        Ok(closure)
    }

    /// Commutator subgroup `[self, other]` generated by all `[g, h]` and closed
    /// under conjugation by `<self, other>`.
    pub fn commutator_subgroup(&self, other: &Self) -> Result<Self> {
        if self.degree != other.degree {
            return Err(Error::DegreeMismatch {
                expected: self.degree,
                actual: other.degree,
            });
        }
        let mut comm_gens = Vec::new();
        for g in self.generators() {
            for h in other.generators() {
                let c = g.commutator(h)?;
                if !c.is_identity() {
                    comm_gens.push(c);
                }
            }
        }
        let base_comm = Self::new(self.degree, comm_gens)?;
        if base_comm.is_trivial() {
            return Ok(base_comm);
        }
        let mut ambient = self.clone();
        for h in other.generators() {
            ambient.adjoin_generator(h.clone())?;
        }
        ambient.normal_closure(&base_comm)
    }

    /// Derived subgroup `[G, G]`.
    pub fn derived_subgroup(&self) -> Result<Self> {
        if self.is_abelian() {
            return Self::new(self.degree, vec![]);
        }
        let gens: Vec<&Permutation> = self.generators().collect();
        let mut comm_gens = Vec::new();
        for (i, &g) in gens.iter().enumerate() {
            for &h in &gens[i + 1..] {
                let c = g.commutator(h)?;
                if !c.is_identity() {
                    comm_gens.push(c);
                }
            }
        }
        let base_comm = Self::new(self.degree, comm_gens)?;
        self.normal_closure(&base_comm)
    }

    /// Derived series `G = G^(0) > G^(1) > ... > G^(k)` terminating when trivial or perfect.
    pub fn derived_series(&self) -> Result<Vec<Self>> {
        let mut series = vec![self.clone()];
        loop {
            let cur = series.last().unwrap();
            if cur.is_trivial() {
                break;
            }
            let next = cur.derived_subgroup()?;
            if next.order() == cur.order() {
                break;
            }
            series.push(next);
        }
        Ok(series)
    }

    /// True if the derived series reaches the trivial subgroup.
    pub fn is_solvable(&self) -> Result<bool> {
        let series = self.derived_series()?;
        Ok(series.last().unwrap().is_trivial())
    }

    /// Lower central series `G = L_0 > L_1 = [G, L_0] > ...` terminating when trivial or stationary.
    pub fn lower_central_series(&self) -> Result<Vec<Self>> {
        let mut series = vec![self.clone()];
        loop {
            let cur = series.last().unwrap();
            if cur.is_trivial() {
                break;
            }
            let next = self.commutator_subgroup(cur)?;
            if next.order() == cur.order() {
                break;
            }
            series.push(next);
        }
        Ok(series)
    }

    /// True if the lower central series reaches the trivial subgroup.
    pub fn is_nilpotent(&self) -> Result<bool> {
        let series = self.lower_central_series()?;
        Ok(series.last().unwrap().is_trivial())
    }

    /// Compute all minimal non-trivial block systems of a transitive group using
    /// Atkinson's algorithm. Each returned block system is a canonical block-label
    /// vector of length `degree` (with `block[0] == 0`). Returns an empty vector
    /// if the group is intransitive or primitive.
    pub fn minimal_block_systems(&self) -> Result<Vec<Vec<u32>>> {
        checkpoint()?;
        let n = self.degree;
        if n <= 2 || !self.is_transitive() {
            return Ok(Vec::new());
        }
        let find = find_root;
        let gens: Vec<&[u32]> = self.generators().map(Permutation::images).collect();
        let mut zero_blocks: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();
        let mut parent = vec![0usize; n];
        let mut size = vec![1usize; n];
        let mut queue = Vec::with_capacity(n);
        // If g fixes 0 and maps alpha to beta, the congruence generated by
        // (0,beta) is the image under g of the one generated by (0,alpha).
        // A congruence is G-invariant, so the two are equal: one point per
        // orbit of the stabilizer of 0 produces every congruence. A regular
        // group has n-1 such orbits and gains nothing; a 2-transitive group
        // has one.
        let suborbits = if self.base.first() == Some(&0) {
            self.stabilizer_orbit_labels(1)?
        } else {
            self.rebased(&[0])?.stabilizer_orbit_labels(1)?
        };
        let mut seen_suborbit = vec![false; n];
        seen_suborbit[suborbits[0] as usize] = true;

        for alpha in 1..n {
            checkpoint()?;
            if std::mem::replace(&mut seen_suborbit[suborbits[alpha] as usize], true) {
                continue;
            }
            // Containment in a previously found block does not imply the
            // same minimal congruence. E.g. in C12, (0,2) generates a block
            // of size 6, while (0,4) generates a strictly smaller one of size 3.
            for i in 0..n {
                parent[i] = i;
                size[i] = 1;
            }
            queue.clear();
            parent[alpha] = 0;
            size[0] = 2;
            queue.push((0usize, alpha));
            let mut collapsed = false;
            while let Some((u, v)) = queue.pop() {
                checkpoint()?;
                for &g in &gens {
                    let gu = g[u] as usize;
                    let gv = g[v] as usize;
                    let ru = find(&mut parent, gu);
                    let rv = find(&mut parent, gv);
                    if ru != rv {
                        let (keep, drop) = if ru < rv { (ru, rv) } else { (rv, ru) };
                        parent[drop] = keep;
                        size[keep] += size[drop];
                        if size[keep] == n {
                            collapsed = true;
                            break;
                        }
                        queue.push((gu, gv));
                    }
                }
                if collapsed {
                    break;
                }
            }
            if collapsed {
                continue;
            }
            let mut zblock = Vec::with_capacity(size[0]);
            let mut ids = vec![u32::MAX; n];
            let mut next_id = 0u32;
            let mut labeling = Vec::with_capacity(n);
            for v in 0..n {
                let r = find(&mut parent, v);
                if r == 0 {
                    zblock.push(v as u32);
                }
                if ids[r] == u32::MAX {
                    ids[r] = next_id;
                    next_id += 1;
                }
                labeling.push(ids[r]);
            }
            zero_blocks.push((zblock, labeling));
        }
        let mut minimal = Vec::new();
        for (i, (zb_i, labels_i)) in zero_blocks.iter().enumerate() {
            let strictly_contains_other = zero_blocks.iter().enumerate().any(|(j, (zb_j, _))| {
                i != j
                    && zb_j.len() < zb_i.len()
                    && zb_j.iter().all(|x| zb_i.binary_search(x).is_ok())
            });
            if !strictly_contains_other {
                minimal.push(labels_i.clone());
            }
        }
        minimal.sort_unstable();
        minimal.dedup();
        checkpoint()?;
        Ok(minimal)
    }

    /// True if the group acts primitively on `0..degree`.
    pub fn is_primitive(&self) -> Result<bool> {
        if self.degree == 0 {
            return Ok(false);
        }
        if !self.is_transitive() {
            return Ok(false);
        }
        Ok(self.minimal_block_systems()?.is_empty())
    }
}

/// Caller-owned partial-image sifting against one frozen, aligned BSGS.
/// The set of extensions after d assignments is G_d * representative.
pub struct PrefixSifter {
    group: PermutationGroup,
    path: Vec<u32>,
    images: Vec<Vec<u32>>,
    inverses: Vec<Vec<u32>>,
    transversal: Vec<u32>,
    word: Vec<GeneratorId>,
}
impl PrefixSifter {
    pub fn new(group: PermutationGroup) -> Self {
        let identity: Vec<_> = (0..group.degree as u32).collect();
        Self {
            group,
            path: vec![],
            images: vec![identity.clone()],
            inverses: vec![identity],
            transversal: vec![],
            word: vec![],
        }
    }
    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }
    pub fn set_images(&mut self, targets: &[u32]) -> Result<bool> {
        // This routine does not enter/leave resource scopes or call user
        // refiners. The thread-local active state is stable until it returns.
        let guarded = caylex_core::resources::budget_active();
        if guarded {
            checkpoint()?;
        }
        if targets.len() > self.group.base.len() {
            return Err(Error::InvalidConstraint(
                "partial image list exceeds aligned base".into(),
            ));
        }
        let common = self
            .path
            .iter()
            .zip(targets)
            .take_while(|(a, b)| a == b)
            .count();
        self.path.truncate(common);
        for (i, &target) in targets[common..].iter().enumerate() {
            if guarded && i != 0 && i % 256 == 0 {
                checkpoint()?;
            }
            if target as usize >= self.group.degree {
                return Err(Error::PointOutOfRange {
                    point: target,
                    degree: self.group.degree,
                });
            }
            let depth = self.path.len();
            let point = self.inverses[depth][target as usize];
            let level = &self.group.levels[depth];
            if !level.contains(point) {
                return Ok(false);
            }
            if self.images.len() <= depth + 1 {
                self.images.push(vec![0; self.group.degree]);
                self.inverses.push(vec![0; self.group.degree]);
            }
            if point == level.base {
                let (head_img, tail_img) = self.images.split_at_mut(depth + 1);
                tail_img[0].copy_from_slice(&head_img[depth]);
                let (head_inv, tail_inv) = self.inverses.split_at_mut(depth + 1);
                tail_inv[0].copy_from_slice(&head_inv[depth]);
            } else if let Some(cyclic) = self.group.cyclic.as_ref().filter(|_| depth == 0) {
                // A regular action has a unique element taking the base
                // to point. In cyclic coordinates it is a translation;
                // construct it in O(n), independent of Schreier tree depth.
                // At depth zero the previous representative is identity.
                let n = self.group.degree;
                let shift = (cyclic.index[point as usize] as usize + n
                    - cyclic.index[level.base as usize] as usize)
                    % n;
                for (&x, &image) in cyclic.cycle[..n - shift]
                    .iter()
                    .zip(&cyclic.cycle[shift..])
                    .chain(cyclic.cycle[n - shift..].iter().zip(&cyclic.cycle[..shift]))
                {
                    self.images[1][x as usize] = image;
                    self.inverses[1][image as usize] = x;
                }
            } else {
                level.transversal(
                    point,
                    &self.group.arena,
                    &mut self.transversal,
                    &mut self.word,
                );
                for x in 0..self.group.degree {
                    let image = self.images[depth][self.transversal[x] as usize];
                    self.images[depth + 1][x] = image;
                    self.inverses[depth + 1][image as usize] = x as u32;
                }
            }
            self.path.push(target);
        }
        if guarded {
            checkpoint()?;
        }
        Ok(true)
    }
    pub fn representative(&self) -> &[u32] {
        &self.images[self.path.len()]
    }
    pub fn inverse_representative(&self) -> &[u32] {
        &self.inverses[self.path.len()]
    }
    pub fn level_orbit_len(&self, depth: usize) -> usize {
        self.group.levels.get(depth).map_or(0, |l| l.orbit.len())
    }
    pub fn allows_next(&self, target: u32) -> bool {
        if target as usize >= self.group.degree {
            return false;
        }
        let depth = self.path.len();
        self.group
            .levels
            .get(depth)
            .is_some_and(|l| l.contains(self.inverses[depth][target as usize]))
    }
}

/// Reduce any generating set on `0..degree` to at most `degree - 1` generators
/// using Jerrum's (1986) acyclic forest filter while preserving the generated group.
pub fn jerrum_filter(degree: usize, generators: &[Permutation]) -> Result<Vec<Permutation>> {
    let mut recipes: Vec<_> = (0..generators.len()).map(SlpInstruction::Input).collect();
    let roots: Vec<_> = (0..generators.len()).collect();
    Ok(
        jerrum_with_recipes(degree, generators, &roots, &mut recipes)?
            .into_iter()
            .map(|(p, _)| p)
            .collect(),
    )
}

fn jerrum_with_recipes(
    degree: usize,
    generators: &[Permutation],
    roots: &[usize],
    recipes: &mut Vec<SlpInstruction>,
) -> Result<Vec<(Permutation, usize)>> {
    validate_degree(degree)?;
    for p in generators {
        if p.degree() != degree {
            return Err(Error::DegreeMismatch {
                expected: degree,
                actual: p.degree(),
            });
        }
    }
    if degree <= 1 {
        return Ok(vec![]);
    }
    #[derive(Clone)]
    struct ForestEdge {
        u: usize,
        v: usize,
        perm: Permutation,
        inv: Permutation,
        active: bool,
        expression: usize,
        inverse_expression: usize,
    }
    let mut edges: Vec<ForestEdge> = Vec::with_capacity(degree.saturating_sub(1));
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); degree];
    let mut parent_vertex = vec![usize::MAX; degree];
    let mut parent_edge = vec![usize::MAX; degree];
    let mut queue = Vec::with_capacity(degree);

    for (generator, &root) in generators.iter().zip(roots) {
        checkpoint()?;
        let mut current = generator.clone();
        let mut expression = root;
        while let Some(u32_pt) = current.first_moved_point() {
            checkpoint()?;
            let u = u32_pt as usize;
            let v = current.images()[u] as usize;
            debug_assert!(u < v);
            // BFS in the undirected forest from u to v.
            parent_vertex.fill(usize::MAX);
            parent_edge.fill(usize::MAX);
            queue.clear();
            parent_vertex[u] = u;
            queue.push(u);
            let mut head = 0;
            while head < queue.len() {
                let x = queue[head];
                head += 1;
                if x == v {
                    break;
                }
                for &(nbr, eid) in &adj[x] {
                    if edges[eid].active && parent_vertex[nbr] == usize::MAX {
                        parent_vertex[nbr] = x;
                        parent_edge[nbr] = eid;
                        queue.push(nbr);
                    }
                }
            }
            if parent_vertex[v] == usize::MAX {
                let eid = edges.len();
                let inv = current.inverse();
                let inverse_expression = recipes.len();
                recipes.push(SlpInstruction::Inverse(expression));
                edges.push(ForestEdge {
                    u,
                    v,
                    perm: current,
                    inv,
                    active: true,
                    expression,
                    inverse_expression,
                });
                adj[u].push((v, eid));
                adj[v].push((u, eid));
                break;
            }
            // Reconstruct the path p_0 = u, p_1, ..., p_k = v and edge ids e_0, ..., e_{k-1}.
            let mut path_vertices = Vec::new();
            let mut path_edges = Vec::new();
            let mut cur = v;
            while cur != u {
                path_vertices.push(cur);
                path_edges.push(parent_edge[cur]);
                cur = parent_vertex[cur];
            }
            path_vertices.push(u);
            path_vertices.reverse();
            path_edges.reverse();
            let k = path_edges.len();
            let (min_idx, &w) = path_vertices
                .iter()
                .enumerate()
                .min_by_key(|&(_, &vx)| vx)
                .unwrap();
            let current_inv = current.inverse();
            let current_inv_expression = recipes.len();
            recipes.push(SlpInstruction::Inverse(expression));
            let mut h_expression = recipes.len();
            recipes.push(SlpInstruction::Identity);
            let mut h_images: Vec<u32> = (0..degree as u32).collect();
            for step in 0..=k {
                let idx = (min_idx + step) % (k + 1);
                let next_idx = (min_idx + step + 1) % (k + 1);
                let from = path_vertices[idx];
                let to = path_vertices[next_idx];
                let step_expression;
                if idx < k {
                    let edge = &edges[path_edges[idx]];
                    if from == edge.u && to == edge.v {
                        multiply_images(&mut h_images, &edge.perm);
                        step_expression = edge.expression;
                    } else {
                        multiply_images(&mut h_images, &edge.inv);
                        step_expression = edge.inverse_expression;
                    }
                } else {
                    // Closing edge from p_k = v to p_0 = u uses current^-1.
                    debug_assert_eq!(from, v);
                    debug_assert_eq!(to, u);
                    multiply_images(&mut h_images, &current_inv);
                    step_expression = current_inv_expression;
                }
                let next = recipes.len();
                recipes.push(SlpInstruction::Compose(h_expression, step_expression));
                h_expression = next;
            }
            if min_idx > 0 {
                let drop_eid = path_edges[min_idx - 1];
                debug_assert!(edges[drop_eid].u == w);
                edges[drop_eid].active = false;
                let eid = edges.len();
                edges.push(ForestEdge {
                    u,
                    v,
                    perm: current,
                    inv: current_inv,
                    active: true,
                    expression,
                    inverse_expression: current_inv_expression,
                });
                adj[u].push((v, eid));
                adj[v].push((u, eid));
            }
            current = Permutation::new(h_images)?;
            expression = h_expression;
        }
    }
    let mut active_edges: Vec<&ForestEdge> = edges.iter().filter(|e| e.active).collect();
    active_edges.sort_by_key(|e| (e.u, e.v));
    Ok(active_edges
        .into_iter()
        .map(|e| (e.perm.clone(), e.expression))
        .collect())
}

/// Right coset `G * representative` of a permutation group `G`, equipped with
/// its globally lexicographically smallest canonical representative.
#[derive(Clone, Debug)]
pub struct RightCoset {
    group: PermutationGroup,
    representative: Permutation,
    canonical: Permutation,
    canonical_inverse: Permutation,
    witness: Permutation,
}

impl RightCoset {
    pub fn new(group: PermutationGroup, representative: Permutation) -> Result<Self> {
        group.validate_permutation(&representative)?;
        let n = group.degree;
        let mut current = group.clone();
        let mut rep_images = representative.images().to_vec();
        let mut witness_images: Vec<u32> = (0..n as u32).collect();
        let mut next_rep = vec![0u32; n];
        let mut next_wit = vec![0u32; n];
        let mut trans = Vec::with_capacity(n);
        let mut path = Vec::new();
        let mut depth = 0usize;
        for point in 0..n as u32 {
            checkpoint()?;
            while depth < current.levels.len()
                && current.levels[depth].orbit.len() == 1
                && current.levels[depth].base != point
            {
                depth += 1;
            }
            let Some(level) = current.levels.get(depth) else {
                break;
            };
            if level.generators.is_empty() {
                break;
            }
            let moves_point = level
                .generators
                .iter()
                .any(|&id| current.arena.get(id).images()[point as usize] != point);
            if !moves_point {
                if current.base[depth] == point {
                    depth += 1;
                }
                continue;
            }
            let mut cur_idx = if let Some(i) = current.base.iter().position(|&p| p == point) {
                i
            } else {
                current.base.push(point);
                current.levels.push(Arc::new(Level::new(n, point)));
                current.stats.level_allocations += 1;
                current.base.len() - 1
            };
            while cur_idx > depth {
                current.swap_adjacent_base(cur_idx - 1, false)?;
                cur_idx -= 1;
            }
            let level = &current.levels[depth];
            let best_x = *level
                .orbit
                .iter()
                .min_by_key(|&&x| rep_images[x as usize])
                .expect("nonempty orbit");
            if best_x != point {
                level.transversal(best_x, &current.arena, &mut trans, &mut path);
                for i in 0..n {
                    let t_i = trans[i] as usize;
                    next_rep[i] = rep_images[t_i];
                    next_wit[i] = witness_images[t_i];
                }
                std::mem::swap(&mut rep_images, &mut next_rep);
                std::mem::swap(&mut witness_images, &mut next_wit);
            }
            depth += 1;
        }
        let canonical = Permutation::new(rep_images)?;
        let canonical_inverse = canonical.inverse();
        Ok(Self {
            group,
            representative,
            canonical,
            canonical_inverse,
            witness: Permutation::new(witness_images)?,
        })
    }

    pub fn degree(&self) -> usize {
        self.group.degree()
    }

    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }

    pub fn representative(&self) -> &Permutation {
        &self.representative
    }

    /// Lexicographically smallest element `g * representative` in this right coset.
    pub fn canonical_representative(&self) -> &Permutation {
        &self.canonical
    }

    /// Group element `g in G` such that `g * representative == canonical_representative()`.
    pub fn witness(&self) -> &Permutation {
        &self.witness
    }

    pub fn order(&self) -> GroupOrder {
        self.group.order()
    }

    pub fn contains(&self, p: &Permutation) -> Result<bool> {
        self.group.validate_permutation(p)?;
        let q = p.compose(&self.canonical_inverse)?;
        self.group.contains(&q)
    }

    pub fn elements(&self, limit: usize) -> Result<Option<Vec<Permutation>>> {
        let Some(group_elements) = self.group.elements(limit)? else {
            return Ok(None);
        };
        let mut coset_elements = Vec::with_capacity(group_elements.len());
        for (i, g) in group_elements.into_iter().enumerate() {
            if i % 256 == 0 {
                checkpoint()?;
            }
            coset_elements.push(g.compose(&self.canonical)?);
        }
        checkpoint()?;
        Ok(Some(coset_elements))
    }
}

impl PartialEq for RightCoset {
    fn eq(&self, other: &Self) -> bool {
        self.degree() == other.degree()
            && self.canonical == other.canonical
            && self.group.order() == other.group.order()
            && self
                .group
                .generators()
                .all(|g| other.group.contains(g).unwrap_or(false))
    }
}
impl Eq for RightCoset {}

#[cfg(test)]
mod local_rebase_tests {
    use super::*;
    #[test]
    fn untouched_levels_and_compacted_caches_stay_shared() {
        let group = PermutationGroup::with_base(
            8,
            vec![
                Permutation::from_cycles(8, &[&[0, 1, 2, 3, 4, 5, 6, 7]]).unwrap(),
                Permutation::from_cycles(8, &[&[0, 1]]).unwrap(),
            ],
            &[0, 1, 2, 3, 4, 5, 6, 7],
        )
        .unwrap();
        let changed = group.rebased(&[0, 1, 4, 2, 3]).unwrap();
        for i in [0, 1, 5, 6, 7] {
            assert!(
                Arc::ptr_eq(&group.levels[i], &changed.levels[i]),
                "level {i}"
            );
        }
        assert_eq!(
            changed.stats.adjacent_base_swaps - group.stats.adjacent_base_swaps,
            2
        );
        assert_eq!(
            changed.stats.schreier_candidates,
            group.stats.schreier_candidates
        );
        changed.verify().unwrap();
        group.verify().unwrap();
    }
}
#[cfg(test)]
mod verify_tests {
    use super::*;

    /// Base `(0, 1)`, `S_0 = {(0 1)}`, `S_1 = {(1 2)}`: each level's own
    /// relations hold, but the accepted set `{1, (0 1), (1 2), (1 2)(0 1)}` is
    /// not a group (the inputs generate `Sym(3)`). `verify` must reject it.
    #[test]
    fn verify_rejects_a_chain_whose_levels_are_not_nested() {
        let a = Permutation::from_cycles(3, &[&[0, 1]]).unwrap();
        let b = Permutation::from_cycles(3, &[&[1, 2]]).unwrap();
        let mut group = PermutationGroup::empty(
            3,
            &[0, 1],
            BuildOptions::default(),
            Arc::new(GeneratorArena::default()),
        )
        .unwrap();
        let (ia, ib) = {
            let arena = Arc::make_mut(&mut group.arena);
            (arena.insert(a, 0), arena.insert(b, 1))
        };
        group.inputs = vec![ia, ib];
        group.original = vec![ia, ib];
        group.strong = vec![ia, ib];
        let arena = Arc::clone(&group.arena);
        for (level, id) in [(0, ia), (1, ib)] {
            let l = Arc::make_mut(&mut group.levels[level]);
            l.add_generator(id, &arena).unwrap();
            l.checked.fill(l.orbit.len());
        }
        assert!(matches!(group.verify(), Err(Error::Verification(_))));
    }

    /// A chain of order 2 on base `(0)` whose tree reaches 1 through the
    /// 3-cycle `(0 1 2)`, while the generators `{(0 1)}` have the Young
    /// subgroup `Sym({0, 1})` of the same order. The transversal leaves the
    /// overgroup, so the counting argument does not apply and the chain
    /// (which accepts `{1, (0 1 2)}`, not a group) is rejected.
    #[test]
    fn young_overgroup_rejects_a_transversal_outside_it() {
        let swap = Permutation::from_cycles(3, &[&[0, 1]]).unwrap();
        let cycle = Permutation::from_cycles(3, &[&[0, 1, 2]]).unwrap();
        let group = hand_built_root(3, vec![swap], &[(0, cycle)]);
        assert!(YoungOvergroup::matching(&group).is_some());
        assert_outside_overgroup(group.verify());
    }

    /// The generator `(0 1 2)` is even, so the overgroup of order 3 is
    /// `Sym({0, 1, 2}) ∩ Alt(3)`. A tree reaching 1 through the odd `(0 1)`
    /// and 2 through `(0 2)` has the right order and stays in the Young
    /// subgroup, but not in its even part: it must be rejected.
    #[test]
    fn even_young_overgroup_rejects_an_odd_transversal() {
        let cycle = Permutation::from_cycles(3, &[&[0, 1, 2]]).unwrap();
        let a = Permutation::from_cycles(3, &[&[0, 1]]).unwrap();
        let b = Permutation::from_cycles(3, &[&[0, 2]]).unwrap();
        let group = hand_built_root(3, vec![cycle], &[(0, a), (0, b)]);
        let overgroup = YoungOvergroup::matching(&group).unwrap();
        assert!(overgroup.even);
        assert_outside_overgroup(group.verify());
    }

    fn assert_outside_overgroup(result: Result<VerificationReport>) {
        match result {
            Err(Error::Verification(message)) => assert!(message.contains("Young"), "{message}"),
            other => panic!("expected a Young-overgroup rejection, got {other:?}"),
        }
    }

    /// A one-level chain with base `(0)`, inputs `inputs`, and a tree whose
    /// edge `(parent, p)` reaches `parent^p` (the edge generators become the
    /// level's generators; nothing is checked).
    fn hand_built_root(
        degree: usize,
        inputs: Vec<Permutation>,
        edges: &[(u32, Permutation)],
    ) -> PermutationGroup {
        let mut group = PermutationGroup::empty(
            degree,
            &[0],
            BuildOptions::default(),
            Arc::new(GeneratorArena::default()),
        )
        .unwrap();
        let arena = Arc::make_mut(&mut group.arena);
        let input_ids: Vec<_> = inputs
            .into_iter()
            .enumerate()
            .map(|(k, p)| arena.insert(p, k))
            .collect();
        let edge_ids: Vec<_> = edges
            .iter()
            .map(|(parent, p)| (*parent, arena.insert(p.clone(), input_ids.len())))
            .collect();
        group.inputs = input_ids.clone();
        group.original = input_ids;
        group.strong = edge_ids.iter().map(|&(_, id)| id).collect();
        let arena = Arc::clone(&group.arena);
        let l = Arc::make_mut(&mut group.levels[0]);
        for &(parent, id) in &edge_ids {
            l.generators.push(id);
            l.checked.push(0);
            l.discover(parent, id, &arena);
        }
        l.checked.fill(l.orbit.len());
        group
    }

    /// Both ways of proving closure accept the same correct chains, and the
    /// overgroup path is chosen exactly for groups that are Young subgroups
    /// (or their even parts).
    #[test]
    fn overgroup_and_schreier_audits_agree_on_correct_chains() {
        let cycle = |n: usize, points: &[u32]| Permutation::from_cycles(n, &[points]).unwrap();
        let full = |n: usize| (0..n as u32).collect::<Vec<_>>();
        let cases: Vec<(PermutationGroup, bool)> = vec![
            // Sym(9) and Alt(9).
            (
                PermutationGroup::new(9, vec![cycle(9, &full(9)), cycle(9, &[0, 1])]).unwrap(),
                true,
            ),
            (
                PermutationGroup::new(9, vec![cycle(9, &full(9)), cycle(9, &[0, 1, 2])]).unwrap(),
                true,
            ),
            // Sym(3) x Sym(4) x Sym(1) on separate orbits, and its even part.
            (
                PermutationGroup::new(
                    8,
                    vec![
                        cycle(8, &[0, 1, 2]),
                        cycle(8, &[0, 1]),
                        cycle(8, &[3, 4, 5, 6]),
                        cycle(8, &[3, 4]),
                    ],
                )
                .unwrap(),
                true,
            ),
            (
                PermutationGroup::new(
                    7,
                    vec![
                        cycle(7, &[0, 1, 2]),
                        Permutation::from_cycles(7, &[&[0, 1], &[3, 4]]).unwrap(),
                        cycle(7, &[3, 4, 5]),
                        cycle(7, &[4, 5, 6]),
                    ],
                )
                .unwrap(),
                true,
            ),
            // Transitive but not giant: the dihedral group of order 16.
            (
                PermutationGroup::new(
                    8,
                    vec![
                        cycle(8, &full(8)),
                        Permutation::from_cycles(8, &[&[1, 7], &[2, 6], &[3, 5]]).unwrap(),
                    ],
                )
                .unwrap(),
                false,
            ),
            // The trivial group.
            (PermutationGroup::new(5, vec![]).unwrap(), true),
        ];
        for (k, (group, young)) in cases.iter().enumerate() {
            let chosen = group.verify().unwrap();
            let schreier = group
                .verify_by(LevelAudit::Schreier(SchreierAudit::new(group)))
                .unwrap();
            assert_eq!(chosen.order, schreier.order, "case {k}");
            assert_eq!(
                chosen.method == VerificationMethod::YoungOvergroup,
                *young,
                "case {k}"
            );
            assert_eq!(schreier.method, VerificationMethod::SchreierClosure);
        }
    }

    /// Every false bound below `|Sym(4)| = 24` is rejected. Without the
    /// sampled audit, bounds 4 and 12 equal the orbit product of a partial
    /// chain and certified an incomplete chain that is not a group.
    #[test]
    fn false_order_bounds_are_rejected_not_certified() {
        let s4 = || {
            vec![
                Permutation::from_cycles(4, &[&[0, 1, 2, 3]]).unwrap(),
                Permutation::from_cycles(4, &[&[0, 1]]).unwrap(),
            ]
        };
        for bound in 1..24u128 {
            let result = PermutationGroup::with_base_and_order_bound(
                4,
                s4(),
                &[0, 1, 2],
                &GroupOrder::from_u128(bound),
            );
            assert!(
                matches!(result, Err(Error::Verification(_))),
                "bound {bound}"
            );
        }
        let exact = PermutationGroup::with_base_and_order_bound(
            4,
            s4(),
            &[0, 1, 2],
            &GroupOrder::from_u128(24),
        )
        .unwrap();
        exact.verify().unwrap();
    }

    /// A complete chain of `Sym(4)` whose `generators()` generate only a
    /// subgroup: membership and every Schreier relation are fine, but the
    /// object does not describe `<generators()>`.
    #[test]
    fn verify_rejects_generators_of_a_proper_subgroup() {
        let inputs = vec![
            Permutation::from_cycles(4, &[&[0, 1]]).unwrap(),
            Permutation::from_cycles(4, &[&[0, 1, 2, 3]]).unwrap(),
        ];
        let mut group = PermutationGroup::new(4, inputs).unwrap();
        group.verify().unwrap();
        group.original.truncate(1);
        assert!(matches!(group.verify(), Err(Error::Verification(_))));
    }
}
