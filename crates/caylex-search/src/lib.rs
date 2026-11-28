//! Composable exact group constraints over the common backtracking engine.
//! The first implementation uses conservative orbit/structure refiners and exact
//! leaf checks; it does not claim Vole's full set of specialized refiners.
pub use caylex_backtrack::{
    BranchContext, CanonicalAction, ColoredCsrView, Partition, RBase, RefinementContext, Refiner,
    RefinerSession, SearchConfig, SearchStats, Side,
};
use caylex_backtrack::{canonical_search, subgroup_search, transporter_search};
use caylex_bsgs::{MembershipWorkspace, OrderCertificate, PermutationGroup, PrefixSifter};
use caylex_core::{Error, Result, validate_degree};
use caylex_graph::ColoredDigraph;
use caylex_permutation::Permutation;

mod automorphism;
mod extra;
pub use automorphism::{
    AutomorphismGroup, AutomorphismMethod, AutomorphismOptions, ConjugacyClass, GroupIsomorphism,
    automorphism_group, conjugacy_classes, conjugating_element, isomorphism,
};
pub use extra::{ExtraVertexRefiner, Structure};

fn validate_points(n: usize, points: &[u32]) -> Result<()> {
    for &point in points {
        if point as usize >= n {
            return Err(Error::PointOutOfRange { point, degree: n });
        }
    }
    Ok(())
}
fn orbit_labels(group: &PermutationGroup, sizes: bool) -> Vec<u32> {
    fn root(parent: &mut [usize], mut p: usize) -> usize {
        while parent[p] != p {
            parent[p] = parent[parent[p]];
            p = parent[p];
        }
        p
    }
    let n = group.degree();
    let mut parent: Vec<_> = (0..n).collect();
    let mut count = vec![1; n];
    for generator in group.generators() {
        for (v, &w) in generator.images().iter().enumerate() {
            let mut a = root(&mut parent, v);
            let mut b = root(&mut parent, w as usize);
            if a == b {
                continue;
            }
            if count[a] < count[b] {
                std::mem::swap(&mut a, &mut b);
            }
            parent[b] = a;
            count[a] += count[b];
        }
    }
    let mut labels = vec![u32::MAX; n];
    let mut next = 0;
    (0..n)
        .map(|v| {
            let r = root(&mut parent, v);
            if sizes {
                return count[r] as u32;
            }
            if labels[r] == u32::MAX {
                labels[r] = next;
                next += 1;
            }
            labels[r]
        })
        .collect()
}

pub struct GroupRefiner<'a> {
    group: &'a PermutationGroup,
    colors: Vec<u32>,
}
impl<'a> GroupRefiner<'a> {
    pub fn new(group: &'a PermutationGroup) -> Self {
        Self {
            group,
            colors: orbit_labels(group, false),
        }
    }
}
impl Refiner for GroupRefiner<'_> {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn depends_on_partition(&self) -> bool {
        false
    }
    fn degree(&self) -> usize {
        self.group.degree()
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn memory_bytes(&self) -> usize {
        self.group.storage_bytes_lower_bound() + self.colors.len() * std::mem::size_of::<u32>()
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        !ctx.is_root() || ctx.split_by_labels(p, &self.colors, 0)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.group.contains(p).unwrap_or(false)
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(GroupSession::new(self.group))
    }
    fn canonical_action(&self) -> Option<Box<dyn CanonicalAction + '_>> {
        Some(Box::new(GroupCanonicalAction {
            group: self.group,
            prefix: Vec::new(),
            labels: self.colors.clone(),
            aligned: None,
            sifter: None,
        }))
    }
}
struct GroupCanonicalAction<'a> {
    sifter: Option<PrefixSifter>,
    group: &'a PermutationGroup,
    prefix: Vec<u32>,
    labels: Vec<u32>,
    aligned: Option<PermutationGroup>,
}
impl CanonicalAction for GroupCanonicalAction<'_> {
    fn refine(
        &mut self,
        partition: &mut Partition,
        prefix: &[u32],
        ctx: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        if prefix.is_empty() {
            return Ok(true);
        } // Static root orbit colors already applied.
        if self.prefix != prefix {
            // A witness maps the ordered prefix into its canonical G-image.
            // Different witnesses differ by the canonical prefix stabilizer,
            // so pulling its orbit colors back gives G-equivariant colors.
            let (canonical_prefix, _) = self.group.canonical_tuple(prefix)?;
            let source = self.aligned.as_ref().unwrap_or(self.group);
            let aligned = source.rebased(&canonical_prefix)?;
            let colors = aligned.stabilizer_orbit_labels(prefix.len())?;
            if self
                .sifter
                .as_ref()
                .is_none_or(|s| !s.group().base().starts_with(&canonical_prefix))
            {
                self.sifter = Some(PrefixSifter::new(aligned.clone()));
            }
            let sifter = self.sifter.as_mut().unwrap();
            if !sifter.set_images(prefix)? {
                return Err(Error::Verification(
                    "canonical prefix has no group extension".into(),
                ));
            }
            self.labels.clear();
            self.labels.extend(
                sifter
                    .inverse_representative()
                    .iter()
                    .map(|&v| colors[v as usize]),
            );
            self.aligned = Some(aligned);
            self.prefix.clear();
            self.prefix.extend_from_slice(prefix);
        }
        Ok(ctx.split_by_labels(partition, &self.labels, 0))
    }
    fn normalize_order(&self, order: &[u32]) -> Result<Vec<u32>> {
        let label = Permutation::new(order.to_vec())?.inverse();
        if self.group.contains(&label)? {
            return Ok(order.to_vec());
        }
        // Under X -> X^h (h in G), a leaf label becomes h^-1*label;
        // its right coset G*label is unchanged. Normalizing that coset turns
        // every structural leaf into a label in G without enumerating G.
        let coset = self.group.right_coset(label.clone())?;
        let allowed = label.compose(&coset.canonical_representative().inverse())?;
        Ok(allowed.inverse().images().to_vec())
    }
    fn memory_bytes(&self) -> usize {
        (self.prefix.capacity() + self.labels.capacity()) * std::mem::size_of::<u32>()
            + self
                .aligned
                .as_ref()
                .map_or(0, PermutationGroup::storage_bytes_lower_bound)
    }
}
struct GroupSession<'a> {
    group: &'a PermutationGroup,
    aligned: Option<PermutationGroup>,
    sifter: Option<PrefixSifter>,
    labels: Vec<Vec<u32>>,
    workspace: MembershipWorkspace,
    right_labels: Vec<u32>,
}
impl<'a> GroupSession<'a> {
    fn new(group: &'a PermutationGroup) -> Self {
        Self {
            group,
            aligned: None,
            sifter: None,
            labels: vec![],
            workspace: MembershipWorkspace::default(),
            right_labels: vec![0; group.degree()],
        }
    }
}
impl RefinerSession for GroupSession<'_> {
    fn memory_bytes(&self) -> usize {
        self.aligned
            .as_ref()
            .map_or(0, PermutationGroup::storage_bytes_lower_bound)
            + self
                .sifter
                .as_ref()
                .map_or(0, |s| s.group().storage_bytes_lower_bound())
            + self
                .labels
                .iter()
                .map(|v| v.len() * std::mem::size_of::<u32>())
                .sum::<usize>()
            + self.right_labels.len() * std::mem::size_of::<u32>()
    }
    fn refine(
        &mut self,
        p: &mut Partition,
        side: Side,
        prefix: &[u32],
        ctx: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        let depth = prefix.len();
        if side == Side::Left {
            // The aligned copy is rebased in place at every new prefix. Its
            // changed levels keep no dense transversal tables: the prefix
            // sifter builds representatives from the trees in any case (a
            // completed chain keeps only inverse rows, used for membership).
            let aligned = match &mut self.aligned {
                Some(g) => {
                    if !g.base().starts_with(prefix) {
                        g.rebase(prefix)?;
                    }
                    g
                }
                None => self.aligned.insert(self.group.rebased(prefix)?),
            };
            while self.labels.len() <= depth {
                let d = self.labels.len();
                self.labels.push(aligned.stabilizer_orbit_labels(d)?);
            }
            return Ok(ctx.split_by_labels_and_trace(p, &self.labels[depth], 1));
        }
        let sifter = self.sifter.as_mut().expect("prepared group session");
        if depth >= self.labels.len() || !sifter.set_images(prefix)? {
            return Ok(false);
        }
        let labels = &self.labels[depth];
        for (label, &x) in self
            .right_labels
            .iter_mut()
            .zip(sifter.inverse_representative())
        {
            *label = labels[x as usize];
        }
        Ok(ctx.split_by_labels_and_trace(p, &self.right_labels, 1))
    }
    fn prepare(&mut self, rbase: &RBase) -> Result<u64> {
        let aligned = match self.aligned.take() {
            Some(mut g) => {
                g.rebase(&rbase.points)?;
                g
            }
            None => self.group.rebased(&rbase.points)?,
        };
        self.sifter = Some(PrefixSifter::new(aligned));
        Ok(1)
    }
    fn filter_candidates(&mut self, ctx: &BranchContext<'_>, allowed: &mut [bool]) -> Result<()> {
        let sifter = self.sifter.as_mut().expect("prepared group session");
        if !sifter.set_images(ctx.right_prefix)? {
            allowed.fill(false);
            return Ok(());
        }
        let depth = ctx.right_prefix.len();
        debug_assert_eq!(sifter.group().base()[depth], ctx.next_left);
        // Only candidates are true on entry (see `filter_candidates`).
        for (v, keep) in allowed.iter_mut().enumerate() {
            if *keep {
                *keep = sifter.allows_next(v as u32);
            }
        }
        Ok(())
    }
    fn check(&mut self, p: &Permutation) -> bool {
        self.try_check(p).unwrap_or(false)
    }
    /// The search calls this one: an error must abort the search, never
    /// reject a leaf (a dropped hit would undercount the order certificate).
    fn try_check(&mut self, p: &Permutation) -> Result<bool> {
        self.group.contains_with_workspace(p, &mut self.workspace)
    }
}

pub struct SetRefiner {
    left: Vec<u32>,
    right: Vec<u32>,
    same_size: bool,
}
impl SetRefiner {
    pub fn new(degree: usize, left: &[u32], right: &[u32]) -> Result<Self> {
        validate_degree(degree)?;
        validate_points(degree, left)?;
        validate_points(degree, right)?;
        let mut l = vec![0; degree];
        let mut r = vec![0; degree];
        for &v in left {
            if std::mem::replace(&mut l[v as usize], 1) == 1 {
                return Err(Error::InvalidConstraint("duplicate set point".into()));
            }
        }
        for &v in right {
            if std::mem::replace(&mut r[v as usize], 1) == 1 {
                return Err(Error::InvalidConstraint("duplicate set point".into()));
            }
        }
        Ok(Self {
            left: l,
            right: r,
            same_size: left.len() == right.len(),
        })
    }
    pub fn stabilizer(degree: usize, set: &[u32]) -> Result<Self> {
        Self::new(degree, set, set)
    }
}
impl Refiner for SetRefiner {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn depends_on_partition(&self) -> bool {
        false
    }
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn supports_canonicalization(&self) -> bool {
        self.is_stabilizer()
    }
    fn degree(&self) -> usize {
        self.left.len()
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        (side == Side::Left || self.same_size)
            && (!ctx.is_root()
                || ctx.split_by_labels(
                    p,
                    if side == Side::Left {
                        &self.left
                    } else {
                        &self.right
                    },
                    0,
                ))
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.same_size
            && p.degree() == self.degree()
            && p.images()
                .iter()
                .enumerate()
                .all(|(v, &w)| self.left[v] == self.right[w as usize])
    }
    fn append_code(&self, order: &[u32], side: Side, out: &mut Vec<u64>) {
        let keys = if side == Side::Left {
            &self.left
        } else {
            &self.right
        };
        out.extend(order.iter().map(|&v| u64::from(keys[v as usize])));
    }
}
pub struct TupleRefiner {
    degree: usize,
    left: Vec<u32>,
    right: Vec<u32>,
    left_labels: Vec<u32>,
    right_labels: Vec<u32>,
    same_pattern: bool,
}
impl TupleRefiner {
    pub fn new(degree: usize, left: &[u32], right: &[u32]) -> Result<Self> {
        validate_degree(degree)?;
        validate_points(degree, left)?;
        validate_points(degree, right)?;
        fn labels(n: usize, tuple: &[u32]) -> Result<Vec<u32>> {
            let mut labels = vec![0; n];
            for (i, &v) in tuple.iter().enumerate() {
                if labels[v as usize] == 0 {
                    labels[v as usize] = u32::try_from(i + 1)
                        .map_err(|_| Error::InvalidConstraint("tuple is too long".into()))?;
                }
            }
            Ok(labels)
        }
        let left_labels = labels(degree, left)?;
        let right_labels = labels(degree, right)?;
        let same_pattern = left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(&a, &b)| left_labels[a as usize] == right_labels[b as usize]);
        Ok(Self {
            degree,
            left: left.to_vec(),
            right: right.to_vec(),
            left_labels,
            right_labels,
            same_pattern,
        })
    }
    pub fn stabilizer(degree: usize, tuple: &[u32]) -> Result<Self> {
        Self::new(degree, tuple, tuple)
    }
}
impl Refiner for TupleRefiner {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn depends_on_partition(&self) -> bool {
        false
    }
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn supports_canonicalization(&self) -> bool {
        self.is_stabilizer()
    }
    fn degree(&self) -> usize {
        self.degree
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        (side == Side::Left || self.same_pattern)
            && (!ctx.is_root()
                || ctx.split_by_labels(
                    p,
                    if side == Side::Left {
                        &self.left_labels
                    } else {
                        &self.right_labels
                    },
                    0,
                ))
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.same_pattern
            && p.degree() == self.degree
            && self
                .left
                .iter()
                .zip(&self.right)
                .all(|(&a, &b)| p.images()[a as usize] == b)
    }
    fn append_code(&self, order: &[u32], side: Side, out: &mut Vec<u64>) {
        let (tuple, keys) = if side == Side::Left {
            (&self.left, &self.left_labels)
        } else {
            (&self.right, &self.right_labels)
        };
        out.push(tuple.len() as u64);
        out.extend(tuple.iter().map(|&v| u64::from(keys[v as usize])));
        out.extend(order.iter().map(|&v| u64::from(keys[v as usize])));
    }
}

pub struct CentralizerRefiner {
    relation: ColoredDigraph,
}
impl CentralizerRefiner {
    pub fn new(group: &PermutationGroup) -> Result<Self> {
        let n = group.degree();
        let orbit_sizes = orbit_labels(group, true);
        let mut signatures: Vec<Vec<u32>> = orbit_sizes.into_iter().map(|s| vec![s]).collect();
        let mut cycle_len = vec![0u32; n];
        let mut cycle = Vec::new();
        let mut arcs = Vec::new();
        for (i, g) in group.generators().enumerate() {
            let color = u32::try_from(i)
                .map_err(|_| Error::InvalidConstraint("too many generators".into()))?;
            cycle_len.fill(0);
            let images = g.images();
            for start in 0..n {
                if cycle_len[start] != 0 {
                    continue;
                }
                cycle.clear();
                let mut cur = start;
                loop {
                    cycle.push(cur);
                    cur = images[cur] as usize;
                    if cur == start {
                        break;
                    }
                }
                let len = cycle.len() as u32;
                for &v in &cycle {
                    cycle_len[v] = len;
                }
            }
            for (v, &w) in images.iter().enumerate() {
                signatures[v].push(cycle_len[v]);
                if v as u32 != w {
                    arcs.push((v as u32, w, color));
                }
            }
        }
        let mut unique = signatures.clone();
        unique.sort_unstable();
        unique.dedup();
        let colors = signatures
            .iter()
            .map(|sig| unique.binary_search(sig).expect("present") as u32)
            .collect();
        Ok(Self {
            relation: ColoredDigraph::new(colors, &arcs)?,
        })
    }
}
impl Refiner for CentralizerRefiner {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn degree(&self) -> usize {
        self.relation.degree()
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        self.relation.refine(p, side, ctx)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.relation.is_automorphism(p).unwrap_or(false)
    }
}
pub struct NormalizerRefiner<'a> {
    group: &'a PermutationGroup,
    colors: Vec<u32>,
    orbitals: Option<OrbitalRelation>,
    regular_normalizer: Option<PermutationGroup>,
}
impl<'a> NormalizerRefiner<'a> {
    pub fn new(group: &'a PermutationGroup) -> Self {
        // Regular cyclic and regular elementary abelian groups have an
        // explicitly known normalizer in Sym(n) (the holomorph; AGL(d,p)).
        let regular_normalizer = group
            .regular_cyclic_normalizer()
            .ok()
            .flatten()
            .or_else(|| group.regular_elementary_abelian_normalizer().ok().flatten());
        let orbitals = if regular_normalizer.is_none() {
            OrbitalRelation::new(group)
        } else {
            None
        };
        let sizes = orbit_labels(group, true);
        let colors = if let Some(relation) = &orbitals {
            // Orbital names can be permuted by a normalizer. Sort the exact
            // class-size/row-count multiset instead of treating names as colors.
            let signatures: Vec<_> = (0..group.degree())
                .map(|v| {
                    let mut out = vec![0u32; relation.classes];
                    let mut incoming = vec![0u32; relation.classes];
                    for u in 0..group.degree() {
                        out[relation.at(v as u32, u as u32)] += 1;
                        incoming[relation.at(u as u32, v as u32)] += 1;
                    }
                    let mut profile: Vec<_> = (0..relation.classes)
                        .filter(|&c| out[c] != 0 || incoming[c] != 0)
                        .map(|c| (relation.class_sizes[c], out[c], incoming[c]))
                        .collect();
                    profile.sort_unstable();
                    (sizes[v], profile)
                })
                .collect();
            let mut keys = signatures.clone();
            keys.sort();
            keys.dedup();
            signatures
                .iter()
                .map(|s| keys.binary_search(s).unwrap() as u32)
                .collect()
        } else {
            sizes
        };
        Self {
            group,
            colors,
            orbitals,
            regular_normalizer,
        }
    }
}
impl Refiner for NormalizerRefiner<'_> {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn depends_on_partition(&self) -> bool {
        false
    }
    fn degree(&self) -> usize {
        self.group.degree()
    }
    fn certified_equivariant(&self) -> bool {
        true
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        !ctx.is_root() || ctx.split_by_labels(p, &self.colors, 0)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        normalizes(self.group, p, &mut MembershipWorkspace::default())
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        if let Some(group) = &self.regular_normalizer {
            return Box::new(GroupSession::new(group));
        }
        let count = self.orbitals.as_ref().map_or(0, |r| r.classes);
        let degree = self.group.degree();
        Box::new(NormalizerSession {
            group: self.group,
            orbitals: self.orbitals.as_ref(),
            workspace: MembershipWorkspace::default(),
            forward: vec![usize::MAX; count],
            inverse: vec![usize::MAX; count],
            log: Vec::with_capacity(count.min(1024)),
            left_path: vec![],
            right_path: vec![],
            marks: vec![0],
            left_levels: vec![],
            refine_forward: vec![0; count],
            refine_inverse: vec![u32::MAX; count + 1],
            refine_log: Vec::with_capacity(count.min(1024)),
            right_verified: vec![],
            right_verified_left: vec![],
            right_marks: vec![0],
            seen_cells: vec![false; degree],
            points_buf: Vec::with_capacity(degree),
            label_buf: vec![0; degree],
            in_label_buf: vec![0; degree],
        })
    }
}
fn normalizes(
    group: &PermutationGroup,
    p: &Permutation,
    workspace: &mut MembershipWorkspace,
) -> bool {
    if p.degree() != group.degree() {
        return false;
    }
    let inverse = p.inverse();
    for g in group.generators() {
        let conjugate = inverse
            .compose(g)
            .and_then(|x| x.compose(p))
            .expect("validated same degree");
        if !group
            .contains_with_workspace(&conjugate, workspace)
            .unwrap_or(false)
        {
            return false;
        }
    }
    // Inclusion is equality because conjugation preserves the finite order.
    true
}

struct OrbitalRelation {
    degree: usize,
    /// `labels[a * degree + b]` is the class of `(a, b)`. There are at most
    /// `degree² <= 10^6` classes, so they fit in `u32`.
    labels: Vec<u32>,
    /// The transpose: `incoming[a * degree + b]` is the class of `(b, a)`,
    /// so that the classes into a point are a contiguous row too.
    incoming: Vec<u32>,
    class_sizes: Vec<u32>,
    classes: usize,
}
impl OrbitalRelation {
    fn new(group: &PermutationGroup) -> Option<Self> {
        let n = group.degree();
        let entries = n.checked_mul(n)?;
        // A bounded, necessary refiner, not a claim to solve all normalizers in
        // polynomial time. Large instances retain the exact leaf condition.
        if entries > 1_000_000 {
            return None;
        }
        fn root(p: &mut [usize], mut i: usize) -> usize {
            while p[i] != i {
                p[i] = p[p[i]];
                i = p[i];
            }
            i
        }
        let mut parent: Vec<_> = (0..entries).collect();
        let mut size = vec![1; entries];
        for g in group.generators() {
            for a in 0..n {
                for b in 0..n {
                    let mut x = root(&mut parent, a * n + b);
                    let mut y = root(
                        &mut parent,
                        g.images()[a] as usize * n + g.images()[b] as usize,
                    );
                    if x == y {
                        continue;
                    }
                    if size[x] < size[y] {
                        std::mem::swap(&mut x, &mut y);
                    }
                    parent[y] = x;
                    size[x] += size[y];
                }
            }
        }
        let mut ids = vec![usize::MAX; entries];
        let mut class_sizes = Vec::new();
        let mut classes = 0;
        let labels: Vec<u32> = (0..entries)
            .map(|i| {
                let r = root(&mut parent, i);
                if ids[r] == usize::MAX {
                    ids[r] = classes;
                    class_sizes.push(size[r] as u32);
                    classes += 1;
                }
                ids[r] as u32
            })
            .collect();
        let mut incoming = vec![0; entries];
        for a in 0..n {
            for b in 0..n {
                incoming[a * n + b] = labels[b * n + a];
            }
        }
        Some(Self {
            degree: n,
            labels,
            incoming,
            class_sizes,
            classes,
        })
    }
    fn at(&self, a: u32, b: u32) -> usize {
        self.labels[a as usize * self.degree + b as usize] as usize
    }
    fn code(&self, class: usize, mapped_id: u32) -> u32 {
        if mapped_id > 0 {
            1_000_001 + mapped_id
        } else {
            self.class_sizes[class]
        }
    }
}
#[derive(Default)]
struct NormalizerLevel {
    /// The left prefix this level was refined at.
    prefix: Vec<u32>,
    cascade_cells: Vec<usize>,
    expected_pairs: Vec<(u32, u32)>,
}
struct NormalizerSession<'a> {
    group: &'a PermutationGroup,
    orbitals: Option<&'a OrbitalRelation>,
    workspace: MembershipWorkspace,
    forward: Vec<usize>,
    inverse: Vec<usize>,
    log: Vec<(usize, usize)>,
    left_path: Vec<u32>,
    right_path: Vec<u32>,
    marks: Vec<usize>,
    left_levels: Vec<NormalizerLevel>,
    refine_forward: Vec<u32>,
    refine_inverse: Vec<u32>,
    refine_log: Vec<(usize, u32)>,
    /// Right-side cache of the orbital-class matching of the prefix pairs
    /// (see `refine`): `refine_forward`/`refine_inverse` hold, below
    /// `right_marks[k]` of `refine_log`, exactly the assignments made by
    /// verifying the pairs among the right points `right_verified[..k]`
    /// against the left points `right_verified_left[..k]`.
    right_verified: Vec<u32>,
    right_verified_left: Vec<u32>,
    right_marks: Vec<usize>,
    seen_cells: Vec<bool>,
    points_buf: Vec<u32>,
    label_buf: Vec<u32>,
    in_label_buf: Vec<u32>,
}
impl NormalizerSession<'_> {
    fn record(&mut self, a: usize, b: usize) -> bool {
        if self.forward[a] != usize::MAX {
            return self.forward[a] == b;
        }
        if self.inverse[b] != usize::MAX {
            return false;
        }
        self.forward[a] = b;
        self.inverse[b] = a;
        self.log.push((a, b));
        true
    }
    fn rollback(&mut self, mark: usize) {
        while self.log.len() > mark {
            let (a, b) = self.log.pop().unwrap();
            self.forward[a] = usize::MAX;
            self.inverse[b] = usize::MAX;
        }
    }
    /// Undoes every class assignment and empties the right-side cache.
    fn clear_refine(&mut self) {
        self.rollback_refine(0);
        self.right_verified.clear();
        self.right_verified_left.clear();
        self.right_marks.truncate(1);
    }
    /// Undoes the class assignments logged from `mark` on.
    fn rollback_refine(&mut self, mark: usize) {
        while self.refine_log.len() > mark {
            let (class, id) = self.refine_log.pop().unwrap();
            self.refine_forward[class] = 0;
            self.refine_inverse[id as usize] = u32::MAX;
        }
    }
    fn record_left_orbital(
        &mut self,
        relation: &OrbitalRelation,
        u: u32,
        v: u32,
        next_id: &mut u32,
        expected_pairs: &mut Vec<(u32, u32)>,
    ) {
        let class = relation.at(u, v);
        let id = if self.refine_forward[class] == 0 {
            let assigned = *next_id;
            *next_id += 1;
            self.refine_forward[class] = assigned;
            self.refine_log.push((class, assigned));
            assigned
        } else {
            self.refine_forward[class]
        };
        expected_pairs.push((id, relation.class_sizes[class]));
    }
    fn verify_right_orbital(
        &mut self,
        relation: &OrbitalRelation,
        u: u32,
        v: u32,
        expected: (u32, u32),
    ) -> bool {
        let class = relation.at(u, v);
        let (expected_id, expected_size) = expected;
        if relation.class_sizes[class] != expected_size {
            return false;
        }
        let existing = self.refine_forward[class];
        if existing != 0 {
            return existing == expected_id;
        }
        if self.refine_inverse[expected_id as usize] != u32::MAX {
            return false;
        }
        self.refine_forward[class] = expected_id;
        self.refine_inverse[expected_id as usize] = class as u32;
        self.refine_log.push((class, expected_id));
        true
    }
    fn split_from_point(
        &mut self,
        relation: &OrbitalRelation,
        u: u32,
        p: &mut Partition,
        ctx: &mut RefinementContext<'_>,
    ) -> bool {
        // Both key vectors depend only on `u` and `refine_forward`, which
        // the first split does not change, so they are built in one pass
        // over the rows of `u` (out of `u` and, transposed, into `u`).
        let n = relation.degree;
        let row = u as usize * n..(u as usize + 1) * n;
        let out_row = &relation.labels[row.clone()];
        let in_row = &relation.incoming[row];
        for (v, (&c_out, &c_in)) in out_row.iter().zip(in_row).enumerate() {
            let (c_out, c_in) = (c_out as usize, c_in as usize);
            let code_out = relation.code(c_out, self.refine_forward[c_out]);
            self.label_buf[v] = (code_out << 1) | u32::from(c_out == c_in);
            self.in_label_buf[v] = relation.code(c_in, self.refine_forward[c_in]);
        }
        if !ctx.split_by_labels_and_trace(p, &self.label_buf, 2) {
            return false;
        }
        ctx.split_by_labels_and_trace(p, &self.in_label_buf, 3)
    }
}
impl RefinerSession for NormalizerSession<'_> {
    fn memory_bytes(&self) -> usize {
        (self.forward.capacity() + self.inverse.capacity() + self.marks.capacity())
            * std::mem::size_of::<usize>()
            + self.log.capacity() * std::mem::size_of::<(usize, usize)>()
            + (self.refine_forward.capacity()
                + self.refine_inverse.capacity()
                + self.points_buf.capacity()
                + self.label_buf.capacity()
                + self.in_label_buf.capacity())
                * std::mem::size_of::<u32>()
            + self.refine_log.capacity() * std::mem::size_of::<(usize, u32)>()
            + (self.right_verified.capacity() + self.right_verified_left.capacity())
                * std::mem::size_of::<u32>()
            + self.right_marks.capacity() * std::mem::size_of::<usize>()
            + self
                .left_levels
                .iter()
                .map(|l| {
                    l.prefix.capacity() * std::mem::size_of::<u32>()
                        + l.cascade_cells.capacity() * std::mem::size_of::<usize>()
                        + l.expected_pairs.capacity() * std::mem::size_of::<(u32, u32)>()
                })
                .sum::<usize>()
    }
    fn refine(
        &mut self,
        p: &mut Partition,
        side: Side,
        prefix: &[u32],
        ctx: &mut RefinementContext<'_>,
    ) -> Result<bool> {
        let Some(relation) = self.orbitals else {
            return Ok(true);
        };
        let depth = prefix.len();
        if depth == 0 {
            return Ok(true);
        }
        self.points_buf.clear();
        self.points_buf.extend_from_slice(prefix);

        if side == Side::Left {
            self.clear_refine();
            let mut next_id = 1u32;
            let mut expected_pairs = Vec::new();
            let mut cascade_cells = Vec::new();
            self.seen_cells.fill(false);
            for &pt in prefix {
                self.seen_cells[p.cell_of(pt)] = true;
            }
            for i in 0..depth {
                let a = prefix[i];
                for &b in &prefix[..=i] {
                    self.record_left_orbital(relation, a, b, &mut next_id, &mut expected_pairs);
                    self.record_left_orbital(relation, b, a, &mut next_id, &mut expected_pairs);
                }
            }
            let mut mark = p.checkpoint();
            for &u in prefix {
                if !self.split_from_point(relation, u, p, ctx) {
                    self.clear_refine();
                    return Ok(false);
                }
            }
            let mut queue = std::collections::VecDeque::new();
            while !p.is_discrete() && cascade_cells.len() < 64 {
                for (a, b) in p.split_events_since(mark) {
                    for cell in [a, b] {
                        if p.cell(cell).len() == 1 && !self.seen_cells[cell] {
                            self.seen_cells[cell] = true;
                            queue.push_back(cell);
                        }
                    }
                }
                mark = p.checkpoint();
                let Some(cell) = queue.pop_front() else {
                    break;
                };
                if p.cell(cell).len() != 1 {
                    continue;
                }
                let u = p.cell(cell)[0];
                cascade_cells.push(cell);
                self.points_buf.push(u);
                for idx in 0..self.points_buf.len() {
                    let prev = self.points_buf[idx];
                    self.record_left_orbital(relation, prev, u, &mut next_id, &mut expected_pairs);
                    self.record_left_orbital(relation, u, prev, &mut next_id, &mut expected_pairs);
                }
                if !self.split_from_point(relation, u, p, ctx) {
                    self.clear_refine();
                    return Ok(false);
                }
            }
            if self.left_levels.len() <= depth {
                self.left_levels
                    .resize_with(depth + 1, NormalizerLevel::default);
            }
            self.left_levels[depth] = NormalizerLevel {
                prefix: prefix.to_vec(),
                cascade_cells,
                expected_pairs,
            };
            self.clear_refine();
            return Ok(true);
        }

        let Some(cascade_len) = self.left_levels.get(depth).map(|l| l.cascade_cells.len()) else {
            return Ok(false);
        };
        // The pairs among the first `k` prefix points are verified against
        // the first `k(k+1)` expected pairs, and those are a function of the
        // first `k` left points alone: the left side numbers the classes in
        // the order it meets them, over the pairs `(i, j <= i)` in order.
        // Verifying is a deterministic sequence of assignments that each
        // step only extends, so the state after the first `k` levels depends
        // only on the right points and left points `..k`. It is kept between
        // calls (`right_marks`), and a call resumes after the longest prefix
        // on which both agree, with exactly the state it would have reached
        // from scratch. A failure keeps the levels that passed.
        let left_prefix = &self.left_levels[depth].prefix;
        let common = self
            .right_verified
            .iter()
            .zip(&self.right_verified_left)
            .zip(prefix.iter().zip(left_prefix))
            .take_while(|((a, b), (x, y))| a == x && b == y)
            .count();
        self.rollback_refine(self.right_marks[common]);
        self.right_verified.truncate(common);
        self.right_verified_left.truncate(common);
        self.right_marks.truncate(common + 1);
        // Entries before level `i`: `2 * (1 + 2 + ... + i) = i(i + 1)`.
        let mut cursor = common * (common + 1);
        for i in common..depth {
            let x = prefix[i];
            for &y in &prefix[..=i] {
                let exp_ab = self.left_levels[depth].expected_pairs[cursor];
                let exp_ba = self.left_levels[depth].expected_pairs[cursor + 1];
                cursor += 2;
                if !self.verify_right_orbital(relation, x, y, exp_ab)
                    || !self.verify_right_orbital(relation, y, x, exp_ba)
                {
                    self.rollback_refine(self.right_marks[i]);
                    return Ok(false);
                }
            }
            self.right_verified.push(x);
            self.right_verified_left
                .push(self.left_levels[depth].prefix[i]);
            self.right_marks.push(self.refine_log.len());
        }
        // From here on, assignments are this call's own: undone on return.
        let verified = self.right_marks[depth];
        for &u in prefix {
            if !self.split_from_point(relation, u, p, ctx) {
                self.rollback_refine(verified);
                return Ok(false);
            }
        }
        for step in 0..cascade_len {
            let cell = self.left_levels[depth].cascade_cells[step];
            if cell >= p.degree()
                || p.cell_of(p.vertices()[cell]) != cell
                || p.cell(cell).len() != 1
            {
                self.rollback_refine(verified);
                return Ok(false);
            }
            let u = p.cell(cell)[0];
            self.points_buf.push(u);
            for idx in 0..self.points_buf.len() {
                let prev = self.points_buf[idx];
                let exp_ab = self.left_levels[depth].expected_pairs[cursor];
                let exp_ba = self.left_levels[depth].expected_pairs[cursor + 1];
                cursor += 2;
                if !self.verify_right_orbital(relation, prev, u, exp_ab)
                    || !self.verify_right_orbital(relation, u, prev, exp_ba)
                {
                    self.rollback_refine(verified);
                    return Ok(false);
                }
            }
            if !self.split_from_point(relation, u, p, ctx) {
                self.rollback_refine(verified);
                return Ok(false);
            }
        }
        self.rollback_refine(verified);
        Ok(true)
    }
    fn filter_candidates(&mut self, ctx: &BranchContext<'_>, allowed: &mut [bool]) -> Result<()> {
        let Some(relation) = self.orbitals else {
            return Ok(());
        };
        let common = self
            .left_path
            .iter()
            .zip(&self.right_path)
            .zip(ctx.left_prefix.iter().zip(ctx.right_prefix))
            .take_while(|((a, b), (x, y))| a == x && b == y)
            .count();
        self.rollback(self.marks[common]);
        self.left_path.truncate(common);
        self.right_path.truncate(common);
        self.marks.truncate(common + 1);
        for i in common..ctx.left_prefix.len() {
            let a = ctx.left_prefix[i];
            let x = ctx.right_prefix[i];
            for j in 0..=i {
                let b = ctx.left_prefix[j];
                let y = ctx.right_prefix[j];
                if !self.record(relation.at(a, b), relation.at(x, y))
                    || !self.record(relation.at(b, a), relation.at(y, x))
                {
                    self.rollback(self.marks[i]);
                    allowed.fill(false);
                    return Ok(());
                }
            }
            self.left_path.push(a);
            self.right_path.push(x);
            self.marks.push(self.log.len());
        }
        let mark = self.log.len();
        for (candidate, keep) in allowed.iter_mut().enumerate() {
            if !*keep {
                continue;
            }
            let y = candidate as u32;
            let mut valid =
                self.record(relation.at(ctx.next_left, ctx.next_left), relation.at(y, y));
            for (i, &b) in ctx.left_prefix.iter().enumerate() {
                valid &= self.record(
                    relation.at(b, ctx.next_left),
                    relation.at(ctx.right_prefix[i], y),
                );
                valid &= self.record(
                    relation.at(ctx.next_left, b),
                    relation.at(y, ctx.right_prefix[i]),
                );
                if !valid {
                    break;
                }
            }
            *keep = valid;
            self.rollback(mark);
        }
        Ok(())
    }
    fn check(&mut self, p: &Permutation) -> bool {
        normalizes(self.group, p, &mut self.workspace)
    }
}

pub struct SubgroupResult {
    pub group: PermutationGroup,
    pub stats: SearchStats,
    pub rbase: RBase,
}
pub struct TransporterResult {
    pub permutation: Option<Permutation>,
    pub stats: SearchStats,
    pub rbase: RBase,
}
/// The order a search counted is trusted only if every refiner is certified
/// equivariant (see `Refiner::certified_equivariant`).
fn certificate(refiners: &[&dyn Refiner]) -> OrderCertificate {
    if refiners.iter().all(|r| r.certified_equivariant()) {
        OrderCertificate::Trusted
    } else {
        OrderCertificate::Untrusted
    }
}
pub struct SearchProblem<'a> {
    degree: usize,
    refiners: Vec<&'a dyn Refiner>,
}
impl<'a> SearchProblem<'a> {
    pub fn new(degree: usize) -> Self {
        Self {
            degree,
            refiners: vec![],
        }
    }
    pub fn with_refiner(mut self, refiner: &'a dyn Refiner) -> Result<Self> {
        if refiner.degree() != self.degree {
            return Err(Error::DegreeMismatch {
                expected: self.degree,
                actual: refiner.degree(),
            });
        }
        self.refiners.push(refiner);
        Ok(self)
    }
    /// For subgroup search each refiner must have identical Left/Right objects.
    pub fn subgroup(&self, config: SearchConfig) -> Result<SubgroupResult> {
        let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
        let raw = subgroup_search(self.degree, &self.refiners, config)?;
        let group = PermutationGroup::with_base_and_exact_order_from(
            self.degree,
            raw.generators,
            &raw.rbase.points,
            raw.order.as_ref(),
            certificate(&self.refiners),
        )?;
        let mut stats = raw.stats;
        stats.group_rebuilds = 1;
        caylex_core::resources::checkpoint()?;
        stats.elapsed_ns = scope.elapsed_ns();
        Ok(SubgroupResult {
            group,
            stats,
            rbase: raw.rbase,
        })
    }
    pub fn transporter(&self, config: SearchConfig) -> Result<TransporterResult> {
        let raw = transporter_search(self.degree, &self.refiners, config)?;
        Ok(TransporterResult {
            permutation: raw.representative,
            stats: raw.stats,
            rbase: raw.rbase,
        })
    }
}
/// A result that needed no search. The reference base is the group's own.
fn without_search(
    group: &PermutationGroup,
    scope: &caylex_core::ResourceScope,
) -> Result<SubgroupResult> {
    caylex_core::resources::checkpoint()?;
    Ok(SubgroupResult {
        group: group.clone(),
        stats: SearchStats {
            early_exits: 1,
            elapsed_ns: scope.elapsed_ns(),
            ..SearchStats::default()
        },
        rbase: RBase {
            points: group.base().to_vec(),
            order: (0..group.degree() as u32).collect(),
            trace: Vec::new(),
            partitions: Vec::new(),
        },
    })
}
fn same_degree(g: &PermutationGroup, h: &PermutationGroup) -> Result<()> {
    if g.degree() != h.degree() {
        return Err(Error::DegreeMismatch {
            expected: g.degree(),
            actual: h.degree(),
        });
    }
    Ok(())
}
/// `G ∩ H`. If one group contains the other (decided exactly by sifting its
/// generators through the other's chain), the smaller group is the answer.
pub fn intersection(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    same_degree(g, h)?;
    // Lagrange: containment needs the order to divide; comparing is enough
    // to skip the hopeless direction.
    if h.order() <= g.order() && h.is_subgroup_of(g)? {
        return without_search(h, &scope);
    }
    if g.order() <= h.order() && g.is_subgroup_of(h)? {
        return without_search(g, &scope);
    }
    let a = GroupRefiner::new(g);
    let b = GroupRefiner::new(h);
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
/// `C_G(H)`. `G` centralizes `H` iff every generator of `G` commutes with
/// every generator of `H`; then the centralizer is `G` itself.
pub fn centralizer(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    same_degree(g, h)?;
    let commute = |x: &Permutation, y: &Permutation| {
        let (x, y) = (x.images(), y.images());
        (0..x.len()).all(|v| y[x[v] as usize] == x[y[v] as usize])
    };
    if g.generators()
        .all(|x| h.generators().all(|y| commute(x, y)))
    {
        return without_search(g, &scope);
    }
    let a = GroupRefiner::new(g);
    let b = CentralizerRefiner::new(h)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn center(g: &PermutationGroup, config: SearchConfig) -> Result<SubgroupResult> {
    centralizer(g, g, config)
}
/// `N_G(H)`. `G` normalizes `H` iff every generator of `G` conjugates every
/// generator of `H` into `H` (conjugation preserves the finite order, so
/// inclusion is equality); then the normalizer is `G` itself.
pub fn normalizer(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    same_degree(g, h)?;
    let mut workspace = MembershipWorkspace::default();
    let mut normalized = true;
    for x in g.generators() {
        caylex_core::resources::checkpoint()?;
        if !normalizes(h, x, &mut workspace) {
            normalized = false;
            break;
        }
    }
    if normalized {
        return without_search(g, &scope);
    }
    let a = GroupRefiner::new(g);
    let b = NormalizerRefiner::new(h);
    // N_G(H) = G ∩ N_Sym(H). When the full normalizer is known explicitly
    // and lies in G, it is the answer; otherwise the search below intersects.
    if let Some(full) = &b.regular_normalizer {
        if full.order() <= g.order() && full.is_subgroup_of(g)? {
            return without_search(full, &scope);
        }
    }
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn set_stabilizer(
    g: &PermutationGroup,
    set: &[u32],
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = SetRefiner::stabilizer(g.degree(), set)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn tuple_stabilizer(
    g: &PermutationGroup,
    tuple: &[u32],
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = TupleRefiner::stabilizer(g.degree(), tuple)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn set_transporter(
    g: &PermutationGroup,
    left: &[u32],
    right: &[u32],
    config: SearchConfig,
) -> Result<TransporterResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = SetRefiner::new(g.degree(), left, right)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .transporter(config)
}
pub fn tuple_transporter(
    g: &PermutationGroup,
    left: &[u32],
    right: &[u32],
    config: SearchConfig,
) -> Result<TransporterResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = TupleRefiner::new(g.degree(), left, right)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .transporter(config)
}

/// `G_S` for a composite object `S` (nested sets, tuples, points and
/// constants), searched with the extra-vertex refiner of [`ExtraVertexRefiner`].
pub fn structure_stabilizer(
    g: &PermutationGroup,
    object: &Structure,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = ExtraVertexRefiner::structure(g.degree(), object)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
/// An element of `G` mapping the composite object `left` to `right`.
pub fn structure_transporter(
    g: &PermutationGroup,
    left: &Structure,
    right: &Structure,
    config: SearchConfig,
) -> Result<TransporterResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = ExtraVertexRefiner::structure_transporter(g.degree(), left, right)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .transporter(config)
}
/// The elements of `G` that extend to automorphisms of a coloured digraph on
/// the points `0..n` and `colors.len() - n` extra vertices.
pub fn extra_vertex_digraph_stabilizer(
    g: &PermutationGroup,
    colors: &[u32],
    arcs: &[(u32, u32, u32)],
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let _scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let a = GroupRefiner::new(g);
    let b = ExtraVertexRefiner::digraph(g.degree(), colors, arcs)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}

/// Version 2 orders leaves by exact refinement trace and then structural code.
/// Relative keys from the earlier coset-enumeration algorithm must be regenerated.
/// Version 3 (7.0.0) refines with Hopcroft's rule, which changes the trace
/// (see `CANONICAL_CODE_VERSION` 6); version-2 keys must be regenerated.
pub const RELATIVE_CANONICAL_CODE_VERSION: u32 = 3;

#[derive(Clone, Debug)]
pub struct CanonicalInGroupResult {
    pub stabilizer: PermutationGroup,
    pub canonical_label: Permutation,
    pub canonical_code: Vec<u64>,
    pub stats: SearchStats,
    pub rbase: RBase,
}

/// Canonicalize a structural refiner (e.g. `Graph`, `ColoredDigraph`, `SetRefiner`)
/// relative to a subgroup `g <= Sym(n)` rather than the full symmetric group.
/// Two objects in the same `g`-orbit receive the same `canonical_code`, and
/// `left.canonical_label.compose(&right.canonical_label.inverse())` is an
/// element of `g` transporting `left` to `right`.
/// Uses one partition/refinement/trace search, with equivariant orbit colors
/// from prefix stabilizers and exact right-coset normalization at leaves.
/// Canonical orbit refinement remains enabled with dynamic_constraints=false
/// so pruning switches do not change the canonical-ordering convention.
pub fn canonical_in_group(
    g: &PermutationGroup,
    refiner: &dyn Refiner,
    config: SearchConfig,
) -> Result<CanonicalInGroupResult> {
    let scope = caylex_core::ResourceScope::enter(config.resource_limits())?;
    let n = g.degree();
    if refiner.degree() != n {
        return Err(Error::DegreeMismatch {
            expected: n,
            actual: refiner.degree(),
        });
    }
    if !refiner.is_stabilizer() || !refiner.supports_canonicalization() {
        return Err(Error::InvalidConstraint(
            "canonical_in_group requires a structural stabilizer refiner".into(),
        ));
    }
    let in_group = GroupRefiner::new(g);
    let raw = canonical_search(n, &[&in_group, refiner], config)?;
    let stabilizer = PermutationGroup::with_base_and_exact_order_from(
        n,
        raw.generators,
        &raw.rbase.points,
        raw.order.as_ref(),
        certificate(&[&in_group, refiner]),
    )?;
    let mut stats = raw.stats;
    stats.group_rebuilds += 1;
    let (canonical_label, canonical_code) = if stabilizer.order() == g.order() {
        let order: Vec<_> = (0..n as u32).collect();
        let mut code = Vec::new();
        refiner.append_code(&order, Side::Left, &mut code);
        (Permutation::identity(n)?, code)
    } else {
        (
            Permutation::new(raw.canonical_order)?.inverse(),
            raw.canonical_code,
        )
    };
    caylex_core::resources::checkpoint()?;
    stats.elapsed_ns = scope.elapsed_ns();
    Ok(CanonicalInGroupResult {
        stabilizer,
        canonical_label,
        canonical_code,
        stats,
        rbase: raw.rbase,
    })
}
