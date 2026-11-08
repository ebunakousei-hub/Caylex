//! Composable exact group constraints over the common backtracking engine.
//! The first implementation uses conservative orbit/structure refiners and exact
//! leaf checks; it does not claim Vole's full set of specialized refiners.
pub use caylex_backtrack::{
    BranchContext, ColoredCsrView, Partition, RBase, RefinementContext, Refiner, RefinerSession,
    SearchConfig, SearchStats, Side,
};
use caylex_backtrack::{subgroup_search, transporter_search};
use caylex_bsgs::{MembershipWorkspace, PermutationGroup, PrefixSifter};
use caylex_core::{Error, Result, validate_degree};
use caylex_graph::ColoredDigraph;
use caylex_permutation::Permutation;
use std::collections::HashMap;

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
    fn degree(&self) -> usize {
        self.group.degree()
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        ctx.split_by_labels(p, &self.colors, 0)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.group.contains(p).unwrap_or(false)
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        Box::new(GroupSession {
            group: self.group,
            sifter: None,
            labels: vec![],
            workspace: MembershipWorkspace::default(),
            counts: HashMap::with_capacity(2 * self.group.degree()),
        })
    }
}
struct GroupSession<'a> {
    group: &'a PermutationGroup,
    sifter: Option<PrefixSifter>,
    labels: Vec<Vec<u32>>,
    workspace: MembershipWorkspace,
    counts: HashMap<(usize, u32), i32>,
}
impl RefinerSession for GroupSession<'_> {
    fn prepare(&mut self, rbase: &RBase) -> Result<u64> {
        let aligned = self.group.rebased(&rbase.points)?;
        self.labels = (0..rbase.points.len())
            .map(|d| aligned.stabilizer_orbit_labels(d))
            .collect::<Result<_>>()?;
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
        let labels = &self.labels[depth];
        let inverse = sifter.inverse_representative();
        // Virtual paired refinement by (structural cell, stabilizer orbit).
        // Keeping this separate from the structural trace preserves its RBase
        // schedule while enforcing the same necessary orbit-cell counts.
        self.counts.clear();
        for (v, &label) in labels.iter().enumerate() {
            *self.counts.entry((ctx.left_cells[v], label)).or_default() += 1;
        }
        for (y, &x) in inverse.iter().enumerate() {
            *self
                .counts
                .entry((ctx.right_partition.cell_of(y as u32), labels[x as usize]))
                .or_default() -= 1;
        }
        if self.counts.values().any(|&count| count != 0) {
            allowed.fill(false);
            return Ok(());
        }
        for (v, keep) in allowed.iter_mut().enumerate() {
            *keep &= sifter.allows_next(v as u32);
        }
        Ok(())
    }
    fn check(&mut self, p: &Permutation) -> bool {
        self.group
            .contains_with_workspace(p, &mut self.workspace)
            .unwrap_or(false)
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
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn supports_canonicalization(&self) -> bool {
        self.is_stabilizer()
    }
    fn degree(&self) -> usize {
        self.left.len()
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        ctx.split_by_labels(
            p,
            if side == Side::Left {
                &self.left
            } else {
                &self.right
            },
            0,
        )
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
        Ok(Self {
            degree,
            left: left.to_vec(),
            right: right.to_vec(),
            left_labels: labels(degree, left)?,
            right_labels: labels(degree, right)?,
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
    fn is_stabilizer(&self) -> bool {
        self.left == self.right
    }
    fn degree(&self) -> usize {
        self.degree
    }
    fn refine(&self, p: &mut Partition, side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        ctx.split_by_labels(
            p,
            if side == Side::Left {
                &self.left_labels
            } else {
                &self.right_labels
            },
            0,
        )
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        p.degree() == self.degree
            && self.left.len() == self.right.len()
            && self
                .left
                .iter()
                .zip(&self.right)
                .all(|(&a, &b)| p.images()[a as usize] == b)
    }
}

pub struct CentralizerRefiner {
    relation: ColoredDigraph,
}
impl CentralizerRefiner {
    pub fn new(group: &PermutationGroup) -> Result<Self> {
        let mut arcs = Vec::new();
        for (i, g) in group.generators().enumerate() {
            let color = u32::try_from(i)
                .map_err(|_| Error::InvalidConstraint("too many generators".into()))?;
            for (v, &w) in g.images().iter().enumerate() {
                arcs.push((v as u32, w, color));
            }
        }
        Ok(Self {
            relation: ColoredDigraph::new(vec![0; group.degree()], &arcs)?,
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
}
impl<'a> NormalizerRefiner<'a> {
    pub fn new(group: &'a PermutationGroup) -> Self {
        Self {
            group,
            colors: orbit_labels(group, true),
            orbitals: OrbitalRelation::new(group),
        }
    }
}
impl Refiner for NormalizerRefiner<'_> {
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn degree(&self) -> usize {
        self.group.degree()
    }
    fn refine(&self, p: &mut Partition, _side: Side, ctx: &mut RefinementContext<'_>) -> bool {
        ctx.split_by_labels(p, &self.colors, 0)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        normalizes(self.group, p, &mut MembershipWorkspace::default())
    }
    fn session(&self) -> Box<dyn RefinerSession + '_> {
        let count = self.orbitals.as_ref().map_or(0, |r| r.classes);
        Box::new(NormalizerSession {
            group: self.group,
            orbitals: self.orbitals.as_ref(),
            workspace: MembershipWorkspace::default(),
            forward: vec![usize::MAX; count],
            inverse: vec![usize::MAX; count],
            log: Vec::with_capacity(count.min(1024)),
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
    labels: Vec<usize>,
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
        let mut classes = 0;
        let labels = (0..entries)
            .map(|i| {
                let r = root(&mut parent, i);
                if ids[r] == usize::MAX {
                    ids[r] = classes;
                    classes += 1;
                }
                ids[r]
            })
            .collect();
        Some(Self {
            degree: n,
            labels,
            classes,
        })
    }
    fn at(&self, a: u32, b: u32) -> usize {
        self.labels[a as usize * self.degree + b as usize]
    }
}
struct NormalizerSession<'a> {
    group: &'a PermutationGroup,
    orbitals: Option<&'a OrbitalRelation>,
    workspace: MembershipWorkspace,
    forward: Vec<usize>,
    inverse: Vec<usize>,
    log: Vec<(usize, usize)>,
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
}
impl RefinerSession for NormalizerSession<'_> {
    fn filter_candidates(&mut self, ctx: &BranchContext<'_>, allowed: &mut [bool]) -> Result<()> {
        let Some(relation) = self.orbitals else {
            return Ok(());
        };
        self.rollback(0);
        for (i, &a) in ctx.left_prefix.iter().enumerate() {
            for (j, &b) in ctx.left_prefix.iter().enumerate() {
                if !self.record(
                    relation.at(a, b),
                    relation.at(ctx.right_prefix[i], ctx.right_prefix[j]),
                ) {
                    allowed.fill(false);
                    return Ok(());
                }
            }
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
        let raw = subgroup_search(self.degree, &self.refiners, config)?;
        let group = PermutationGroup::with_base(self.degree, raw.generators, &raw.rbase.points)?;
        let mut stats = raw.stats;
        stats.group_rebuilds = 1;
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
pub fn intersection(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let a = GroupRefiner::new(g);
    let b = GroupRefiner::new(h);
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn centralizer(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let a = GroupRefiner::new(g);
    let b = CentralizerRefiner::new(h)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .subgroup(config)
}
pub fn normalizer(
    g: &PermutationGroup,
    h: &PermutationGroup,
    config: SearchConfig,
) -> Result<SubgroupResult> {
    let a = GroupRefiner::new(g);
    let b = NormalizerRefiner::new(h);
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
    let a = GroupRefiner::new(g);
    let b = TupleRefiner::new(g.degree(), left, right)?;
    SearchProblem::new(g.degree())
        .with_refiner(&a)?
        .with_refiner(&b)?
        .transporter(config)
}
