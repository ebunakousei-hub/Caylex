//! Conjugacy classes, automorphism groups and isomorphisms of permutation
//! groups, without enumerating the group.
//!
//! **Reduction.** Let `κ(x) = (order of x, size of its conjugacy class)`;
//! automorphisms and isomorphisms preserve `κ`. `Y` is the union of all
//! classes with `κ` in a set `K` chosen by a rule that reads only the values
//! of `κ` (so an isomorphism maps `Y_G` onto `Y_H`), with `⟨Y⟩ = G`: the
//! first single value of `κ`, by total size and then value, whose classes
//! generate `G`, or else the values accumulated in that order until they
//! do. `Aut(G)` acts on `Y` faithfully (an automorphism fixing a generating
//! set is trivial), and is returned as a permutation group on `Y`.
//!
//! **Exact test.** Let `T ⊆ Y` generate `G`, and enumerate every class of
//! `Y` from its representative by conjugating with elements of `T`
//! (`y = p^t`, `p` earlier). A bijection `π: Y_G → Y_H` is the restriction
//! of an isomorphism iff (1) `π(p^t) = π(p)^{π(t)}` along the enumeration,
//! with `π` given on the representatives by the images of `T`, and (2)
//! `t ↦ π(t)` extends to a homomorphism: `|⟨(t, π(t)) : t ∈ T⟩| = |G|` (the
//! first projection of that group is onto `G`, so it is injective iff the
//! orders agree, and then the homomorphism is the second projection after
//! its inverse). *Proof.* An isomorphism satisfies both. Conversely the
//! homomorphism `φ` of (2) agrees with `π` on `T`, on the representatives,
//! and by (1) and induction on all of `Y`; its image contains
//! `π(Y_G) = Y_H`, which generates `H`, and `|G| = |H|`.
//!
//! **Two searches**, chosen by the size of `Y` and commutativity:
//! - non-abelian `G` with `|Y| ≤ max_points`: partition backtrack on `Y` with the engine's
//!   ternary refiner for the colour `κ`, the arc `y → y⁻¹`, conjugation
//!   `(x, y) ↦ y^x` and the product where it lies in `Y` (all preserved by
//!   automorphisms), and the exact test at the leaves. It stores `2|Y|²`
//!   products.
//! - otherwise: the generating-tuple search of [`tuples`], with memory
//!   linear in `|Y|`: Hulpke's search modulo inner automorphisms for
//!   isomorphisms, and Sims's method (one automorphism per basic orbit
//!   point, pruned by the group found so far) for `Aut(G)`.
//!
//!
//! [`AutomorphismMethod`] can force either search (both are exact).
//!
//! **Conjugacy classes** ([`conjugacy_classes`]) are the orbits of the
//! enumerated group when `|G| ≤ max_class_enumeration`, and otherwise come
//! from random elements and their powers; the list is complete exactly when
//! the class sizes add up to `|G|`. Larger groups with very many classes
//! exceed the sample budget and are reported as errors, never answered
//! approximately.
mod classes;
mod frame;
mod tuples;

pub use classes::{ConjugacyClass, conjugacy_classes, conjugating_element};

use crate::SearchProblem;
use caylex_backtrack::{Partition, RefinementContext, Refiner, SearchConfig, Side};
use caylex_bsgs::PermutationGroup;
use caylex_core::{Error, GroupOrder, Result};
use caylex_graph::{TargetCell, TernaryRefiner};
use caylex_permutation::Permutation;
use frame::{Enumeration, Frame};

/// Which search [`automorphism_group`] and [`isomorphism`] use (see the
/// module documentation).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum AutomorphismMethod {
    /// Partition backtrack for non-abelian groups with `|Y| ≤ max_points`,
    /// the tuple search otherwise.
    #[default]
    Automatic,
    /// The partition backtrack on `Y × Y`, whatever the size of `Y`.
    PartitionBacktrack,
    /// The generating-tuple search.
    TupleSearch,
}

/// Limits for [`conjugacy_classes`], [`automorphism_group`] and
/// [`isomorphism`].
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub struct AutomorphismOptions {
    /// Limits of every backtrack search (conjugacy, centralizers, `Aut`).
    pub search: SearchConfig,
    pub method: AutomorphismMethod,
    /// Up to this `|Y|`, the partition backtrack on `Y` (which stores
    /// `2|Y|²` products) is used; beyond it, the tuple search.
    pub max_points: usize,
    /// The largest `|Y|` enumerated at all.
    pub max_enumerated: usize,
    /// Random elements drawn before the class list is declared incomplete.
    pub max_samples: usize,
    /// Up to this group order, classes are computed by enumerating the
    /// group (exact) instead of by random search.
    pub max_class_enumeration: usize,
    /// Candidate tuples the tuple search may test.
    pub max_leaves: usize,
    /// Seed of the random elements (results do not depend on it).
    pub seed: u64,
}
impl Default for AutomorphismOptions {
    fn default() -> Self {
        Self {
            search: SearchConfig::default(),
            method: AutomorphismMethod::Automatic,
            max_points: 2048,
            max_enumerated: 1 << 20,
            max_samples: 50_000,
            max_class_enumeration: 1 << 16,
            max_leaves: 100_000,
            seed: 0x0A07_6A0B_5EED_0001,
        }
    }
}
impl AutomorphismOptions {
    pub fn with_search(mut self, search: SearchConfig) -> Self {
        self.search = search;
        self
    }
    pub fn with_method(mut self, method: AutomorphismMethod) -> Self {
        self.method = method;
        self
    }
    pub fn with_max_points(mut self, points: usize) -> Self {
        self.max_points = points;
        self
    }
    pub fn with_max_samples(mut self, samples: usize) -> Self {
        self.max_samples = samples;
        self
    }
    pub fn with_max_class_enumeration(mut self, order: usize) -> Self {
        self.max_class_enumeration = order;
        self
    }
}

/// The exact test of the module documentation as a refiner that never
/// splits, for the leaves of the partition backtrack.
struct ExtensionCheck<'a> {
    left: &'a Frame,
    enumeration: &'a Enumeration,
    right: &'a Frame,
}
impl Refiner for ExtensionCheck<'_> {
    fn degree(&self) -> usize {
        self.left.size()
    }
    fn refine(&self, _: &mut Partition, _: Side, _: &mut RefinementContext<'_>) -> bool {
        true
    }
    fn reaches_fixpoint(&self) -> bool {
        true
    }
    fn depends_on_partition(&self) -> bool {
        false
    }
    fn is_stabilizer(&self) -> bool {
        std::ptr::eq(self.left, self.right)
    }
    fn is_satisfied(&self, p: &Permutation) -> bool {
        self.try_is_satisfied(p).unwrap_or(false)
    }
    fn try_is_satisfied(&self, p: &Permutation) -> Result<bool> {
        self.left.extends(self.enumeration, self.right, p.images())
    }
}

/// `Aut(G)`, acting faithfully on the invariant generating set `Y`.
pub struct AutomorphismGroup {
    frame: Frame,
    enumeration: Enumeration,
    group: PermutationGroup,
    inner: PermutationGroup,
}
impl AutomorphismGroup {
    /// `|Aut(G)|`.
    pub fn order(&self) -> GroupOrder {
        self.group.order()
    }
    /// `|Inn(G)| = |G : Z(G)|`.
    pub fn inner_order(&self) -> GroupOrder {
        self.inner.order()
    }
    /// `|Out(G)| = |Aut(G) : Inn(G)|`.
    pub fn outer_order(&self) -> GroupOrder {
        self.order()
            .div_exact(&self.inner_order())
            .expect("Inn(G) is a subgroup")
    }
    /// The points `Y` the group acts on.
    pub fn points(&self) -> &[Permutation] {
        &self.frame.points
    }
    /// `Aut(G)` as a permutation group on `Y` (point `i` is `points()[i]`).
    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }
    /// `Inn(G)` inside [`Self::group`].
    pub fn inner(&self) -> &PermutationGroup {
        &self.inner
    }
    /// The point of `Y` that `y` is, if any.
    pub fn point_of(&self, y: &Permutation) -> Option<u32> {
        self.frame.lookup(y)
    }
    /// A generating tuple of `G`: an automorphism is determined by the
    /// images of these.
    pub fn generating_tuple(&self) -> Vec<Permutation> {
        self.tuple_images(&Permutation::identity(self.frame.size()).expect("a valid degree"))
    }
    fn tuple_images(&self, a: &Permutation) -> Vec<Permutation> {
        self.enumeration
            .tuple
            .iter()
            .map(|&t| self.frame.points[a.images()[t as usize] as usize].clone())
            .collect()
    }
    /// The images of [`Self::generating_tuple`] under the automorphism `a`
    /// (an element of [`Self::group`]).
    pub fn images(&self, a: &Permutation) -> Vec<Permutation> {
        self.tuple_images(a)
    }
    /// The image of `x ∈ G` under the automorphism `a`, or `None` if `x` is
    /// not in `G`.
    pub fn apply(&self, a: &Permutation, x: &Permutation) -> Result<Option<Permutation>> {
        apply(
            &self.enumeration,
            &self.tuple_images(a),
            self.frame.group.degree(),
            x,
        )
    }
    /// Whether `a` is inner.
    pub fn is_inner(&self, a: &Permutation) -> Result<bool> {
        self.inner.contains(a)
    }
}

fn apply(
    enumeration: &Enumeration,
    images: &[Permutation],
    degree: usize,
    x: &Permutation,
) -> Result<Option<Permutation>> {
    if x.degree() != enumeration.source.degree() {
        return Ok(None);
    }
    match enumeration.source.factorize_in_input_generators(x)? {
        None => Ok(None),
        Some(slp) => Ok(Some(slp.evaluate_on(degree, images)?)),
    }
}

/// The frame of `g` with the search the size of its `Y` calls for, and the
/// enumeration that search uses.
fn prepare(
    g: &PermutationGroup,
    options: &AutomorphismOptions,
) -> Result<(Frame, Enumeration, bool)> {
    let frame = Frame::new(g, options, options.max_enumerated)?;
    // An abelian group has trivial conjugation, so the structure on `Y × Y`
    // refines poorly while its usually large `Out(G)` suits Sims's method
    // (measured: `C2^10` 4.95 s against 0.33 s); otherwise the partition
    // backtrack is the robust choice up to `max_points` (`A16` 1.8 s against
    // 262 s). See docs/autgroup-2026-11-27.md.
    let generators: Vec<&Permutation> = g.generators().collect();
    let abelian = generators.iter().all(|a| {
        generators
            .iter()
            .all(|b| a.compose(b).ok() == b.compose(a).ok())
    });
    let partition = match options.method {
        AutomorphismMethod::PartitionBacktrack => true,
        AutomorphismMethod::TupleSearch => false,
        _ => !abelian && frame.size() <= options.max_points,
    };
    let tuple = if partition {
        frame.tuple_with_roots()?
    } else {
        tuples::short_tuple(&frame)?
    };
    let enumeration = frame.enumeration(tuple)?;
    Ok((frame, enumeration, partition))
}

/// `Aut(G)` (see the module documentation for the two searches).
pub fn automorphism_group(
    g: &PermutationGroup,
    options: &AutomorphismOptions,
) -> Result<AutomorphismGroup> {
    let _scope = caylex_core::ResourceScope::enter(options.search.resource_limits())?;
    let (frame, enumeration, partition) = prepare(g, options)?;
    let size = frame.size();
    let inner = frame.inner(&enumeration.tuple)?;
    let group = if size == 0 {
        inner.clone()
    } else if partition {
        let structure = frame.structure(&enumeration)?;
        let refiner = TernaryRefiner::new(&structure).with_target(TargetCell::Largest);
        let check = ExtensionCheck {
            left: &frame,
            enumeration: &enumeration,
            right: &frame,
        };
        SearchProblem::new(size)
            .with_refiner(&refiner)?
            .with_refiner(&check)?
            .subgroup(options.search)?
            .group
    } else {
        tuples::TupleSearch::new(&frame, &enumeration, &frame, options)?.automorphisms(&inner)?
    };
    for generator in inner.generators() {
        if !group.contains(generator)? {
            return Err(Error::Verification(
                "an inner automorphism was missed".into(),
            ));
        }
    }
    let center = crate::center(g, options.search)?.group;
    if g.order().div_exact(&center.order()) != Some(inner.order()) {
        return Err(Error::Verification(
            "|Inn(G)| differs from |G : Z(G)|".into(),
        ));
    }
    Ok(AutomorphismGroup {
        frame,
        enumeration,
        group,
        inner,
    })
}

/// An isomorphism `G → H`, given by the images of a generating tuple of `G`.
pub struct GroupIsomorphism {
    enumeration: Enumeration,
    tuple: Vec<Permutation>,
    images: Vec<Permutation>,
    target_degree: usize,
}
impl GroupIsomorphism {
    /// The generating tuple of `G` the isomorphism is given on.
    pub fn generating_tuple(&self) -> &[Permutation] {
        &self.tuple
    }
    /// The images of [`Self::generating_tuple`] in `H`.
    pub fn images(&self) -> &[Permutation] {
        &self.images
    }
    /// The image of `x ∈ G`, or `None` if `x` is not in `G`.
    pub fn apply(&self, x: &Permutation) -> Result<Option<Permutation>> {
        apply(&self.enumeration, &self.images, self.target_degree, x)
    }
}

/// An isomorphism `G → H` of abstract groups, or `None` if there is none.
pub fn isomorphism(
    g: &PermutationGroup,
    h: &PermutationGroup,
    options: &AutomorphismOptions,
) -> Result<Option<GroupIsomorphism>> {
    let _scope = caylex_core::ResourceScope::enter(options.search.resource_limits())?;
    if g.order() != h.order() {
        return Ok(None);
    }
    let (left, enumeration, partition) = prepare(g, options)?;
    let right = Frame::new(h, options, options.max_enumerated)?;
    if left.class_invariants != right.class_invariants
        || left.kappas != right.kappas
        || left.size() != right.size()
    {
        return Ok(None);
    }
    let tuple: Vec<Permutation> = enumeration
        .tuple
        .iter()
        .map(|&t| left.points[t as usize].clone())
        .collect();
    let images = if left.size() == 0 {
        Some(Vec::new())
    } else if partition {
        let right_enumeration = right.enumeration(right.tuple_with_roots()?)?;
        let (a, b) = (
            left.structure(&enumeration)?,
            right.structure(&right_enumeration)?,
        );
        let refiner = TernaryRefiner::transporter(&a, &b)?.with_target(TargetCell::Largest);
        let check = ExtensionCheck {
            left: &left,
            enumeration: &enumeration,
            right: &right,
        };
        let found = SearchProblem::new(left.size())
            .with_refiner(&refiner)?
            .with_refiner(&check)?
            .transporter(options.search)?
            .permutation;
        found.map(|pi| {
            enumeration
                .tuple
                .iter()
                .map(|&t| right.points[pi.images()[t as usize] as usize].clone())
                .collect::<Vec<_>>()
        })
    } else {
        tuples::TupleSearch::new(&left, &enumeration, &right, options)?.isomorphism()?
    };
    Ok(images.map(|images| GroupIsomorphism {
        enumeration,
        tuple,
        images,
        target_degree: h.degree(),
    }))
}
