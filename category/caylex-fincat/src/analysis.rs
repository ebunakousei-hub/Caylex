//! `Aut(C)`, canonical forms, certified isomorphisms, and skeletons (for
//! equivalence), computed by the engine's canonical search on the category
//! encoded as a ternary structure ([`crate::refine`]).
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use crate::refine::encode;
use caylex_backtrack::{Refiner, canonical_search};
use caylex_bsgs::{OrderCertificate, PermutationGroup};
use caylex_core::{GroupOrder, ResourceScope};
use caylex_cset::Budget;
use caylex_graph::{TERNARY_CODE_VERSION, TargetCell, TernaryRefiner};
use caylex_permutation::Permutation;
use std::sync::OnceLock;

/// Version of [`FinCatCanonicalForm`]: equal forms (of the same version)
/// mean isomorphic categories. Raise it whenever the encoding or the search
/// settings change; forms also record the engine's `TERNARY_CODE_VERSION`.
///
/// Version 3 (2026-11-27) encodes the category for the engine's
/// `TernaryStructure` and branches on the largest cell; version 2 used a
/// refiner of its own with the same refinement, version 1 a digraph with a
/// vertex per composable pair.
pub const FINCAT_CANONICAL_CODE_VERSION: u32 = 3;
/// The engine's branching rule used for categories (see
/// `docs/autgroup-2026-11-27.md` for the measurements).
const TARGET: TargetCell = TargetCell::Largest;

/// A pair of maps on objects and on morphisms.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FunctorMap {
    pub objects: Vec<u32>,
    pub morphisms: Vec<u32>,
}
impl FunctorMap {
    /// Whether this is an isomorphism of categories `from -> to` by
    /// definition: bijections on objects and on morphisms that preserve
    /// domains, codomains, identities and every composite. `O(o + m + P)`
    /// for `P` composable pairs.
    pub fn is_isomorphism(&self, from: &ValidatedFinCat, to: &ValidatedFinCat) -> bool {
        let bijection = |map: &[u32], n: usize, m: usize| {
            let mut hit = vec![false; m];
            map.len() == n
                && n == m
                && map
                    .iter()
                    .all(|&y| (y as usize) < m && !std::mem::replace(&mut hit[y as usize], true))
        };
        let (o, m) = (from.object_count(), from.morphism_count());
        if !bijection(&self.objects, o, to.object_count())
            || !bijection(&self.morphisms, m, to.morphism_count())
        {
            return false;
        }
        let (sigma, tau) = (&self.objects, &self.morphisms);
        (0..m as u32).all(|f| {
            let image = tau[f as usize];
            to.dom(image) == sigma[from.dom(f) as usize]
                && to.cod(image) == sigma[from.cod(f) as usize]
        }) && (0..o as u32)
            .all(|c| tau[from.identity(c) as usize] == to.identity(sigma[c as usize]))
            && (0..m as u32).all(|f| {
                let row = from.leaving(from.cod(f)).iter().zip(from.row_of(f));
                row.into_iter().all(|(&g, &h)| {
                    to.then(tau[f as usize], tau[g as usize]) == Some(tau[h as usize])
                })
            })
    }
    pub(crate) fn from_vertices(category: &ValidatedFinCat, images: &[u32]) -> Self {
        let o = category.object_count();
        Self {
            objects: images[..o].to_vec(),
            morphisms: (0..category.morphism_count())
                .map(|f| images[o + f] - o as u32)
                .collect(),
        }
    }
}

/// `Aut(C)`, as a permutation group on the `o + m` points of the search:
/// object `c` is point `c` and morphism `f` is point `o + f`.
#[derive(Clone, Debug)]
pub struct FinCatAutomorphisms {
    group: PermutationGroup,
    objects: usize,
    morphisms: usize,
    /// The orbits of the group on all points, computed on first use and
    /// shared by [`Self::object_orbits`] and [`Self::morphism_orbits`].
    orbits: OnceLock<Vec<Vec<u32>>>,
}
impl FinCatAutomorphisms {
    pub fn order(&self) -> GroupOrder {
        self.group.order()
    }
    /// The group on objects and morphisms (see the type documentation).
    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }
    /// The orbits on objects, each sorted, ordered by their least object.
    pub fn object_orbits(&self) -> Vec<Vec<u32>> {
        self.orbits_in(0, self.objects)
    }
    /// The orbits on morphisms, each sorted, ordered by their least morphism.
    pub fn morphism_orbits(&self) -> Vec<Vec<u32>> {
        self.orbits_in(self.objects, self.objects + self.morphisms)
    }
    fn orbits_in(&self, start: usize, end: usize) -> Vec<Vec<u32>> {
        let all = self.orbits.get_or_init(|| self.group.orbits());
        let mut orbits: Vec<Vec<u32>> = all
            .iter()
            .filter(|orbit| {
                orbit
                    .first()
                    .is_some_and(|&x| (start..end).contains(&(x as usize)))
            })
            .map(|orbit| {
                let mut local: Vec<u32> = orbit.iter().map(|&x| x - start as u32).collect();
                local.sort_unstable();
                local
            })
            .collect();
        orbits.sort_unstable();
        orbits
    }
}

/// A complete invariant of finite categories up to isomorphism.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FinCatCanonicalForm {
    pub version: u32,
    /// The engine's `TERNARY_CODE_VERSION`.
    pub engine_version: u32,
    pub objects: usize,
    pub morphisms: usize,
    pub code: Vec<u64>,
}

/// The result of [`ValidatedFinCat::analyze`].
#[derive(Clone, Debug)]
pub struct FinCatAnalysis {
    pub automorphisms: FinCatAutomorphisms,
    pub canonical_form: FinCatCanonicalForm,
    /// Point (object or morphism) -> its position in the canonical form.
    canonical_label: Permutation,
}

/// A skeleton of a category: the full subcategory on one object of each
/// isomorphism class (the least one).
#[derive(Clone, Debug)]
pub struct Skeleton {
    pub category: ValidatedFinCat,
    /// The object of the original category behind each skeleton object.
    pub representatives: Vec<u32>,
    /// The skeleton object of each original object's class.
    pub class_of: Vec<u32>,
    /// The original morphism behind each skeleton morphism.
    pub morphisms: Vec<u32>,
}

impl ValidatedFinCat {
    /// `Aut(C)` (exact automorphisms, category/docs/architecture.md §7-1)
    /// and the canonical form, by one canonical search on objects and
    /// morphisms. Generators are checked as automorphisms at the leaves;
    /// the order counted by the search certifies the chain, which is
    /// sampled ([`OrderCertificate::Untrusted`]) because the refiner is not
    /// one of the engine's audited ones.
    pub fn analyze(&self, budget: &Budget) -> Result<FinCatAnalysis> {
        self.analyze_keeping(budget, None)
    }
    /// [`Self::analyze`], keeping at most `max_depth` parent states on the
    /// search path (`None`: as many as the memory budget allows). Forms are
    /// comparable only under the same setting; tests use it to exercise the
    /// refinement from scratch below the kept depth.
    #[doc(hidden)]
    pub fn analyze_keeping(
        &self,
        budget: &Budget,
        max_depth: Option<usize>,
    ) -> Result<FinCatAnalysis> {
        let config = budget.search_config();
        let _scope = ResourceScope::enter(config.resource_limits())?;
        let structure = encode(self)?;
        let mut refiner = TernaryRefiner::new(&structure).with_target(TARGET);
        if let Some(depth) = max_depth {
            refiner = refiner.keep_depth(depth);
        }
        let degree = refiner.degree();
        let raw = canonical_search(degree, &[&refiner], config)?;
        let group = PermutationGroup::with_base_and_exact_order_from(
            degree,
            raw.generators,
            &raw.rbase.points,
            raw.order.as_ref(),
            OrderCertificate::Untrusted,
        )?;
        let mut images = vec![0; degree];
        for (i, &v) in raw.canonical_order.iter().enumerate() {
            images[v as usize] = i as u32;
        }
        Ok(FinCatAnalysis {
            automorphisms: FinCatAutomorphisms {
                group,
                objects: self.object_count(),
                morphisms: self.morphism_count(),
                orbits: OnceLock::new(),
            },
            canonical_form: FinCatCanonicalForm {
                version: FINCAT_CANONICAL_CODE_VERSION,
                engine_version: TERNARY_CODE_VERSION,
                objects: self.object_count(),
                morphisms: self.morphism_count(),
                code: raw.canonical_code,
            },
            canonical_label: Permutation::new(images)?,
        })
    }
    /// The generators of `Aut(C)`, as functor maps (each checked as an
    /// automorphism by the search). Fails with [`Error::CategoryMismatch`]
    /// if `automorphisms` belongs to a category of another size.
    pub fn automorphism_generators(
        &self,
        automorphisms: &FinCatAutomorphisms,
    ) -> Result<Vec<FunctorMap>> {
        if automorphisms.objects != self.object_count()
            || automorphisms.morphisms != self.morphism_count()
        {
            return Err(Error::CategoryMismatch);
        }
        Ok(automorphisms
            .group
            .generators()
            .map(|g| FunctorMap::from_vertices(self, g.images()))
            .collect())
    }
    /// Whether the counts that every isomorphism preserves agree (objects,
    /// morphisms, composable pairs); a cheap test before a canonical search.
    fn same_counts(&self, other: &Self) -> bool {
        self.object_count() == other.object_count()
            && self.morphism_count() == other.morphism_count()
            && self.composable_pairs() == other.composable_pairs()
    }
    /// An isomorphism of categories `self -> other`, or `None`. The map is
    /// checked by [`FunctorMap::is_isomorphism`] before it is returned.
    pub fn isomorphism_to(&self, other: &Self, budget: &Budget) -> Result<Option<FunctorMap>> {
        Ok(self
            .isomorphisms_to(&[other], budget)?
            .pop()
            .expect("one answer per category"))
    }
    /// [`Self::isomorphism_to`] for each of `others`, analyzing `self` once
    /// (at most `k + 1` canonical searches for `k` categories instead of
    /// `2k`; none for a category whose counts differ, and none at all if
    /// every count differs).
    pub fn isomorphisms_to(
        &self,
        others: &[&Self],
        budget: &Budget,
    ) -> Result<Vec<Option<FunctorMap>>> {
        let mut own: Option<FinCatAnalysis> = None;
        let mut out = Vec::with_capacity(others.len());
        for &other in others {
            if !self.same_counts(other) {
                out.push(None);
                continue;
            }
            let left = match &own {
                Some(left) => left,
                None => own.insert(self.analyze(budget)?),
            };
            let right = other.analyze(budget)?;
            out.push(self.isomorphism_from_labels(left, other, &right)?);
        }
        Ok(out)
    }
    /// The isomorphism `self -> other` from the canonical labels of their
    /// analyses, if the canonical forms agree, checked by definition.
    fn isomorphism_from_labels(
        &self,
        left: &FinCatAnalysis,
        other: &Self,
        right: &FinCatAnalysis,
    ) -> Result<Option<FunctorMap>> {
        if left.canonical_form != right.canonical_form {
            return Ok(None);
        }
        let images = left
            .canonical_label
            .compose(&right.canonical_label.inverse())?;
        let map = FunctorMap::from_vertices(self, images.images());
        if !map.is_isomorphism(self, other) {
            return Err(Error::CertificateRejected("isomorphism of categories"));
        }
        Ok(Some(map))
    }
    /// The least object isomorphic to each object. Objects `c`, `d` are
    /// isomorphic if some `f: c -> d` and `g: d -> c` have `f ; g = id_c`
    /// and `g ; f = id_d`; `g` is looked for in the row of `f` (the
    /// composites `f ; g` for `g` leaving `d`), so the cost is at most one
    /// pass over the table, `O(P)`.
    pub(crate) fn isomorphism_classes(&self) -> Vec<u32> {
        let o = self.object_count();
        let mut class_root: Vec<u32> = (0..o as u32).collect();
        for c in 0..o as u32 {
            let id_c = self.identity(c);
            for &f in self.leaving(c) {
                let d = self.cod(f);
                if d <= c || class_root[d as usize] != d {
                    continue;
                }
                let id_d = self.identity(d);
                let invertible = self
                    .leaving(d)
                    .iter()
                    .zip(self.row_of(f))
                    .any(|(&g, &fg)| fg == id_c && self.compose(g, f) == id_d);
                if invertible {
                    // Isomorphism is an equivalence relation, so `d` joins
                    // the class of `c`, whose least object is `c`'s root.
                    class_root[d as usize] = class_root[c as usize];
                }
            }
        }
        class_root
    }

    /// The skeleton keeps the least object of each isomorphism class
    /// (objects `c`, `d` with `f: c -> d`, `g: d -> c`, `f ; g = id_c` and
    /// `g ; f = id_d`) and all morphisms between kept objects. It is a full subcategory, so closed under composition, and
    /// its axioms are those of `C`. Every skeleton of `C` is isomorphic to
    /// this one, and `C ≃ D` iff their skeletons are isomorphic. Cost
    /// `O(P)` for the classes plus building the subcategory's table (none
    /// when every class is a single object: the skeleton is `C`).
    pub fn skeleton(&self) -> Result<Skeleton> {
        let o = self.object_count();
        let class_root = self.isomorphism_classes();
        if class_root.iter().enumerate().all(|(c, &r)| r as usize == c) {
            let identity: Vec<u32> = (0..o as u32).collect();
            return Ok(Skeleton {
                category: self.clone(),
                representatives: identity.clone(),
                class_of: identity,
                morphisms: (0..self.morphism_count() as u32).collect(),
            });
        }
        let representatives: Vec<u32> = (0..o as u32)
            .filter(|&c| class_root[c as usize] == c)
            .collect();
        let mut position = vec![u32::MAX; o];
        for (i, &c) in representatives.iter().enumerate() {
            position[c as usize] = i as u32;
        }
        let class_of = (0..o).map(|c| position[class_root[c] as usize]).collect();
        let morphisms: Vec<u32> = (0..self.morphism_count() as u32)
            .filter(|&f| {
                position[self.dom(f) as usize] != u32::MAX
                    && position[self.cod(f) as usize] != u32::MAX
            })
            .collect();
        let mut index = vec![u32::MAX; self.morphism_count()];
        for (i, &f) in morphisms.iter().enumerate() {
            index[f as usize] = i as u32;
        }
        // A full subcategory of a category satisfies its axioms.
        let category = Self::from_fn_proven(
            representatives.len(),
            morphisms
                .iter()
                .map(|&f| position[self.dom(f) as usize])
                .collect(),
            morphisms
                .iter()
                .map(|&f| position[self.cod(f) as usize])
                .collect(),
            representatives
                .iter()
                .map(|&c| index[self.identity(c) as usize])
                .collect(),
            |i, j| {
                self.then(morphisms[i as usize], morphisms[j as usize])
                    .map(|h| index[h as usize])
            },
        )?;
        Ok(Skeleton {
            category,
            representatives,
            class_of,
            morphisms,
        })
    }
    /// A complete invariant of categories up to equivalence: the canonical
    /// form of the skeleton.
    pub fn skeleton_canonical_form(&self, budget: &Budget) -> Result<FinCatCanonicalForm> {
        Ok(self.skeleton()?.category.analyze(budget)?.canonical_form)
    }
    pub fn is_equivalent_to(&self, other: &Self, budget: &Budget) -> Result<bool> {
        let (left, right) = (self.skeleton()?.category, other.skeleton()?.category);
        if !left.same_counts(&right) {
            return Ok(false);
        }
        Ok(left.analyze(budget)?.canonical_form == right.analyze(budget)?.canonical_form)
    }
}
