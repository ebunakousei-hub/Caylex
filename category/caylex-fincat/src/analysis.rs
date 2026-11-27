//! `Aut(C)`, canonical forms, certified isomorphisms, and skeletons (for
//! equivalence), computed by the engine's structural analysis of the
//! encoding ([`crate::encode`]).
use crate::category::{FinCatData, ValidatedFinCat};
use crate::encode::encode;
use crate::error::{Error, Result};
use caylex_bsgs::PermutationGroup;
use caylex_core::{GroupOrder, ResourceScope};
use caylex_cset::Budget;
use caylex_graph::STRUCTURAL_CANONICAL_CODE_VERSION;
use caylex_permutation::Permutation;

/// Version of [`FinCatCanonicalForm`]: equal forms (of the same version)
/// mean isomorphic categories. Raise it whenever the encoding changes;
/// forms also record the engine's `STRUCTURAL_CANONICAL_CODE_VERSION`.
pub const FINCAT_CANONICAL_CODE_VERSION: u32 = 1;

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
                from.leaving(from.cod(f)).iter().all(|&g| {
                    let h = from.then(f, g).expect("composable");
                    to.then(tau[f as usize], tau[g as usize]) == Some(tau[h as usize])
                })
            })
    }
    fn from_vertices(category: &ValidatedFinCat, images: &[u32]) -> Self {
        let o = category.object_count();
        Self {
            objects: images[..o].to_vec(),
            morphisms: (0..category.morphism_count())
                .map(|f| images[o + f] - o as u32)
                .collect(),
        }
    }
}

/// `Aut(C)`. Internally a permutation group on the vertices of the
/// encoding (objects, morphisms and composition triples), which it acts on
/// faithfully; exposed through its order, generators and orbits.
#[derive(Clone, Debug)]
pub struct FinCatAutomorphisms {
    group: PermutationGroup,
    objects: usize,
    morphisms: usize,
}
impl FinCatAutomorphisms {
    pub fn order(&self) -> GroupOrder {
        self.group.order()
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
        let mut orbits: Vec<Vec<u32>> = self
            .group
            .orbits()
            .into_iter()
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
    pub structural_version: u32,
    pub objects: usize,
    pub morphisms: usize,
    pub code: Vec<u64>,
}

/// The result of [`ValidatedFinCat::analyze`].
#[derive(Clone, Debug)]
pub struct FinCatAnalysis {
    pub automorphisms: FinCatAutomorphisms,
    pub canonical_form: FinCatCanonicalForm,
    /// Vertex of the encoding -> its position in the canonical form.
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
    /// and the canonical form, by the structural analysis of the encoding.
    pub fn analyze(&self, budget: &Budget) -> Result<FinCatAnalysis> {
        let config = budget.search_config();
        let _scope = ResourceScope::enter(config.resource_limits())?;
        let result = encode(self)?.analyze_structural(config)?;
        Ok(FinCatAnalysis {
            automorphisms: FinCatAutomorphisms {
                group: result.automorphisms,
                objects: self.object_count(),
                morphisms: self.morphism_count(),
            },
            canonical_form: FinCatCanonicalForm {
                version: FINCAT_CANONICAL_CODE_VERSION,
                structural_version: STRUCTURAL_CANONICAL_CODE_VERSION,
                objects: self.object_count(),
                morphisms: self.morphism_count(),
                code: result.canonical_code,
            },
            canonical_label: result.canonical_label,
        })
    }
    /// The generators of `Aut(C)`, as functor maps (each checked by the
    /// engine as an automorphism of the encoding).
    pub fn automorphism_generators(&self, automorphisms: &FinCatAutomorphisms) -> Vec<FunctorMap> {
        automorphisms
            .group
            .generators()
            .map(|g| FunctorMap::from_vertices(self, g.images()))
            .collect()
    }
    /// An isomorphism of categories `self -> other`, or `None`. The map is
    /// checked by [`FunctorMap::is_isomorphism`] before it is returned.
    pub fn isomorphism_to(&self, other: &Self, budget: &Budget) -> Result<Option<FunctorMap>> {
        let (left, right) = (self.analyze(budget)?, other.analyze(budget)?);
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
    /// Objects `c`, `d` are isomorphic if some `f: c -> d` and `g: d -> c`
    /// have `f ; g = id_c` and `g ; f = id_d`. The skeleton keeps the least
    /// object of each class and all morphisms between kept objects (a full
    /// subcategory, so closed under composition). Every skeleton of `C` is
    /// isomorphic to this one, and `C ≃ D` iff their skeletons are
    /// isomorphic. Cost `O(Σ_{c,d} |C(c,d)| |C(d,c)|)`.
    pub fn skeleton(&self) -> Result<Skeleton> {
        let o = self.object_count();
        let mut class_root: Vec<u32> = (0..o as u32).collect();
        for c in 0..o as u32 {
            for &f in self.leaving(c) {
                let d = self.cod(f);
                if d <= c || class_root[d as usize] != d {
                    continue;
                }
                let invertible = self.leaving(d).iter().any(|&g| {
                    self.cod(g) == c
                        && self.then(f, g) == Some(self.identity(c))
                        && self.then(g, f) == Some(self.identity(d))
                });
                if invertible {
                    // Isomorphism is an equivalence relation, so `d` joins
                    // the class of `c`, whose least object is `c`'s root.
                    class_root[d as usize] = class_root[c as usize];
                }
            }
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
        let k = morphisms.len();
        let mut compose = vec![None; k * k];
        for (i, &f) in morphisms.iter().enumerate() {
            for (j, &g) in morphisms.iter().enumerate() {
                compose[i * k + j] = self.then(f, g).map(|h| index[h as usize]);
            }
        }
        let category = Self::new(FinCatData {
            objects: representatives.len(),
            dom: morphisms
                .iter()
                .map(|&f| position[self.dom(f) as usize])
                .collect(),
            cod: morphisms
                .iter()
                .map(|&f| position[self.cod(f) as usize])
                .collect(),
            identity: representatives
                .iter()
                .map(|&c| index[self.identity(c) as usize])
                .collect(),
            compose,
        })?;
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
        Ok(self.skeleton_canonical_form(budget)? == other.skeleton_canonical_form(budget)?)
    }
}
