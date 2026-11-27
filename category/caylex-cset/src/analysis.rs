//! Automorphism groups, canonical forms and certified isomorphisms of
//! C-sets, computed by the engine's structural analysis of the encoding
//! ([`crate::encode`]).
use crate::cset::ValidatedCSet;
use crate::encode::{ColorKey, encode};
use crate::error::{Error, Result};
use crate::schema::{ObjId, Schema};
use caylex_bsgs::PermutationGroup;
use caylex_core::{GroupOrder, ResourceScope};
use caylex_graph::{STRUCTURAL_CANONICAL_CODE_VERSION, SearchConfig};
use caylex_permutation::Permutation;
use std::sync::Arc;

/// Version of [`CanonicalForm`]: equal forms (of the same version) mean
/// isomorphic C-sets. Raise it whenever the encoding changes; forms also
/// record the engine's `STRUCTURAL_CANONICAL_CODE_VERSION`, which changes
/// them independently.
pub const CSET_CANONICAL_CODE_VERSION: u32 = 1;

/// The resources one computation may use, passed explicitly
/// (category/docs/architecture.md §3.3-2). Limits apply to the whole call.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub struct Budget {
    /// Search nodes over all generic searches.
    pub node_limit: u64,
    pub time_limit_ms: Option<u64>,
    /// Process memory, as for the engine's `ResourceLimits`.
    pub memory_limit_bytes: Option<usize>,
}
impl Default for Budget {
    fn default() -> Self {
        let config = SearchConfig::default();
        Self {
            node_limit: config.node_limit,
            time_limit_ms: config.time_limit_ms,
            memory_limit_bytes: config.memory_limit_bytes,
        }
    }
}
impl Budget {
    pub fn with_node_limit(mut self, nodes: u64) -> Self {
        self.node_limit = nodes;
        self
    }
    pub fn with_time_limit_ms(mut self, ms: u64) -> Self {
        self.time_limit_ms = Some(ms);
        self
    }
    pub fn with_memory_limit_bytes(mut self, bytes: usize) -> Self {
        self.memory_limit_bytes = Some(bytes);
        self
    }
    /// The engine's search configuration for these limits (other layers of
    /// `category/` use it to call the engine under one budget).
    pub fn search_config(self) -> SearchConfig {
        SearchConfig {
            node_limit: self.node_limit,
            time_limit_ms: self.time_limit_ms,
            memory_limit_bytes: self.memory_limit_bytes,
            ..SearchConfig::default()
        }
    }
}

/// A map of elements, one map per object: `maps[c][x]` is the image of
/// element `x` of object `c`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ElementMap {
    pub maps: Vec<Vec<u32>>,
}
impl ElementMap {
    /// Whether this is an isomorphism `from -> to` by definition: both over
    /// one schema, a bijection `X(c) -> Y(c)` for every object, commuting
    /// with every generating morphism and preserving every attribute.
    /// `O(Σ |X(c)| + Σ |X(f)| + attributes)`.
    pub fn is_isomorphism(&self, from: &ValidatedCSet, to: &ValidatedCSet) -> bool {
        let schema = from.schema();
        if schema != to.schema() || self.maps.len() != schema.object_count() {
            return false;
        }
        let bijective = schema.objects().all(|c| {
            let map = &self.maps[c.index()];
            let n = from.size(c);
            if map.len() != n || to.size(c) != n {
                return false;
            }
            let mut hit = vec![false; n];
            map.iter()
                .all(|&y| (y as usize) < n && !std::mem::replace(&mut hit[y as usize], true))
        });
        bijective
            && schema.morphisms().all(|f| {
                let (dom, cod) = (
                    &self.maps[schema.dom(f).index()],
                    &self.maps[schema.cod(f).index()],
                );
                let (x_f, y_f) = (from.map(f), to.map(f));
                (0..x_f.len()).all(|x| cod[x_f[x] as usize] == y_f[dom[x] as usize])
            })
            && schema.attributes().all(|a| {
                let map = &self.maps[schema.attribute_object(a).index()];
                let (x_a, y_a) = (from.attribute(a), to.attribute(a));
                (0..x_a.len()).all(|x| x_a[x] == y_a[map[x] as usize])
            })
    }
    fn from_global(cset: &ValidatedCSet, images: &[u32]) -> Self {
        let maps = cset
            .schema()
            .objects()
            .map(|c| {
                (0..cset.size(c) as u32)
                    .map(|x| cset.local(images[cset.global(c, x) as usize]).1)
                    .collect()
            })
            .collect();
        Self { maps }
    }
}

/// `Aut(X)`, as a permutation group on the elements of all objects
/// numbered object by object (element `x` of `c` is `offset(c) + x`).
#[derive(Clone, Debug)]
pub struct Automorphisms {
    group: PermutationGroup,
    offsets: Vec<usize>,
}
impl Automorphisms {
    pub fn order(&self) -> GroupOrder {
        self.group.order()
    }
    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }
    /// Global number of the first element of `object`.
    pub fn offset(&self, object: ObjId) -> usize {
        self.offsets[object.index()]
    }
    /// The orbits of `Aut(X)` on `X(object)`, as local indices, each sorted,
    /// ordered by their least element.
    pub fn orbits(&self, object: ObjId) -> Vec<Vec<u32>> {
        let (start, end) = (
            self.offsets[object.index()],
            self.offsets[object.index() + 1],
        );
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

/// A complete invariant of C-sets over one schema: two C-sets have equal
/// forms iff they are isomorphic. It holds the schema, the set sizes, the
/// palette (what each vertex colour means) and the engine's structural
/// canonical code of the encoding.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CanonicalForm {
    pub version: u32,
    pub structural_version: u32,
    pub schema: Arc<Schema>,
    pub sizes: Vec<usize>,
    pub palette: Vec<ColorKey>,
    pub code: Vec<u64>,
}

/// The result of [`ValidatedCSet::analyze`].
#[derive(Clone, Debug)]
pub struct Analysis {
    pub automorphisms: Automorphisms,
    pub canonical_form: CanonicalForm,
    /// Global element -> position in the canonical form.
    canonical_label: Permutation,
}

impl ValidatedCSet {
    /// `Aut(X)` and the canonical form, by the structural analysis of the
    /// encoding. The group's generators are checked by the engine; the
    /// order is the engine's certified order (see `caylex_bsgs::verify`).
    pub fn analyze(&self, budget: &Budget) -> Result<Analysis> {
        let _scope = ResourceScope::enter(budget.search_config().resource_limits())?;
        let encoding = encode(self)?;
        let result = encoding
            .digraph
            .analyze_structural(budget.search_config())?;
        let offsets = self
            .schema()
            .objects()
            .map(|c| self.offset(c))
            .chain([self.total_size()])
            .collect();
        Ok(Analysis {
            automorphisms: Automorphisms {
                group: result.automorphisms,
                offsets,
            },
            canonical_form: CanonicalForm {
                version: CSET_CANONICAL_CODE_VERSION,
                structural_version: STRUCTURAL_CANONICAL_CODE_VERSION,
                schema: Arc::clone(self.schema()),
                sizes: self.data().sizes.clone(),
                palette: encoding.palette,
                code: result.canonical_code,
            },
            canonical_label: result.canonical_label,
        })
    }
    /// The generators of `Aut(X)` as element maps.
    pub fn automorphism_generators(&self, automorphisms: &Automorphisms) -> Vec<ElementMap> {
        automorphisms
            .group
            .generators()
            .map(|g| ElementMap::from_global(self, g.images()))
            .collect()
    }
    /// An isomorphism `self -> other`, or `None` if they are not isomorphic.
    /// The map is checked by [`ElementMap::is_isomorphism`] before it is
    /// returned.
    pub fn isomorphism_to(&self, other: &Self, budget: &Budget) -> Result<Option<ElementMap>> {
        if self.schema() != other.schema() {
            return Err(Error::SchemaMismatch);
        }
        let (left, right) = (self.analyze(budget)?, other.analyze(budget)?);
        if left.canonical_form != right.canonical_form {
            return Ok(None);
        }
        // x -> its canonical position -> the element of `other` there.
        let images = left
            .canonical_label
            .compose(&right.canonical_label.inverse())?;
        let map = ElementMap::from_global(self, images.images());
        if !map.is_isomorphism(self, other) {
            return Err(Error::CertificateRejected("isomorphism"));
        }
        Ok(Some(map))
    }
}
