//! Functors between finitely presented categories, and data migration of
//! `C`-sets (functors to finite sets) along them.
//!
//! **Functors.** A functor `F: C → D` is determined by an object map and a
//! path of `D` for every generator of `C`; it exists iff the images have the
//! right endpoints and the two sides of every equation of `C` go to equal
//! morphisms of `D` (the universal property of the presentation). The
//! latter is decided by a complete rewriting system for `D`.
//!
//! **Migration.** `Δ_F Y = Y ∘ F` (each generator acts by the path it is sent
//! to). `Σ_F X` is the `D`-set presented by one generator per element
//! `x ∈ X(c)`, placed at `F c`, with the relations `x · F(f) = X(f)(x)` for
//! the generators `f` of `C`: a map of `D`-sets out of it is a family
//! `x ↦ y_x ∈ Y(F c)` with `y_x · F(f) = y_{X(f) x}`, which is exactly a map
//! of `C`-sets `X → Δ_F Y`, so it is the left adjoint `Σ_F ⊣ Δ_F`. It is
//! computed by Todd–Coxeter enumeration ([`crate::enumerate`]) and returned
//! with its unit `x ↦ [x]`.
use crate::Limits;
use crate::enumeration::{RelationRef, enumerate, enumerate_ref};
use crate::error::{Error, Result};
use crate::presentation::Presentation;
use crate::rewriting::Rewriting;
use caylex_cset::{CSetData, ObjId, Path, ValidatedCSet};
use caylex_fincat::ValidatedFinCat;
use std::sync::Arc;

const NONE: u32 = u32::MAX;

/// A functor between finitely presented categories (see the module
/// documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PresentedFunctor {
    source: Arc<Presentation>,
    target: Arc<Presentation>,
    objects: Vec<u32>,
    /// The word in the target of each generator of the source.
    images: Vec<Vec<u32>>,
}

impl PresentedFunctor {
    /// Checks endpoints and every equation of `source`, deciding equality in
    /// the target by `target`'s rewriting system.
    pub fn new(
        source: Arc<Presentation>,
        target: &Rewriting,
        objects: Vec<ObjId>,
        images: Vec<Path>,
    ) -> Result<Self> {
        let d = target.presentation();
        if objects.len() != source.object_count() || images.len() != source.generator_count() {
            return Err(Error::InvalidPath);
        }
        let objects: Vec<u32> = objects.iter().map(|o| o.index() as u32).collect();
        if objects.iter().any(|&b| b as usize >= d.object_count()) {
            return Err(Error::InvalidPath);
        }
        let mut words = Vec::with_capacity(images.len());
        for (g, path) in images.iter().enumerate() {
            let (start, letters) = d.letters(path)?;
            let (a, b) = (source.dom_of(g as u32), source.cod_of(g as u32));
            if start != objects[a as usize] || d.end(start, &letters) != Some(objects[b as usize]) {
                return Err(Error::FunctorEndpoints { generator: g });
            }
            words.push(letters);
        }
        let functor = Self {
            source: Arc::clone(&source),
            target: Arc::clone(d),
            objects,
            images: words,
        };
        for (i, (_, l, r)) in source.equations().iter().enumerate() {
            if target.reduce(&functor.image(l)) != target.reduce(&functor.image(r)) {
                return Err(Error::FunctorEquation { equation: i });
            }
        }
        Ok(functor)
    }
    pub fn identity(presentation: Arc<Presentation>) -> Self {
        let objects = (0..presentation.object_count() as u32).collect();
        let images = (0..presentation.generator_count() as u32)
            .map(|g| vec![g])
            .collect();
        Self {
            source: Arc::clone(&presentation),
            target: presentation,
            objects,
            images,
        }
    }
    /// `self ; next` (first `self`). A composite of functors is a functor,
    /// so nothing needs checking beyond the presentations matching.
    pub fn then(&self, next: &PresentedFunctor) -> Result<PresentedFunctor> {
        if self.target != next.source {
            return Err(Error::SchemaMismatch);
        }
        Ok(PresentedFunctor {
            source: Arc::clone(&self.source),
            target: Arc::clone(&next.target),
            objects: self
                .objects
                .iter()
                .map(|&b| next.objects[b as usize])
                .collect(),
            images: self.images.iter().map(|w| next.image(w)).collect(),
        })
    }
    pub fn source(&self) -> &Arc<Presentation> {
        &self.source
    }
    pub fn target(&self) -> &Arc<Presentation> {
        &self.target
    }
    /// The image of a word of the source.
    fn image(&self, letters: &[u32]) -> Vec<u32> {
        letters
            .iter()
            .flat_map(|&g| self.images[g as usize].iter().copied())
            .collect()
    }
    /// The image of an object, or [`Error::InvalidPath`] if `a` is not an
    /// object of the source.
    pub fn object(&self, a: ObjId) -> Result<ObjId> {
        let b = *self.objects.get(a.index()).ok_or(Error::InvalidPath)?;
        Ok(self
            .target
            .schema()
            .object(b as usize)
            .expect("an object of the target"))
    }
    /// The image of a path of the source.
    pub fn apply(&self, path: &Path) -> Result<Path> {
        let (start, letters) = self.source.letters(path)?;
        Ok(self
            .target
            .path_unchecked(self.objects[start as usize], &self.image(&letters)))
    }

    /// `Δ_F Y` for a `C`-set `Y` over the target.
    pub fn pullback(&self, y: &ValidatedCSet) -> Result<ValidatedCSet> {
        if y.schema() != self.target.schema() {
            return Err(Error::SchemaMismatch);
        }
        let d = self.target.schema();
        let size = |b: u32| y.size(d.object(b as usize).expect("an object"));
        let follow = |x: u32, letters: &[u32]| {
            letters.iter().fold(x, |z, &g| {
                y.map(d.morphism_id(g as usize).expect("a generator"))[z as usize]
            })
        };
        let sizes = self.objects.iter().map(|&b| size(b)).collect();
        let maps = (0..self.source.generator_count())
            .map(|g| {
                let a = self.objects[self.source.dom_of(g as u32) as usize];
                (0..size(a) as u32)
                    .map(|x| follow(x, &self.images[g]))
                    .collect()
            })
            .collect();
        Ok(ValidatedCSet::new(
            Arc::clone(self.source.schema()),
            CSetData {
                sizes,
                maps,
                attributes: vec![],
            },
        )?)
    }

    /// `Σ_F X` for a `C`-set `X` over the source, with the unit
    /// (`unit[c][x]` is the element of `(Σ_F X)(F c)` of `x ∈ X(c)`), by
    /// Todd–Coxeter enumeration. Fails at `limits.max_elements` (`Σ_F X` may
    /// be infinite).
    pub fn pushforward(
        &self,
        x: &ValidatedCSet,
        limits: &Limits,
    ) -> Result<(ValidatedCSet, Vec<Vec<u32>>)> {
        let c = &self.source;
        if x.schema() != c.schema() {
            return Err(Error::SchemaMismatch);
        }
        let schema = c.schema();
        let size = |a: u32| x.size(schema.object(a as usize).expect("an object"));
        let mut offset = vec![0usize; c.object_count() + 1];
        for a in 0..c.object_count() {
            offset[a + 1] = offset[a] + size(a as u32);
        }
        let objects: Vec<u32> = (0..c.object_count())
            .flat_map(|a| std::iter::repeat_n(self.objects[a], size(a as u32)))
            .collect();
        // The relations borrow the image words instead of copying one per
        // element.
        let mut relations = Vec::new();
        for (g, letters) in self.images.iter().enumerate() {
            let (a, b) = (c.dom_of(g as u32) as usize, c.cod_of(g as u32) as usize);
            let map = x.map(schema.morphism_id(g).expect("a generator"));
            for (element, &image) in map.iter().enumerate() {
                relations.push(RelationRef {
                    from: offset[a] + element,
                    letters,
                    to: offset[b] + image as usize,
                });
            }
        }
        let result = enumerate_ref(&self.target, &objects, &relations, limits)?;
        let unit = (0..c.object_count())
            .map(|a| {
                (0..size(a as u32))
                    .map(|e| result.generators[offset[a] + e].1)
                    .collect()
            })
            .collect();
        Ok((result.cset, unit))
    }
}

/// The representable `C(a, -)` of a finitely presented category, with a
/// word for every element, by Todd–Coxeter enumeration (finite iff every
/// hom-set out of `a` is).
pub fn representable(
    presentation: &Presentation,
    a: ObjId,
    limits: &Limits,
) -> Result<(ValidatedCSet, Vec<Vec<Vec<u32>>>)> {
    let result = enumerate(presentation, &[a.index() as u32], &[], limits)?;
    let words = result
        .words
        .into_iter()
        .map(|list| list.into_iter().map(|(_, w)| w).collect())
        .collect();
    Ok((result.cset, words))
}

/// A finite presented category as a finite category, by Todd–Coxeter
/// enumeration of every representable (independent of Knuth–Bendix
/// completion, and terminating whenever the category is finite): the
/// morphisms `a → b` are the elements of `C(a, -)` at `b`, and `u ; v` is
/// `u` acted on by any word of `v`. Returns the path behind each morphism.
///
/// Composites follow the Yoneda lemma: `v ↦ u ; v` is the map of
/// `C`-sets `C(b, -) → C(a, -)` sending the identity to `u`, so along a
/// spanning tree of `C(b, -)` (each element `v = parent(v) · g`),
/// `u ; v = (u ; parent(v)) · g`, and a row of the table is filled in one
/// pass, in the tree's breadth-first order, by
/// `ValidatedFinCat::from_rows`. `limits` applies to the whole call: one
/// deadline for every enumeration, the composites and the axiom checks
/// (which take a checkpoint per row).
pub fn enumerate_category(
    presentation: &Presentation,
    limits: &Limits,
) -> Result<(ValidatedFinCat, Vec<Path>)> {
    let _scope = caylex_core::ResourceScope::enter(limits.resources())?;
    let p = presentation;
    let n = p.object_count();
    let schema = p.schema();
    let ids: Vec<_> = schema.morphisms().collect();
    let too_large = || Error::TooLarge(u32::MAX as usize);
    let mut tables = Vec::with_capacity(n);
    // Morphisms numbered by (start, end, element): those `a → b` from
    // `first[a][b]`, those out of `a` from `block[a]`.
    let mut first = vec![vec![0u32; n]; n];
    let mut block = Vec::with_capacity(n + 1);
    let (mut dom, mut cod, mut words) = (Vec::new(), Vec::new(), Vec::new());
    for (a, row) in first.iter_mut().enumerate() {
        let (cset, w) = representable(p, schema.object(a).expect("an object"), limits)?;
        block.push(u32::try_from(dom.len()).map_err(|_| too_large())?);
        for (b, (start, list)) in row.iter_mut().zip(w).enumerate() {
            *start = u32::try_from(dom.len()).map_err(|_| too_large())?;
            for word in list {
                dom.push(a as u32);
                cod.push(b as u32);
                words.push(word);
            }
        }
        tables.push(cset);
    }
    let m = u32::try_from(dom.len()).map_err(|_| too_large())?;
    block.push(m);
    // The generator of C(a, -) is the identity of `a`, with the empty word;
    // it is element 0 at `a` (it survives every merge and is numbered
    // first).
    let identity = (0..n)
        .map(|a| {
            let i = first[a][a];
            let ok = i < m && dom[i as usize] == a as u32 && cod[i as usize] == a as u32;
            if ok && words[i as usize].is_empty() {
                Ok(i)
            } else {
                Err(Error::CertificateRejected("an identity"))
            }
        })
        .collect::<Result<Vec<u32>>>()?;
    // A spanning tree of each C(b, -), breadth-first from the identity.
    let (mut parent, mut letter) = (vec![NONE; m as usize], vec![NONE; m as usize]);
    let mut seen = vec![false; m as usize];
    // The breadth-first order of each C(b, -): parents come first.
    let mut orders: Vec<Vec<u32>> = Vec::with_capacity(n);
    for (b, table) in tables.iter().enumerate() {
        let mut queue = vec![identity[b]];
        seen[identity[b] as usize] = true;
        let mut head = 0;
        while head < queue.len() {
            let x = queue[head];
            head += 1;
            let at = cod[x as usize];
            let element = x - first[b][at as usize];
            for &g in p.leaving_of(at) {
                let y =
                    first[b][p.cod_of(g) as usize] + table.map(ids[g as usize])[element as usize];
                if !std::mem::replace(&mut seen[y as usize], true) {
                    parent[y as usize] = x;
                    letter[y as usize] = g;
                    queue.push(y);
                }
            }
        }
        if queue.len() != table.total_size() {
            return Err(Error::CertificateRejected("generation of the enumeration"));
        }
        orders.push(queue);
    }
    let paths = dom
        .iter()
        .zip(&words)
        .map(|(&a, w)| p.path_unchecked(a, w))
        .collect();
    drop(words);
    let object_of = |u: u32| block.partition_point(|&s| s <= u) - 1;
    let broken = || caylex_fincat::Error::CertificateRejected("a composite of the enumeration");
    // The row of `u: a → b` is indexed like `leaving(b)`, the morphisms
    // `block[b]..block[b + 1]`; it is filled in the breadth-first order of
    // C(b, -), each entry from its parent's.
    let category = ValidatedFinCat::from_rows(n, dom, cod, identity, |u, leaving, out| {
        let (a, base) = (object_of(u), leaving[0]);
        let b = object_of(base);
        let table = &tables[a];
        for &v in &orders[b] {
            out[(v - base) as usize] = match parent[v as usize] {
                NONE => u,
                up => {
                    let x = out[(up - base) as usize];
                    let g = letter[v as usize];
                    let element = x
                        .checked_sub(first[a][p.dom_of(g) as usize])
                        .ok_or_else(broken)?;
                    let image = *table
                        .map(ids[g as usize])
                        .get(element as usize)
                        .ok_or_else(broken)?;
                    first[a][p.cod_of(g) as usize] + image
                }
            };
        }
        Ok(())
    })?;
    Ok((category, paths))
}
