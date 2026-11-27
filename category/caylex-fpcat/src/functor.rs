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
use crate::enumeration::{Relation, enumerate};
use crate::error::{Error, Result};
use crate::presentation::Presentation;
use crate::rewriting::Rewriting;
use caylex_cset::{CSetData, ObjId, Path, ValidatedCSet};
use caylex_fincat::ValidatedFinCat;
use std::sync::Arc;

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
            let (a, b) = (source.dom(g as u32), source.cod(g as u32));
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
    /// The image of an object.
    pub fn object(&self, a: ObjId) -> ObjId {
        let b = self.objects[a.index()] as usize;
        self.target
            .schema()
            .object(b)
            .expect("an object of the target")
    }
    /// The image of a path of the source.
    pub fn apply(&self, path: &Path) -> Result<Path> {
        let (start, letters) = self.source.letters(path)?;
        Ok(self
            .target
            .path(self.objects[start as usize], &self.image(&letters)))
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
                let a = self.objects[self.source.dom(g as u32) as usize];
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
        let mut relations = Vec::new();
        for (g, letters) in self.images.iter().enumerate() {
            let (a, b) = (c.dom(g as u32) as usize, c.cod(g as u32) as usize);
            let map = x.map(schema.morphism_id(g).expect("a generator"));
            for (element, &image) in map.iter().enumerate() {
                relations.push(Relation {
                    from: offset[a] + element,
                    letters: letters.clone(),
                    to: offset[b] + image as usize,
                });
            }
        }
        let result = enumerate(&self.target, &objects, &relations, limits)?;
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
/// `u` acted on by a word of `v`. Returns the path behind each morphism.
pub fn enumerate_category(
    presentation: &Presentation,
    limits: &Limits,
) -> Result<(ValidatedFinCat, Vec<Path>)> {
    let p = presentation;
    let schema = p.schema();
    let mut tables = Vec::with_capacity(p.object_count());
    // Morphisms numbered by (start, end, element).
    let mut first = vec![vec![0u32; p.object_count()]; p.object_count()];
    let (mut dom, mut cod, mut words) = (Vec::new(), Vec::new(), Vec::new());
    for (a, row) in first.iter_mut().enumerate() {
        let (cset, w) = representable(p, schema.object(a).expect("an object"), limits)?;
        for (b, start) in row.iter_mut().enumerate() {
            *start = dom.len() as u32;
            for word in &w[b] {
                dom.push(a as u32);
                cod.push(b as u32);
                words.push((a as u32, word.clone()));
            }
        }
        tables.push(cset);
    }
    // The generator of C(a, -) is the identity of `a`, with the empty word;
    // it is element 0 and survives every merge.
    let identity = (0..p.object_count())
        .map(|a| {
            words
                .iter()
                .position(|(s, w)| *s == a as u32 && w.is_empty())
                .map(|i| i as u32)
                .ok_or(Error::CertificateRejected("an identity"))
        })
        .collect::<Result<Vec<u32>>>()?;
    let category = ValidatedFinCat::from_fn(
        p.object_count(),
        dom.clone(),
        cod.clone(),
        identity,
        |u, v| {
            let (a, _) = &words[u as usize];
            let b = cod[u as usize] as usize;
            let element = u - first[*a as usize][b];
            let table = &tables[*a as usize];
            let mut x = element;
            for &g in &words[v as usize].1 {
                x = table.map(schema.morphism_id(g as usize).expect("a generator"))[x as usize];
            }
            let c = cod[v as usize] as usize;
            Some(first[*a as usize][c] + x)
        },
    )?;
    let paths = words.iter().map(|(a, w)| p.path(*a, w)).collect();
    Ok((category, paths))
}
