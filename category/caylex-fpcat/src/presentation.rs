//! A finitely presented category: the free category on the generating
//! morphisms of a [`Schema`] (without attributes) modulo its equations.
//!
//! Morphisms are represented by paths. Internally a path is its start
//! object and its word of generator indices ("letters"), in diagrammatic
//! order; the empty word is the identity of its start.
use crate::error::{Error, Result};
use caylex_cset::{Path, Schema};
use caylex_fincat::ValidatedFinCat;
use std::sync::Arc;

/// A schema without attributes, read as a presentation of a category.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Presentation {
    schema: Arc<Schema>,
    dom: Vec<u32>,
    cod: Vec<u32>,
    /// The generators leaving each object, in increasing order.
    leaving: Vec<Vec<u32>>,
    /// The equations as `(start, lhs, rhs)` words.
    equations: Vec<(u32, Vec<u32>, Vec<u32>)>,
}

impl Presentation {
    pub fn new(schema: Arc<Schema>) -> Result<Self> {
        if schema.attributes().len() != 0 {
            return Err(Error::Attributes);
        }
        let dom: Vec<u32> = schema
            .morphisms()
            .map(|f| schema.dom(f).index() as u32)
            .collect();
        let cod: Vec<u32> = schema
            .morphisms()
            .map(|f| schema.cod(f).index() as u32)
            .collect();
        let mut leaving = vec![Vec::new(); schema.object_count()];
        for (g, &a) in dom.iter().enumerate() {
            leaving[a as usize].push(g as u32);
        }
        let letters = |p: &Path| p.morphisms.iter().map(|f| f.index() as u32).collect();
        let equations = schema
            .equations()
            .iter()
            .map(|(l, r)| (l.start.index() as u32, letters(l), letters(r)))
            .collect();
        Ok(Self {
            schema,
            dom,
            cod,
            leaving,
            equations,
        })
    }
    pub fn schema(&self) -> &Arc<Schema> {
        &self.schema
    }
    pub fn object_count(&self) -> usize {
        self.leaving.len()
    }
    pub fn generator_count(&self) -> usize {
        self.dom.len()
    }
    /// The domain of generator `g`, or [`Error::InvalidPath`] if there is
    /// no generator `g`.
    pub fn dom(&self, g: u32) -> Result<u32> {
        self.dom.get(g as usize).copied().ok_or(Error::InvalidPath)
    }
    /// The codomain of generator `g`, or [`Error::InvalidPath`] if there is
    /// no generator `g`.
    pub fn cod(&self, g: u32) -> Result<u32> {
        self.cod.get(g as usize).copied().ok_or(Error::InvalidPath)
    }
    /// The generators with domain `object`, in increasing order, or
    /// [`Error::InvalidPath`] if there is no such object.
    pub fn leaving(&self, object: u32) -> Result<&[u32]> {
        self.leaving
            .get(object as usize)
            .map(Vec::as_slice)
            .ok_or(Error::InvalidPath)
    }
    /// [`Self::dom`] for a generator index the crate already knows to be
    /// valid (it panics otherwise).
    pub(crate) fn dom_of(&self, g: u32) -> u32 {
        self.dom[g as usize]
    }
    /// [`Self::cod`] for a valid generator index (it panics otherwise).
    pub(crate) fn cod_of(&self, g: u32) -> u32 {
        self.cod[g as usize]
    }
    /// [`Self::leaving`] for a valid object index (it panics otherwise).
    pub(crate) fn leaving_of(&self, object: u32) -> &[u32] {
        &self.leaving[object as usize]
    }
    pub(crate) fn equations(&self) -> &[(u32, Vec<u32>, Vec<u32>)] {
        &self.equations
    }
    /// Where the word `letters` from `start` ends, if it composes.
    pub fn end(&self, start: u32, letters: &[u32]) -> Option<u32> {
        if start as usize >= self.object_count() {
            return None;
        }
        let mut at = start;
        for &g in letters {
            if g as usize >= self.dom.len() || self.dom[g as usize] != at {
                return None;
            }
            at = self.cod[g as usize];
        }
        Some(at)
    }
    /// The start and letters of a path of this presentation.
    pub fn letters(&self, path: &Path) -> Result<(u32, Vec<u32>)> {
        let (start, letters, _) = self.checked(path)?;
        Ok((start, letters))
    }
    /// The start, letters and end of a path of this presentation.
    pub(crate) fn checked(&self, path: &Path) -> Result<(u32, Vec<u32>, u32)> {
        let start = u32::try_from(path.start.index()).map_err(|_| Error::InvalidPath)?;
        let letters: Vec<u32> = path.morphisms.iter().map(|f| f.index() as u32).collect();
        let end = self.end(start, &letters).ok_or(Error::InvalidPath)?;
        Ok((start, letters, end))
    }
    /// The path with the given start and letters, if `start` is an object
    /// and the letters are generators that compose from it
    /// ([`Error::InvalidPath`] otherwise).
    pub fn path(&self, start: u32, letters: &[u32]) -> Result<Path> {
        self.end(start, letters).ok_or(Error::InvalidPath)?;
        Ok(self.path_unchecked(start, letters))
    }
    /// [`Self::path`] for a word already known to compose from `start`.
    pub(crate) fn path_unchecked(&self, start: u32, letters: &[u32]) -> Path {
        let object = self
            .schema
            .object(start as usize)
            .expect("an object of the presentation");
        Path::new(
            object,
            letters
                .iter()
                .map(|&g| self.schema.morphism_id(g as usize).expect("a generator")),
        )
    }

    /// A presentation of a finite category: one generator per element of a
    /// generating set `S` (`generators[i]` is the morphism behind generator
    /// `i`), and the equations `w(f) · s = w(f ; s)` for every morphism `f`
    /// and composable `s ∈ S`, where `w(f)` is a word reaching `f` by
    /// composing generators on the right (and `w(id) = ε`). These relations
    /// rewrite every word to the chosen word of the morphism it composes
    /// to, so the presented category is `C` itself.
    pub fn of_fincat(category: &ValidatedFinCat) -> Result<(Self, Vec<u32>)> {
        let c = category;
        let generators = c.generating_set().to_vec();
        let mut b = Schema::builder();
        let objects: Vec<_> = (0..c.object_count())
            .map(|a| b.object(format!("o{a}")))
            .collect();
        let ids: Vec<_> = generators
            .iter()
            .enumerate()
            .map(|(i, &s)| {
                b.morphism(
                    format!("s{i}"),
                    objects[c.dom(s) as usize],
                    objects[c.cod(s) as usize],
                )
            })
            .collect();
        // Words by composing generators on the right, prefixes first.
        let mut word: Vec<Option<Vec<usize>>> = vec![None; c.morphism_count()];
        let mut queue = Vec::new();
        for a in 0..c.object_count() as u32 {
            word[c.identity(a) as usize] = Some(Vec::new());
            queue.push(c.identity(a));
        }
        let mut head = 0;
        while head < queue.len() {
            let e = queue[head];
            head += 1;
            for (i, &s) in generators.iter().enumerate() {
                if c.dom(s) == c.cod(e) {
                    let x = c.then(e, s).expect("composable");
                    if word[x as usize].is_none() {
                        let mut w = word[e as usize].clone().expect("reached");
                        w.push(i);
                        word[x as usize] = Some(w);
                        queue.push(x);
                    }
                }
            }
        }
        let unreached = || Error::CertificateRejected("a generating set");
        let path = |start: u32, w: &mut dyn Iterator<Item = usize>| {
            Path::new(objects[start as usize], w.map(|i| ids[i]))
        };
        for f in 0..c.morphism_count() as u32 {
            let wf = word[f as usize].as_deref().ok_or_else(unreached)?;
            for (i, &s) in generators.iter().enumerate() {
                if c.dom(s) != c.cod(f) {
                    continue;
                }
                let x = c.then(f, s).expect("composable");
                let rhs = word[x as usize].as_deref().ok_or_else(unreached)?;
                // `lhs = wf · i`, compared without building it.
                let same =
                    rhs.len() == wf.len() + 1 && rhs[..wf.len()] == *wf && rhs[wf.len()] == i;
                if !same {
                    let l = path(c.dom(f), &mut wf.iter().copied().chain([i]));
                    let r = path(c.dom(f), &mut rhs.iter().copied());
                    b.equation(l, r);
                }
            }
        }
        Ok((Self::new(Arc::new(b.build()?))?, generators))
    }
}
