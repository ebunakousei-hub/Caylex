//! Todd–Coxeter enumeration for finitely presented categories: the finite
//! `C`-set presented by generators (elements placed at objects) and
//! relations, when it is finite.
//!
//! **What is enumerated.** Given generator elements `e_1, …, e_k` at objects
//! `a_1, …, a_k` and relations `e_i · w = e_j` (a word `w` from `a_i` to
//! `a_j`), the presented `C`-set is the free `C`-set on the generators (whose
//! elements are the paths leaving each `a_i`) modulo the smallest
//! equivalence that contains the relations, is compatible with the action
//! (`x ~ y ⇒ x·g ~ y·g`), and identifies `x·l` with `x·r` for every equation
//! `l = r` of the presentation. Its universal property: a map of `C`-sets out
//! of it is an assignment of the generators satisfying the relations. This
//! gives representables (one generator, no relations) and left Kan
//! extensions (see [`crate::PresentedFunctor::pushforward`]).
//!
//! **Algorithm.** A table of elements with one entry per generating
//! morphism leaving their object. For elements in order (the HLT strategy
//! for monoids, without inverses): trace both sides of every equation from
//! the element, defining missing entries, and identify the two ends; then
//! define every missing entry of the element. Identifications are merged
//! with coincidence processing (union-find; the rows of a dead element are
//! merged into its survivor's, entry by entry). An element is only ever
//! identified with another when the congruence forces it, and when the
//! last element has been processed every live element has a complete row
//! at which every equation holds, so the live elements are exactly the
//! classes. For a finite result the procedure terminates; it need not
//! terminate otherwise, hence [`crate::Limits::max_elements`].
//!
//! **Check.** The result is built as a `ValidatedCSet`, whose constructor
//! checks every equation at every element, and the relations are checked
//! again on it.
use crate::Limits;
use crate::error::{Error, Result};
use crate::presentation::Presentation;
use caylex_cset::{CSetData, ValidatedCSet};

const NONE: u32 = u32::MAX;

/// A relation `generator from · letters = generator to`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub from: usize,
    pub letters: Vec<u32>,
    pub to: usize,
}

/// The result of [`enumerate`].
#[derive(Clone, Debug)]
pub struct Enumerated {
    pub cset: ValidatedCSet,
    /// `(object, element)` of each generator.
    pub generators: Vec<(u32, u32)>,
    /// For each object, for each element: `(generator, word)` with
    /// `generator · word` equal to the element.
    pub words: Vec<Vec<(usize, Vec<u32>)>>,
}

struct Table<'a> {
    presentation: &'a Presentation,
    width: usize,
    /// Position of each generator among those leaving its domain.
    slot: Vec<usize>,
    object: Vec<u32>,
    rows: Vec<u32>,
    parent: Vec<u32>,
    /// How each element was defined: `(parent element, letter)`, or
    /// `(generator, NONE)` for a generator element.
    definition: Vec<(u32, u32)>,
    max_elements: usize,
}

impl Table<'_> {
    fn find(&mut self, mut e: u32) -> u32 {
        while self.parent[e as usize] != e {
            let grand = self.parent[self.parent[e as usize] as usize];
            self.parent[e as usize] = grand;
            e = grand;
        }
        e
    }
    fn new_element(&mut self, object: u32, definition: (u32, u32)) -> Result<u32> {
        let e = self.object.len();
        if e >= self.max_elements {
            return Err(Error::EnumerationLimit { elements: e });
        }
        self.object.push(object);
        self.rows.extend(std::iter::repeat_n(NONE, self.width));
        self.parent.push(e as u32);
        self.definition.push(definition);
        Ok(e as u32)
    }
    /// `e · g`, defining it if needed.
    fn act(&mut self, e: u32, g: u32) -> Result<u32> {
        let e = self.find(e);
        let at = e as usize * self.width + self.slot[g as usize];
        if self.rows[at] == NONE {
            let next = self.new_element(self.presentation.cod(g), (e, g))?;
            self.rows[at] = next;
            return Ok(next);
        }
        let entry = self.rows[at];
        Ok(self.find(entry))
    }
    fn trace(&mut self, mut e: u32, letters: &[u32]) -> Result<u32> {
        for &g in letters {
            e = self.act(e, g)?;
        }
        Ok(self.find(e))
    }
    /// Identifies `a` and `b` and everything that follows (coincidences).
    fn merge(&mut self, a: u32, b: u32) {
        let mut queue = vec![(a, b)];
        while let Some((x, y)) = queue.pop() {
            let (x, y) = (self.find(x), self.find(y));
            if x == y {
                continue;
            }
            let (keep, kill) = (x.min(y), x.max(y));
            self.parent[kill as usize] = keep;
            for slot in 0..self.width {
                let dead = self.rows[kill as usize * self.width + slot];
                if dead == NONE {
                    continue;
                }
                let live = &mut self.rows[keep as usize * self.width + slot];
                if *live == NONE {
                    *live = dead;
                } else {
                    queue.push((*live, dead));
                }
            }
        }
    }
}

/// The `C`-set presented by generators at `objects` and `relations` (see
/// the module documentation).
pub fn enumerate(
    presentation: &Presentation,
    objects: &[u32],
    relations: &[Relation],
    limits: &Limits,
) -> Result<Enumerated> {
    let _scope = caylex_core::ResourceScope::enter(limits.resources())?;
    let p = presentation;
    let width = (0..p.object_count() as u32)
        .map(|a| p.leaving(a).len())
        .max()
        .unwrap_or(0);
    let mut slot = vec![0usize; p.generator_count()];
    for a in 0..p.object_count() as u32 {
        for (i, &g) in p.leaving(a).iter().enumerate() {
            slot[g as usize] = i;
        }
    }
    let mut table = Table {
        presentation: p,
        width,
        slot,
        object: Vec::new(),
        rows: Vec::new(),
        parent: Vec::new(),
        definition: Vec::new(),
        max_elements: limits.max_elements,
    };
    for (i, &a) in objects.iter().enumerate() {
        if a as usize >= p.object_count() {
            return Err(Error::InvalidPath);
        }
        table.new_element(a, (i as u32, NONE))?;
    }
    for relation in relations {
        let (from, to) = (objects.get(relation.from), objects.get(relation.to));
        let (Some(&from), Some(&to)) = (from, to) else {
            return Err(Error::InvalidPath);
        };
        if p.end(from, &relation.letters) != Some(to) {
            return Err(Error::InvalidPath);
        }
        let end = table.trace(relation.from as u32, &relation.letters)?;
        table.merge(end, relation.to as u32);
    }
    let mut e = 0u32;
    while (e as usize) < table.object.len() {
        caylex_core::resources::checkpoint()?;
        if table.find(e) == e {
            let a = table.object[e as usize];
            for (start, l, r) in p.equations() {
                if *start != a {
                    continue;
                }
                let x = table.trace(e, l)?;
                let y = table.trace(e, r)?;
                table.merge(x, y);
                if table.find(e) != e {
                    break;
                }
            }
            if table.find(e) == e {
                for &g in p.leaving(a) {
                    table.act(e, g)?;
                }
            }
        }
        e += 1;
    }
    // Number the live elements object by object.
    let n = table.object.len();
    let mut number = vec![NONE; n];
    let mut sizes = vec![0usize; p.object_count()];
    let mut live_of: Vec<Vec<u32>> = vec![Vec::new(); p.object_count()];
    for e in 0..n as u32 {
        if table.find(e) == e {
            let a = table.object[e as usize] as usize;
            number[e as usize] = sizes[a] as u32;
            sizes[a] += 1;
            live_of[a].push(e);
        }
    }
    let mut maps = Vec::with_capacity(p.generator_count());
    for g in 0..p.generator_count() as u32 {
        let mut map = Vec::with_capacity(sizes[p.dom(g) as usize]);
        for &e in &live_of[p.dom(g) as usize] {
            let entry = table.rows[e as usize * width + table.slot[g as usize]];
            map.push(number[table.find(entry) as usize]);
        }
        maps.push(map);
    }
    let cset = ValidatedCSet::new(
        std::sync::Arc::clone(p.schema()),
        CSetData {
            sizes,
            maps,
            attributes: vec![],
        },
    )?;
    let generators: Vec<(u32, u32)> = (0..objects.len() as u32)
        .map(|i| (objects[i as usize], number[table.find(i) as usize]))
        .collect();
    let follow = |x: u32, letters: &[u32]| {
        letters.iter().fold(x, |y, &g| {
            cset.map(p.schema().morphism_id(g as usize).expect("a generator"))[y as usize]
        })
    };
    for relation in relations {
        let (x, y) = (generators[relation.from].1, generators[relation.to].1);
        if follow(x, &relation.letters) != y {
            return Err(Error::CertificateRejected("a relation of the enumeration"));
        }
    }
    // A word for every live element, from its definition chain.
    let mut word_of: Vec<Option<(usize, Vec<u32>)>> = vec![None; n];
    let mut words: Vec<Vec<(usize, Vec<u32>)>> = vec![Vec::new(); p.object_count()];
    for a in 0..p.object_count() {
        for &e in &live_of[a] {
            let mut chain = Vec::new();
            let mut at = e;
            let (generator, mut word) = loop {
                if let Some(known) = &word_of[at as usize] {
                    break known.clone();
                }
                let (parent, letter) = table.definition[at as usize];
                if letter == NONE {
                    break (parent as usize, Vec::new());
                }
                chain.push(letter);
                at = parent;
            };
            word.extend(chain.iter().rev());
            word_of[e as usize] = Some((generator, word.clone()));
            words[a].push((generator, word));
        }
    }
    Ok(Enumerated {
        cset,
        generators,
        words,
    })
}
