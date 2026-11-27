//! Functors between finite categories and natural transformations between
//! them, checked on construction.
//!
//! **Functoriality.** `F = (F_ob, F_mor)` is a functor iff it preserves
//! domains and codomains, identities, and composites. Composites need only
//! be checked on pairs `(f, s)` with `s` in a generating set `S` (see
//! [`ValidatedFinCat::generating_set`]): if `F(f ; s) = F f ; F s` for all
//! composable `f` and `s ∈ S`, then for `g = s_1 ; … ; s_k`, by induction on
//! `k`, `F(f ; g) = F((f ; s_1 ; … ; s_{k−1}) ; s_k)
//! = F(f ; s_1 ; … ; s_{k−1}) ; F s_k = F f ; F(s_1 ; … ; s_{k−1}) ; F s_k
//! = F f ; F g`, the last step being the hypothesis with `f := s_1 ; … ;
//! s_{k−1}`. The check costs `Σ_f |S ∩ out(cod f)|` instead of the number
//! of composable pairs.
//!
//! **Naturality.** `α: F ⇒ G` is natural iff `F f ; α_b = α_a ; G f` for
//! every `f: a → b`. It suffices for `f ∈ S` and identities: the squares
//! paste, `F(f ; g) ; α_c = F f ; F g ; α_c = F f ; α_b ; G g = α_a ; G f ;
//! G g = α_a ; G(f ; g)`.
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use std::sync::Arc;

/// How a morphism is reached from a generating set by composing on the
/// right, in an order where every prefix comes first.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Word {
    Identity,
    /// The `i`-th generator.
    Generator(usize),
    /// `prefix ; generators[i]`.
    Product(u32, usize),
}

impl ValidatedFinCat {
    /// For every morphism, a word in `generators` (or `None` if they do not
    /// reach it), and the morphisms in an order where prefixes come first.
    /// The generators are bucketed by domain, so each reached morphism meets
    /// only the generators it composes with: `O(o + m + |S| + Σ_e |S ∩
    /// out(cod e)|)`. The generators must be morphisms of this category
    /// (see [`Self::check_generators`]).
    pub(crate) fn words(&self, generators: &[u32]) -> (Vec<Option<Word>>, Vec<u32>) {
        let m = self.morphism_count();
        // (index, generator) by domain, increasing index within a domain.
        let mut starts = vec![0usize; self.object_count() + 1];
        for &s in generators {
            starts[self.dom(s) as usize + 1] += 1;
        }
        for c in 0..self.object_count() {
            starts[c + 1] += starts[c];
        }
        let mut cursor = starts.clone();
        let mut bucket = vec![(0usize, 0u32); generators.len()];
        for (i, &s) in generators.iter().enumerate() {
            let c = self.dom(s) as usize;
            bucket[cursor[c]] = (i, s);
            cursor[c] += 1;
        }
        let mut word = vec![None; m];
        let mut order = Vec::with_capacity(m);
        for c in 0..self.object_count() as u32 {
            let id = self.identity(c);
            word[id as usize] = Some(Word::Identity);
            order.push(id);
        }
        let mut queue = Vec::new();
        for (i, &s) in generators.iter().enumerate() {
            if word[s as usize].is_none() {
                word[s as usize] = Some(Word::Generator(i));
                order.push(s);
                queue.push(s);
            }
        }
        let mut head = 0;
        while head < queue.len() {
            let e = queue[head];
            head += 1;
            let b = self.cod(e) as usize;
            for &(i, s) in &bucket[starts[b]..starts[b + 1]] {
                let x = self.compose(e, s);
                if word[x as usize].is_none() {
                    word[x as usize] = Some(Word::Product(e, i));
                    order.push(x);
                    queue.push(x);
                }
            }
        }
        (word, order)
    }
    /// Every entry of `generators` is a morphism of this category.
    pub(crate) fn check_generators(&self, generators: &[u32]) -> Result<()> {
        check_map(
            "generators",
            generators,
            generators.len(),
            self.morphism_count(),
        )
    }
}

/// Whether two categories are the same (the same allocation, or equal).
pub(crate) fn same(a: &Arc<ValidatedFinCat>, b: &Arc<ValidatedFinCat>) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// A functor between finite categories (see the module documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinFunctor {
    source: Arc<ValidatedFinCat>,
    target: Arc<ValidatedFinCat>,
    objects: Vec<u32>,
    morphisms: Vec<u32>,
}

impl FinFunctor {
    /// Checks lengths and ranges, endpoints, identities, and composites on
    /// a generating set of `source`.
    pub fn new(
        source: Arc<ValidatedFinCat>,
        target: Arc<ValidatedFinCat>,
        objects: Vec<u32>,
        morphisms: Vec<u32>,
    ) -> Result<Self> {
        let (c, d) = (&source, &target);
        check_map(
            "functor object map",
            &objects,
            c.object_count(),
            d.object_count(),
        )?;
        check_map(
            "functor morphism map",
            &morphisms,
            c.morphism_count(),
            d.morphism_count(),
        )?;
        for f in 0..c.morphism_count() as u32 {
            let image = morphisms[f as usize];
            if d.dom(image) != objects[c.dom(f) as usize]
                || d.cod(image) != objects[c.cod(f) as usize]
            {
                return Err(Error::FunctorEndpoints { morphism: f });
            }
        }
        for a in 0..c.object_count() as u32 {
            if morphisms[c.identity(a) as usize] != d.identity(objects[a as usize]) {
                return Err(Error::FunctorIdentity { object: a });
            }
        }
        for f in 0..c.morphism_count() as u32 {
            for &s in c.generators_leaving(c.cod(f)) {
                let composite = morphisms[c.compose(f, s) as usize];
                if d.compose(morphisms[f as usize], morphisms[s as usize]) != composite {
                    return Err(Error::FunctorComposite {
                        first: f,
                        second: s,
                    });
                }
            }
        }
        Ok(Self {
            source,
            target,
            objects,
            morphisms,
        })
    }

    /// The functor with the given object map sending `generators[i]` to
    /// `images[i]`, extended to composites; checked by [`Self::new`]. The
    /// generators must generate `source` (for example
    /// `source.generating_set()`).
    pub fn extend(
        source: Arc<ValidatedFinCat>,
        target: Arc<ValidatedFinCat>,
        objects: Vec<u32>,
        generators: &[u32],
        images: &[u32],
    ) -> Result<Self> {
        if generators.len() != images.len() {
            return Err(Error::WrongLength {
                what: "generator images",
                expected: generators.len(),
                actual: images.len(),
            });
        }
        check_map(
            "functor object map",
            &objects,
            source.object_count(),
            target.object_count(),
        )?;
        check_map(
            "generator images",
            images,
            images.len(),
            target.morphism_count(),
        )?;
        source.check_generators(generators)?;
        let (words, order) = source.words(generators);
        let mut morphisms = vec![u32::MAX; source.morphism_count()];
        for f in order {
            morphisms[f as usize] = match words[f as usize].expect("in the order") {
                Word::Identity => target.identity(objects[source.dom(f) as usize]),
                Word::Generator(i) => images[i],
                Word::Product(e, i) => {
                    let (x, y) = (morphisms[e as usize], images[i]);
                    target.then(x, y).ok_or(Error::FunctorComposite {
                        first: e,
                        second: generators[i],
                    })?
                }
            };
        }
        if let Some(f) = morphisms.iter().position(|&x| x == u32::MAX) {
            return Err(Error::NotGenerated { morphism: f as u32 });
        }
        Self::new(source, target, objects, morphisms)
    }

    /// A functor that is one by proof (the caller states why). Debug
    /// builds check it with [`Self::new`]; release builds trust it.
    pub(crate) fn proven(
        source: Arc<ValidatedFinCat>,
        target: Arc<ValidatedFinCat>,
        objects: Vec<u32>,
        morphisms: Vec<u32>,
    ) -> Self {
        if cfg!(debug_assertions) {
            return Self::new(source, target, objects, morphisms).expect("proven: a functor");
        }
        Self {
            source,
            target,
            objects,
            morphisms,
        }
    }

    pub fn identity(category: Arc<ValidatedFinCat>) -> Self {
        let objects = (0..category.object_count() as u32).collect();
        let morphisms = (0..category.morphism_count() as u32).collect();
        Self {
            source: Arc::clone(&category),
            target: category,
            objects,
            morphisms,
        }
    }
    /// `self ; next` (first `self`), if `next` starts where `self` ends.
    pub fn then(&self, next: &FinFunctor) -> Result<FinFunctor> {
        if !same(&self.target, &next.source) {
            return Err(Error::CategoryMismatch);
        }
        Ok(FinFunctor {
            source: Arc::clone(&self.source),
            target: Arc::clone(&next.target),
            objects: self
                .objects
                .iter()
                .map(|&a| next.objects[a as usize])
                .collect(),
            morphisms: self
                .morphisms
                .iter()
                .map(|&f| next.morphisms[f as usize])
                .collect(),
        })
    }
    pub fn source(&self) -> &Arc<ValidatedFinCat> {
        &self.source
    }
    pub fn target(&self) -> &Arc<ValidatedFinCat> {
        &self.target
    }
    pub fn object(&self, a: u32) -> u32 {
        self.objects[a as usize]
    }
    pub fn morphism(&self, f: u32) -> u32 {
        self.morphisms[f as usize]
    }
    pub fn object_map(&self) -> &[u32] {
        &self.objects
    }
    pub fn morphism_map(&self) -> &[u32] {
        &self.morphisms
    }

    /// `(faithful, full)`: for every pair of objects `(a, b)` of the source,
    /// whether `C(a, b) → D(Fa, Fb)` is injective, and whether it is onto.
    ///
    /// For each `a`, the pairs `(b, F f)` for `f` leaving `a` are sorted, so
    /// that equal images within one hom-set are adjacent (faithfulness).
    /// The distinct pairs are a subset of `{(b, h) : h ∈ D(Fa, Fb)}`, whose
    /// size is `Σ_b |D(Fa, Fb)| = Σ_{h ∈ out(Fa)} |F⁻¹(cod h)|`; so every
    /// hom-set map out of `a` is onto iff the number of distinct pairs
    /// equals that sum (a subset of a finite set with as many elements is
    /// the whole set). The sum depends only on `Fa` and is computed once
    /// per object of `D`. Cost `O(m log m + o + o_D + m_D)`, with no pass
    /// over all pairs of objects.
    fn hom_images(&self) -> (bool, bool) {
        let (c, d) = (&*self.source, &*self.target);
        let mut preimages = vec![0usize; d.object_count()];
        for &e in &self.objects {
            preimages[e as usize] += 1;
        }
        let mut available: Vec<Option<usize>> = vec![None; d.object_count()];
        let (mut faithful, mut full) = (true, true);
        let mut pairs: Vec<(u32, u32)> = Vec::new();
        for a in 0..c.object_count() as u32 {
            pairs.clear();
            pairs.extend(
                c.leaving(a)
                    .iter()
                    .map(|&f| (c.cod(f), self.morphisms[f as usize])),
            );
            pairs.sort_unstable();
            let all = pairs.len();
            pairs.dedup();
            faithful &= pairs.len() == all;
            if full {
                let fa = self.objects[a as usize] as usize;
                let count = *available[fa].get_or_insert_with(|| {
                    d.leaving(fa as u32)
                        .iter()
                        .map(|&h| preimages[d.cod(h) as usize])
                        .sum()
                });
                full = pairs.len() == count;
            }
            if !faithful && !full {
                break;
            }
        }
        (faithful, full)
    }
    /// Injective on every hom-set `C(a, b) → D(Fa, Fb)`.
    pub fn is_faithful(&self) -> bool {
        self.hom_images().0
    }
    /// Surjective on every hom-set `C(a, b) → D(Fa, Fb)`.
    pub fn is_full(&self) -> bool {
        self.hom_images().1
    }
    /// Every object of the target is isomorphic to some `F a` (by the
    /// isomorphism classes of the target, `O(P_D)`; no skeleton is built).
    pub fn is_essentially_surjective(&self) -> Result<bool> {
        let classes = self.target.isomorphism_classes();
        let mut hit = vec![false; self.target.object_count()];
        for &b in &self.objects {
            hit[classes[b as usize] as usize] = true;
        }
        Ok(classes.iter().all(|&root| hit[root as usize]))
    }
    /// An equivalence of categories: full, faithful and essentially
    /// surjective (equivalent conditions for finite categories, with the
    /// quasi-inverse chosen object by object).
    pub fn is_equivalence(&self) -> Result<bool> {
        let (faithful, full) = self.hom_images();
        Ok(faithful && full && self.is_essentially_surjective()?)
    }
    /// An isomorphism of categories: bijective on objects and morphisms.
    pub fn is_isomorphism(&self) -> bool {
        let bijective = |map: &[u32], n: usize| {
            let mut hit = vec![false; n];
            map.len() == n
                && map
                    .iter()
                    .all(|&x| !std::mem::replace(&mut hit[x as usize], true))
        };
        bijective(&self.objects, self.target.object_count())
            && bijective(&self.morphisms, self.target.morphism_count())
    }
}

/// `map` has `n` entries below `bound`.
fn check_map(what: &'static str, map: &[u32], n: usize, bound: usize) -> Result<()> {
    if map.len() != n {
        return Err(Error::WrongLength {
            what,
            expected: n,
            actual: map.len(),
        });
    }
    match map.iter().position(|&x| x as usize >= bound) {
        Some(index) => Err(Error::OutOfRange {
            what,
            index,
            value: map[index],
        }),
        None => Ok(()),
    }
}

/// A natural transformation `α: F ⇒ G` between functors `C → D` (see the
/// module documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinTransformation {
    source: FinFunctor,
    target: FinFunctor,
    components: Vec<u32>,
}

impl FinTransformation {
    /// Checks that the functors are parallel, that `components[a]` is a
    /// morphism `F a → G a`, and naturality on a generating set.
    pub fn new(source: FinFunctor, target: FinFunctor, components: Vec<u32>) -> Result<Self> {
        if !same(&source.source, &target.source) || !same(&source.target, &target.target) {
            return Err(Error::CategoryMismatch);
        }
        let (c, d) = (&*source.source, &*source.target);
        check_map(
            "components",
            &components,
            c.object_count(),
            d.morphism_count(),
        )?;
        for a in 0..c.object_count() as u32 {
            let alpha = components[a as usize];
            if d.dom(alpha) != source.object(a) || d.cod(alpha) != target.object(a) {
                return Err(Error::ComponentEndpoints { object: a });
            }
        }
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            let left = d.compose(source.morphism(s), components[b]);
            let right = d.compose(components[a], target.morphism(s));
            if left != right {
                return Err(Error::NaturalityFails { morphism: s });
            }
        }
        Ok(Self {
            source,
            target,
            components,
        })
    }
    /// `1_F`.
    pub fn identity(functor: FinFunctor) -> Self {
        let components = functor
            .objects
            .iter()
            .map(|&b| functor.target.identity(b))
            .collect();
        Self {
            source: functor.clone(),
            target: functor,
            components,
        }
    }
    pub fn source(&self) -> &FinFunctor {
        &self.source
    }
    pub fn target(&self) -> &FinFunctor {
        &self.target
    }
    pub fn component(&self, a: u32) -> u32 {
        self.components[a as usize]
    }
    pub fn components(&self) -> &[u32] {
        &self.components
    }
    /// Vertical composite `α ; β: F ⇒ H` for `β: G ⇒ H`.
    pub fn then(&self, next: &FinTransformation) -> Result<FinTransformation> {
        if self.target != next.source {
            return Err(Error::CategoryMismatch);
        }
        let d = &self.source.target;
        let components = (0..self.components.len())
            .map(|a| d.compose(self.components[a], next.components[a]))
            .collect();
        Ok(FinTransformation {
            source: self.source.clone(),
            target: next.target.clone(),
            components,
        })
    }
    /// `H α: H ; F ⇒ H ; G` for `H: B → C` (precomposition).
    pub fn whisker_before(&self, functor: &FinFunctor) -> Result<FinTransformation> {
        Ok(FinTransformation {
            source: functor.then(&self.source)?,
            target: functor.then(&self.target)?,
            components: functor
                .objects
                .iter()
                .map(|&b| self.components[b as usize])
                .collect(),
        })
    }
    /// `α K: F ; K ⇒ G ; K` for `K: D → E` (postcomposition).
    pub fn whisker_after(&self, functor: &FinFunctor) -> Result<FinTransformation> {
        Ok(FinTransformation {
            source: self.source.then(functor)?,
            target: self.target.then(functor)?,
            components: self
                .components
                .iter()
                .map(|&f| functor.morphism(f))
                .collect(),
        })
    }
    /// The horizontal composite `α * β: F ; H ⇒ G ; K` of `α: F ⇒ G`
    /// (`C → D`) and `β: H ⇒ K` (`D → E`): `(α * β)_a = H(α_a) ; β_{G a}`.
    pub fn horizontal(&self, next: &FinTransformation) -> Result<FinTransformation> {
        let (h, k) = (&next.source, &next.target);
        let e = &*h.target;
        let source = self.source.then(h)?;
        let target = self.target.then(k)?;
        let components = (0..self.components.len())
            .map(|a| {
                let ga = self.target.objects[a] as usize;
                e.compose(
                    h.morphisms[self.components[a] as usize],
                    next.components[ga],
                )
            })
            .collect();
        Ok(FinTransformation {
            source,
            target,
            components,
        })
    }
    /// Every component is an isomorphism.
    pub fn is_isomorphism(&self) -> bool {
        let d = &self.source.target;
        self.components.iter().all(|&f| {
            let (a, b) = (d.dom(f), d.cod(f));
            d.leaving(b).iter().zip(d.row_of(f)).any(|(&g, &h)| {
                d.cod(g) == a && h == d.identity(a) && d.compose(g, f) == d.identity(b)
            })
        })
    }
}
