//! Functors from a finite category to finite sets (copresheaves, `C`-sets
//! with every morphism tabulated), and the constructions on them:
//! representables, the category of elements, limits and colimits, natural
//! transformations, and data migration along a functor `F: C → D`
//! (`Δ_F` by precomposition, `Σ_F` and `Π_F`, its left and right adjoints,
//! by the pointwise Kan extension formulas).
//!
//! **Functoriality** of `X` is checked like that of a functor (see
//! [`crate::functor`]): identities act trivially and `X(f ; s) = X(s) ∘ X(f)`
//! for every `f` and every `s` in a generating set.
//!
//! **Families.** Limits, `Π_F` and the natural transformations `X ⇒ Y` are
//! all sets of compatible families: one value `v_n ∈ 0..size_n` per node of
//! a finite graph whose arcs carry maps, with `map(v_from) = v_to` on every
//! arc. They are enumerated by depth-first search, each assignment forcing
//! the values along its outgoing arcs and checking every arc whose ends are
//! both assigned. A natural transformation `X ⇒ Y` is such a family over
//! the elements `(c, x)` of `X` (values in `Y(c)`, arcs `(c, x) → (c',
//! X(f) x)` with map `Y(f)` for generators `f`): it is the limit of `Y`
//! over the category of elements of `X`.
//!
//! **Kan extensions** (`F: C → D`, `X: C → Set`, everything finite):
//! - `(Σ_F X)(d)` is the colimit over the comma category `(F ↓ d)`: the
//!   triples `(c, g: F c → d, x ∈ X(c))` modulo the equivalence generated
//!   by `(c, F f ; g', x) ~ (c', g', X(f) x)` for generators `f: c → c'`
//!   (generators suffice: a composite's relation is the chain of its
//!   factors'), with `h: d → d'` acting by `[(c, g, x)] ↦ [(c, g ; h, x)]`.
//! - `(Π_F X)(d)` is the limit over `(d ↓ F)`: the families
//!   `(x_{(c, g)})` for `g: d → F c` with `x_{(c', g ; F f)} = X(f) x_{(c, g)}`
//!   for generators `f: c → c'`, with `h: d → d'` acting by
//!   `y_{(c, g')} = x_{(c, h ; g')}`.
//!
//! These are the standard pointwise formulas (Mac Lane, *Categories for the
//! Working Mathematician*, X.3); results are checked as copresheaves on
//! construction, and the tests check the adjunctions `Σ_F ⊣ Δ_F ⊣ Π_F` by
//! counting natural transformations.
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use crate::functor::{FinFunctor, Word, same};
use std::sync::Arc;

/// A functor `C → FinSet`: a finite set `0..sizes[c]` per object and a map
/// per morphism (`maps[f][x]` is `X(f)(x)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Copresheaf {
    category: Arc<ValidatedFinCat>,
    sizes: Vec<usize>,
    maps: Vec<Vec<u32>>,
}

/// A colimit of a copresheaf: a set and the leg of each object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Colimit {
    pub size: usize,
    /// `legs[c][x]` is the class of `x ∈ X(c)`.
    pub legs: Vec<Vec<u32>>,
}

/// The category of elements `∫X` and its projection to `C`.
#[derive(Clone, Debug)]
pub struct Elements {
    pub category: Arc<ValidatedFinCat>,
    /// `(c, x)` of each object of `∫X`.
    pub objects: Vec<(u32, u32)>,
    /// `(f, x)` of each morphism of `∫X` (`f` acting on `x ∈ X(dom f)`).
    pub morphisms: Vec<(u32, u32)>,
    /// The projection `∫X → C`, `(c, x) ↦ c`, `(f, x) ↦ f`.
    pub projection: FinFunctor,
}

impl Copresheaf {
    /// Checks shapes, ranges, identities and functoriality on a generating
    /// set.
    pub fn new(
        category: Arc<ValidatedFinCat>,
        sizes: Vec<usize>,
        maps: Vec<Vec<u32>>,
    ) -> Result<Self> {
        let c = &*category;
        if sizes.len() != c.object_count() {
            return Err(Error::WrongLength {
                what: "sets",
                expected: c.object_count(),
                actual: sizes.len(),
            });
        }
        if maps.len() != c.morphism_count() {
            return Err(Error::WrongLength {
                what: "maps",
                expected: c.morphism_count(),
                actual: maps.len(),
            });
        }
        for (f, map) in maps.iter().enumerate() {
            let (a, b) = (c.dom(f as u32) as usize, c.cod(f as u32) as usize);
            if map.len() != sizes[a] {
                return Err(Error::WrongLength {
                    what: "map",
                    expected: sizes[a],
                    actual: map.len(),
                });
            }
            if let Some(index) = map.iter().position(|&y| y as usize >= sizes[b]) {
                return Err(Error::OutOfRange {
                    what: "map",
                    index,
                    value: map[index],
                });
            }
        }
        for a in 0..c.object_count() as u32 {
            let id = &maps[c.identity(a) as usize];
            if id.iter().enumerate().any(|(x, &y)| y as usize != x) {
                return Err(Error::ActionIdentity { object: a });
            }
        }
        for f in 0..c.morphism_count() as u32 {
            for &s in c.generators_leaving(c.cod(f)) {
                let (fs, xf, xs) = (
                    &maps[c.compose(f, s) as usize],
                    &maps[f as usize],
                    &maps[s as usize],
                );
                if fs.iter().zip(xf).any(|(&y, &x)| y != xs[x as usize]) {
                    return Err(Error::ActionComposite {
                        first: f,
                        second: s,
                    });
                }
            }
        }
        Ok(Self {
            category,
            sizes,
            maps,
        })
    }

    /// The copresheaf with the given sets in which `generators[i]` acts by
    /// `generator_maps[i]`, extended to composites and checked by
    /// [`Self::new`].
    pub fn extend(
        category: Arc<ValidatedFinCat>,
        sizes: Vec<usize>,
        generators: &[u32],
        generator_maps: Vec<Vec<u32>>,
    ) -> Result<Self> {
        if sizes.len() != category.object_count() {
            return Err(Error::WrongLength {
                what: "sets",
                expected: category.object_count(),
                actual: sizes.len(),
            });
        }
        if generators.len() != generator_maps.len() {
            return Err(Error::WrongLength {
                what: "generator maps",
                expected: generators.len(),
                actual: generator_maps.len(),
            });
        }
        category.check_generators(generators)?;
        for (&s, map) in generators.iter().zip(&generator_maps) {
            let (a, b) = (category.dom(s) as usize, category.cod(s) as usize);
            if map.len() != sizes[a] {
                return Err(Error::WrongLength {
                    what: "generator map",
                    expected: sizes[a],
                    actual: map.len(),
                });
            }
            if let Some(index) = map.iter().position(|&y| y as usize >= sizes[b]) {
                return Err(Error::OutOfRange {
                    what: "generator map",
                    index,
                    value: map[index],
                });
            }
        }
        let (words, order) = category.words(generators);
        let mut maps: Vec<Vec<u32>> = vec![Vec::new(); category.morphism_count()];
        for f in order {
            let a = category.dom(f) as usize;
            maps[f as usize] = match words[f as usize].expect("in the order") {
                Word::Identity => (0..sizes[a] as u32).collect(),
                Word::Generator(i) => generator_maps[i].clone(),
                Word::Product(e, i) => maps[e as usize]
                    .iter()
                    .map(|&x| generator_maps[i][x as usize])
                    .collect(),
            };
        }
        if let Some(f) = (0..category.morphism_count())
            .find(|&f| maps[f].is_empty() && sizes[category.dom(f as u32) as usize] > 0)
        {
            return Err(Error::NotGenerated { morphism: f as u32 });
        }
        Self::new(category, sizes, maps)
    }

    /// The representable `C(a, -)`: `C(a, b)` numbered in the order of
    /// `leaving(a)`, morphisms acting by composition.
    pub fn representable(category: Arc<ValidatedFinCat>, a: u32) -> Self {
        let c = &*category;
        let mut index = vec![u32::MAX; c.morphism_count()];
        let mut sizes = vec![0usize; c.object_count()];
        for &g in c.leaving(a) {
            index[g as usize] = sizes[c.cod(g) as usize] as u32;
            sizes[c.cod(g) as usize] += 1;
        }
        let mut members: Vec<Vec<u32>> = vec![Vec::new(); c.object_count()];
        for &g in c.leaving(a) {
            members[c.cod(g) as usize].push(g);
        }
        let maps = (0..c.morphism_count() as u32)
            .map(|f| {
                members[c.dom(f) as usize]
                    .iter()
                    .map(|&g| index[c.compose(g, f) as usize])
                    .collect()
            })
            .collect();
        Self {
            category,
            sizes,
            maps,
        }
    }
    /// The terminal copresheaf (one element everywhere).
    pub fn terminal(category: Arc<ValidatedFinCat>) -> Self {
        let sizes = vec![1; category.object_count()];
        let maps = vec![vec![0]; category.morphism_count()];
        Self {
            category,
            sizes,
            maps,
        }
    }

    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    pub fn size(&self, a: u32) -> usize {
        self.sizes[a as usize]
    }
    pub fn sizes(&self) -> &[usize] {
        &self.sizes
    }
    /// `X(f)`.
    pub fn map(&self, f: u32) -> &[u32] {
        &self.maps[f as usize]
    }

    /// The colimit: `⊔ X(c)` modulo `x ~ X(s)(x)` for generators `s`
    /// (union-find; classes numbered by first element).
    pub fn colimit(&self) -> Colimit {
        let c = &*self.category;
        let offsets = offsets(&self.sizes);
        let mut forest = Forest::new(*offsets.last().unwrap());
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            for (x, &y) in self.maps[s as usize].iter().enumerate() {
                forest.union(offsets[a] + x, offsets[b] + y as usize);
            }
        }
        let (size, class) = forest.classes();
        let legs = (0..c.object_count())
            .map(|a| (0..self.sizes[a]).map(|x| class[offsets[a] + x]).collect())
            .collect();
        Colimit { size, legs }
    }

    /// The limit: every family `(x_c)` with `X(s)(x_a) = x_b` for generators
    /// `s: a → b`. Fails with [`Error::LimitExceeded`] if there are more than
    /// `limit` (a limit can have up to `Π_c |X(c)|` elements).
    pub fn limit(&self, limit: usize) -> Result<Vec<Vec<u32>>> {
        let c = &*self.category;
        let arcs: Vec<Arc3> = c
            .generating_set()
            .iter()
            .map(|&s| Arc3 {
                from: c.dom(s) as usize,
                to: c.cod(s) as usize,
                map: s as usize,
            })
            .collect();
        families(&self.sizes, &arcs, &self.maps, limit)
    }

    /// Whether `components[c]: X(c) → Y(c)` form a natural transformation
    /// `self ⇒ other` (checked on a generating set).
    pub fn is_natural(&self, other: &Copresheaf, components: &[Vec<u32>]) -> bool {
        let c = &*self.category;
        if !same(&self.category, &other.category) || components.len() != c.object_count() {
            return false;
        }
        let shapes = (0..c.object_count()).all(|a| {
            components[a].len() == self.sizes[a]
                && components[a].iter().all(|&y| (y as usize) < other.sizes[a])
        });
        shapes
            && c.generating_set().iter().all(|&s| {
                let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
                (0..self.sizes[a]).all(|x| {
                    other.maps[s as usize][components[a][x] as usize]
                        == components[b][self.maps[s as usize][x] as usize]
                })
            })
    }

    /// Every natural transformation `self ⇒ other`, as components
    /// (`result[k][c][x]`), found as the families over the elements of
    /// `self` (see the module documentation). Fails if there are more than
    /// `limit`.
    pub fn homomorphisms(&self, other: &Copresheaf, limit: usize) -> Result<Vec<Vec<Vec<u32>>>> {
        if !same(&self.category, &other.category) {
            return Err(Error::CategoryMismatch);
        }
        let c = &*self.category;
        let offsets = offsets(&self.sizes);
        let nodes: Vec<usize> = (0..c.object_count())
            .flat_map(|a| std::iter::repeat_n(other.sizes[a], self.sizes[a]))
            .collect();
        let mut arcs = Vec::new();
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s) as usize, c.cod(s) as usize);
            for (x, &y) in self.maps[s as usize].iter().enumerate() {
                arcs.push(Arc3 {
                    from: offsets[a] + x,
                    to: offsets[b] + y as usize,
                    map: s as usize,
                });
            }
        }
        let mut out = Vec::new();
        let mut overflow = false;
        for_each_family(&nodes, &arcs, &other.maps, &mut |values| {
            if out.len() == limit {
                overflow = true;
                return false;
            }
            out.push(
                (0..c.object_count())
                    .map(|a| values[offsets[a]..offsets[a + 1]].to_vec())
                    .collect(),
            );
            true
        });
        if overflow {
            return Err(Error::LimitExceeded {
                what: "natural transformations",
                limit,
            });
        }
        Ok(out)
    }

    /// The category of elements `∫X` with its projection to `C`.
    pub fn elements(&self) -> Result<Elements> {
        let c = &*self.category;
        let object_offsets = offsets(&self.sizes);
        let mut objects = Vec::with_capacity(*object_offsets.last().unwrap());
        for (a, &size) in self.sizes.iter().enumerate() {
            objects.extend((0..size as u32).map(|x| (a as u32, x)));
        }
        let mut morphisms = Vec::new();
        let mut morphism_offsets = Vec::with_capacity(c.morphism_count() + 1);
        for f in 0..c.morphism_count() as u32 {
            morphism_offsets.push(morphisms.len());
            morphisms.extend((0..self.size(c.dom(f)) as u32).map(|x| (f, x)));
        }
        morphism_offsets.push(morphisms.len());
        let object = |a: u32, x: u32| (object_offsets[a as usize] + x as usize) as u32;
        let dom: Vec<u32> = morphisms
            .iter()
            .map(|&(f, x)| object(c.dom(f), x))
            .collect();
        let cod: Vec<u32> = morphisms
            .iter()
            .map(|&(f, x)| object(c.cod(f), self.maps[f as usize][x as usize]))
            .collect();
        let identity = objects
            .iter()
            .map(|&(a, x)| (morphism_offsets[c.identity(a) as usize] + x as usize) as u32)
            .collect();
        // `(f, x) ; (g, X(f) x) = (f ; g, x)`: endpoints and identity laws
        // follow from those of `C` and the functoriality of `X`, and
        // associativity from that of `C`; the projection preserves all of
        // it by definition.
        let category = Arc::new(ValidatedFinCat::from_fn_proven(
            objects.len(),
            dom,
            cod,
            identity,
            |u, v| {
                let ((f, x), (g, _)) = (morphisms[u as usize], morphisms[v as usize]);
                Some((morphism_offsets[c.compose(f, g) as usize] + x as usize) as u32)
            },
        )?);
        let projection = FinFunctor::proven(
            Arc::clone(&category),
            Arc::clone(&self.category),
            objects.iter().map(|&(a, _)| a).collect(),
            morphisms.iter().map(|&(f, _)| f).collect(),
        );
        Ok(Elements {
            category,
            objects,
            morphisms,
            projection,
        })
    }

    /// `Δ_F X = X ∘ F` for `F: C → D` and this copresheaf on `D`.
    pub fn pullback(&self, along: &FinFunctor) -> Result<Copresheaf> {
        if !same(&self.category, along.target()) {
            return Err(Error::CategoryMismatch);
        }
        let c = along.source();
        Ok(Copresheaf {
            category: Arc::clone(c),
            sizes: (0..c.object_count() as u32)
                .map(|a| self.sizes[along.object(a) as usize])
                .collect(),
            maps: (0..c.morphism_count() as u32)
                .map(|f| self.maps[along.morphism(f) as usize].clone())
                .collect(),
        })
    }

    /// `Σ_F X` for `F: C → D` and this copresheaf on `C`, with the unit
    /// `η_c: X(c) → (Σ_F X)(F c)` (`unit[c][x]`). See the module
    /// documentation for the formula.
    pub fn left_kan(&self, along: &FinFunctor) -> Result<(Copresheaf, Vec<Vec<u32>>)> {
        if !same(&self.category, along.source()) {
            return Err(Error::CategoryMismatch);
        }
        let (c, d) = (&*self.category, &**along.target());
        // Triples (a, g, x): block of |X(a)| elements per (a, g) with g
        // leaving F a, at `block(a, g) + x`.
        let mut base = Vec::with_capacity(c.object_count() + 1);
        let mut total = 0usize;
        for a in 0..c.object_count() as u32 {
            base.push(total);
            total += d.leaving(along.object(a)).len() * self.size(a);
        }
        base.push(total);
        let block = |a: u32, g: u32| base[a as usize] + d.slot(g) * self.size(a);
        let mut forest = Forest::new(total);
        for &s in c.generating_set() {
            let (a, b) = (c.dom(s), c.cod(s));
            let (fs, map) = (along.morphism(s), &self.maps[s as usize]);
            for &g in d.leaving(along.object(b)) {
                let (from, to) = (block(a, d.compose(fs, g)), block(b, g));
                for (x, &y) in map.iter().enumerate() {
                    forest.union(from + x, to + y as usize);
                }
            }
        }
        // Number the classes per object of D, by first triple.
        let mut number = vec![u32::MAX; total];
        let mut sizes = vec![0usize; d.object_count()];
        let mut representative: Vec<Vec<(u32, u32, u32)>> = vec![Vec::new(); d.object_count()];
        for a in 0..c.object_count() as u32 {
            for &g in d.leaving(along.object(a)) {
                let start = block(a, g);
                for x in 0..self.size(a) as u32 {
                    let root = forest.find(start + x as usize);
                    if number[root] == u32::MAX {
                        let e = d.cod(g) as usize;
                        number[root] = sizes[e] as u32;
                        sizes[e] += 1;
                        representative[e].push((a, g, x));
                    }
                }
            }
        }
        let mut class = |t: usize| number[forest.find(t)];
        let maps = (0..d.morphism_count() as u32)
            .map(|h| {
                representative[d.dom(h) as usize]
                    .iter()
                    .map(|&(a, g, x)| class(block(a, d.compose(g, h)) + x as usize))
                    .collect()
            })
            .collect();
        let unit = (0..c.object_count() as u32)
            .map(|a| {
                let id = d.identity(along.object(a));
                let start = block(a, id);
                (0..self.size(a)).map(|x| class(start + x)).collect()
            })
            .collect();
        Ok((
            Copresheaf::new(Arc::clone(along.target()), sizes, maps)?,
            unit,
        ))
    }

    /// `Π_F X` for `F: C → D` and this copresheaf on `C`, with the counit
    /// `ε_c: (Π_F X)(F c) → X(c)` (`counit[c][y]`, the family's value at
    /// `(c, id)`). See the module documentation for the formula. Fails with
    /// [`Error::LimitExceeded`] if some `(Π_F X)(e)` has more than `limit`
    /// elements.
    ///
    /// The families of each `(e ↓ F)` come out of the search in increasing
    /// lexicographic order (it branches on the least unassigned node and
    /// tries values in increasing order), so the family `y` that `h` sends
    /// a family to is found by binary search.
    pub fn right_kan(
        &self,
        along: &FinFunctor,
        limit: usize,
    ) -> Result<(Copresheaf, Vec<Vec<u32>>)> {
        if !same(&self.category, along.source()) {
            return Err(Error::CategoryMismatch);
        }
        let (c, d) = (&*self.category, &**along.target());
        // The objects of C over each object of D, increasing, and the rank
        // of each object in its list.
        let mut over: Vec<Vec<u32>> = vec![Vec::new(); d.object_count()];
        let mut rank = vec![0usize; c.object_count()];
        for a in 0..c.object_count() as u32 {
            let list = &mut over[along.object(a) as usize];
            rank[a as usize] = list.len();
            list.push(a);
        }
        let commas: Vec<Comma> = (0..d.object_count() as u32)
            .map(|e| Comma::new(d, e, &over, &rank))
            .collect();
        let mut families_of: Vec<Vec<Vec<u32>>> = Vec::with_capacity(d.object_count());
        for (e, comma) in commas.iter().enumerate() {
            let sizes: Vec<usize> = comma.nodes.iter().map(|&(a, _)| self.size(a)).collect();
            let mut arcs = Vec::new();
            for (from, &(a, g)) in comma.nodes.iter().enumerate() {
                for &s in c.generators_leaving(a) {
                    let g_next = d.compose(g, along.morphism(s));
                    arcs.push(Arc3 {
                        from,
                        to: comma.node(d, c.cod(s), g_next, &rank),
                        map: s as usize,
                    });
                }
            }
            let families = families(&sizes, &arcs, &self.maps, limit)?;
            debug_assert!(
                families.windows(2).all(|w| w[0] < w[1]),
                "families of {e} sorted"
            );
            families_of.push(families);
        }
        let mut maps = Vec::with_capacity(d.morphism_count());
        let (mut pull, mut y) = (Vec::new(), Vec::new());
        for h in 0..d.morphism_count() as u32 {
            let (e, e2) = (d.dom(h) as usize, d.cod(h) as usize);
            // y_{(a, g')} = x_{(a, h ; g')} for every node of (e2 ↓ F).
            pull.clear();
            pull.extend(
                commas[e2]
                    .nodes
                    .iter()
                    .map(|&(a, g2)| commas[e].node(d, a, d.compose(h, g2), &rank)),
            );
            let mut map = Vec::with_capacity(families_of[e].len());
            for x in &families_of[e] {
                y.clear();
                y.extend(pull.iter().map(|&i| x[i]));
                let index = families_of[e2].binary_search(&y).map_err(|_| {
                    Error::CertificateRejected("a family of the right Kan extension")
                })?;
                map.push(index as u32);
            }
            maps.push(map);
        }
        let sizes = families_of.iter().map(Vec::len).collect();
        let counit = (0..c.object_count() as u32)
            .map(|a| {
                let e = along.object(a);
                let node = commas[e as usize].node(d, a, d.identity(e), &rank);
                families_of[e as usize].iter().map(|x| x[node]).collect()
            })
            .collect();
        Ok((
            Copresheaf::new(Arc::clone(along.target()), sizes, maps)?,
            counit,
        ))
    }
}

/// The nodes `(a, g: e → F a)` of a comma category `(e ↓ F)`, ordered by
/// `a` and then by the position of `g` in `leaving(e)`, with an index from
/// `(position of g, rank of a among the objects over cod g)` to the node.
struct Comma {
    nodes: Vec<(u32, u32)>,
    /// Start of each position of `leaving(e)` in `index`.
    start: Vec<usize>,
    index: Vec<usize>,
}
impl Comma {
    fn new(d: &ValidatedFinCat, e: u32, over: &[Vec<u32>], rank: &[usize]) -> Self {
        let leaving = d.leaving(e);
        let mut start = Vec::with_capacity(leaving.len() + 1);
        let mut keyed: Vec<(u32, usize, u32)> = Vec::new();
        let mut total = 0;
        for (slot, &g) in leaving.iter().enumerate() {
            start.push(total);
            let objects = &over[d.cod(g) as usize];
            total += objects.len();
            keyed.extend(objects.iter().map(|&a| (a, slot, g)));
        }
        start.push(total);
        keyed.sort_unstable();
        let mut index = vec![0usize; total];
        for (i, &(a, slot, _)) in keyed.iter().enumerate() {
            index[start[slot] + rank[a as usize]] = i;
        }
        Self {
            nodes: keyed.into_iter().map(|(a, _, g)| (a, g)).collect(),
            start,
            index,
        }
    }
    /// The node `(a, g)`; `g` must leave `e` and end at `F a`.
    fn node(&self, d: &ValidatedFinCat, a: u32, g: u32, rank: &[usize]) -> usize {
        self.index[self.start[d.slot(g)] + rank[a as usize]]
    }
}

fn offsets(sizes: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(sizes.len() + 1);
    out.push(0);
    for &s in sizes {
        out.push(out.last().unwrap() + s);
    }
    out
}

/// Union-find with path halving and union by size. Classes are numbered
/// by their first element ([`Forest::classes`]), so the numbering does not
/// depend on which root survives.
struct Forest {
    parent: Vec<usize>,
    size: Vec<usize>,
}
impl Forest {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            size: vec![1; n],
        }
    }
    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }
    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            let (big, small) = if self.size[a] >= self.size[b] {
                (a, b)
            } else {
                (b, a)
            };
            self.parent[small] = big;
            self.size[big] += self.size[small];
        }
    }
    /// The number of classes and the class of each element, numbered by
    /// first element.
    fn classes(&mut self) -> (usize, Vec<u32>) {
        let n = self.parent.len();
        let mut number = vec![u32::MAX; n];
        let mut count = 0;
        let mut class = Vec::with_capacity(n);
        for x in 0..n {
            let r = self.find(x);
            if number[r] == u32::MAX {
                number[r] = count;
                count += 1;
            }
            class.push(number[r]);
        }
        (count as usize, class)
    }
}

/// An arc of a family problem: `maps[map][v_from] = v_to`.
struct Arc3 {
    from: usize,
    to: usize,
    map: usize,
}

/// Every compatible family (see the module documentation), in the order
/// the search finds them (increasing lexicographic order); at most `limit`
/// of them, else [`Error::LimitExceeded`].
fn families(
    sizes: &[usize],
    arcs: &[Arc3],
    maps: &[Vec<u32>],
    limit: usize,
) -> Result<Vec<Vec<u32>>> {
    let mut out = Vec::new();
    let mut overflow = false;
    for_each_family(sizes, arcs, maps, &mut |values| {
        if out.len() == limit {
            overflow = true;
            return false;
        }
        out.push(values.to_vec());
        true
    });
    if overflow {
        return Err(Error::LimitExceeded {
            what: "compatible families",
            limit,
        });
    }
    Ok(out)
}

/// Calls `visit` on every compatible family until it returns `false`.
fn for_each_family(
    sizes: &[usize],
    arcs: &[Arc3],
    maps: &[Vec<u32>],
    visit: &mut dyn FnMut(&[u32]) -> bool,
) {
    let n = sizes.len();
    let mut incident: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, arc) in arcs.iter().enumerate() {
        incident[arc.from].push(i);
        if arc.to != arc.from {
            incident[arc.to].push(i);
        }
    }
    let mut search = FamilySearch {
        sizes,
        arcs,
        maps,
        incident,
        value: vec![u32::MAX; n],
        trail: Vec::new(),
        queue: Vec::new(),
    };
    search.run(visit);
}

struct FamilySearch<'a> {
    sizes: &'a [usize],
    arcs: &'a [Arc3],
    maps: &'a [Vec<u32>],
    incident: Vec<Vec<usize>>,
    value: Vec<u32>,
    /// Nodes assigned, in order, for undoing.
    trail: Vec<usize>,
    /// Scratch queue of [`Self::assign`].
    queue: Vec<(usize, u32)>,
}
impl FamilySearch<'_> {
    /// Assigns `v` to `node` and propagates along arcs; `false` on a
    /// conflict (the trail records what to undo either way).
    fn assign(&mut self, node: usize, v: u32) -> bool {
        self.queue.clear();
        self.queue.push((node, v));
        while let Some((u, v)) = self.queue.pop() {
            match self.value[u] {
                x if x == v => continue,
                u32::MAX => {
                    self.value[u] = v;
                    self.trail.push(u);
                }
                _ => return false,
            }
            for &k in &self.incident[u] {
                let arc = &self.arcs[k];
                let map = &self.maps[arc.map];
                if arc.from == u {
                    let forced = map[v as usize];
                    if arc.to == u {
                        if forced != v {
                            return false;
                        }
                    } else {
                        self.queue.push((arc.to, forced));
                    }
                } else if self.value[arc.from] != u32::MAX
                    && map[self.value[arc.from] as usize] != v
                {
                    return false;
                }
            }
        }
        true
    }
    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let u = self.trail.pop().unwrap();
            self.value[u] = u32::MAX;
        }
    }
    /// Depth-first search with an explicit stack (no recursion, so the depth
    /// is not limited by the thread's stack). Each frame is a branching
    /// node, the next value to try and the trail length before it was
    /// assigned. The node branched on is the least unassigned one, and
    /// values are tried in increasing order.
    fn run(&mut self, visit: &mut dyn FnMut(&[u32]) -> bool) {
        let n = self.sizes.len();
        let mut stack: Vec<(usize, u32, usize)> = Vec::new();
        let mut start = 0;
        loop {
            // Every node below `start` is assigned.
            match (start..n).find(|&u| self.value[u] == u32::MAX) {
                None => {
                    if !visit(&self.value) {
                        return;
                    }
                }
                Some(node) => stack.push((node, 0, self.trail.len())),
            }
            // The next value of the deepest frame that has one left.
            loop {
                let Some(&mut (node, ref mut next, mark)) = stack.last_mut() else {
                    return;
                };
                let v = *next;
                if v as usize == self.sizes[node] {
                    self.undo(mark);
                    stack.pop();
                    continue;
                }
                *next += 1;
                self.undo(mark);
                if self.assign(node, v) {
                    start = node + 1;
                    break;
                }
            }
        }
    }
}
