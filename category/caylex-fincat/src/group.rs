//! `BG` for a permutation group `G ≤ Sym(n)` given by generators, without
//! enumerating its morphisms (category/docs/architecture.md §3.2).
//!
//! `BG` has one object and one morphism per element of `G`; `f ; g` is `f`
//! followed by `g` (`Permutation::compose`, the right-action convention of
//! the engine). Morphisms are represented implicitly by the base and
//! strong generating set of `G`: membership is a sift, `|Mor(BG)|` is the
//! exact order, and a morphism is turned into a word in the generators by
//! a straight-line program ([`PermutationGroup::factorize_in_input_generators`])
//! whose length is polynomial in `n`, never in `|G|`.
//!
//! **Functors out of `BG`.** A functor `F` from `BG` is determined by the
//! images `x_i` of the generators `g_i`, and such images extend to a functor
//! iff `g_i ↦ x_i` extends to a homomorphism. That is decided without a
//! presentation of `G`: let `H = ⟨(g_i, x_i)⟩` in the direct product. The
//! first projection `π: H → G` is onto (it maps generators to generators),
//! so a homomorphism `F` with `F(g_i) = x_i` exists iff `π` is injective,
//! iff `|H| = |G|`. (If `F` exists, `H` is its graph; if `π` is injective,
//! `F = π₂ ∘ π⁻¹`.) One Schreier–Sims run on `n + n'` points decides it.
//!
//! **Automorphisms and isomorphisms.** `Aut(BG) = Aut(G)` and `BG ≅ BH`
//! iff `G ≅ H`; both come from `caylex_search` (conjugacy classes, an
//! invariant generating union of classes, and a search on it), which never
//! enumerates the group; the isomorphism is checked again as a functor.
//!
//! **G-sets.** A functor `BG → Set` is a set `X` with an action of `G`.
//! Natural transformations are the `G`-equivariant maps, and a bijection is
//! equivariant iff it commutes with every `F(g_i)`, since the `g_i`
//! generate `G`. So the natural isomorphisms `X ≅ Y` are exactly the
//! isomorphisms of the C-sets over the schema with one object and one
//! endomorphism per generator (no equations), and `Aut(X)` is the
//! centralizer of the image of `G` in `Sym(X)`; both come from
//! `caylex-cset`, at the size of `X` times the number of generators.
use crate::category::ValidatedFinCat;
use crate::error::{Error, Result};
use caylex_bsgs::PermutationGroup;
use caylex_core::GroupOrder;
use caylex_cset::{Analysis, Budget, CSetData, ElementMap, Schema, ValidatedCSet};
use caylex_permutation::Permutation;
use caylex_search::{AutomorphismGroup, AutomorphismOptions};
use std::collections::HashMap;
use std::sync::Arc;

fn options(budget: &Budget) -> AutomorphismOptions {
    AutomorphismOptions::default().with_search(budget.search_config())
}

/// `BG` for a permutation group (see the module documentation).
#[derive(Clone, Debug)]
pub struct DeloopedGroup {
    group: PermutationGroup,
    /// The generators as given (the inputs of `group`, duplicates and
    /// identities included).
    generators: Vec<Permutation>,
    /// One object, one endomorphism per generator, no equations.
    schema: Arc<Schema>,
}

impl DeloopedGroup {
    /// `BG` for `G = ⟨generators⟩ ≤ Sym(degree)`.
    pub fn new(degree: usize, generators: Vec<Permutation>) -> Result<Self> {
        let group = PermutationGroup::new(degree, generators.clone())?;
        let mut b = Schema::builder();
        let x = b.object("X");
        for i in 0..generators.len() {
            b.morphism(format!("g{i}"), x, x);
        }
        Ok(Self {
            group,
            generators,
            schema: Arc::new(b.build()?),
        })
    }
    /// The group, with its base and strong generating set.
    pub fn group(&self) -> &PermutationGroup {
        &self.group
    }
    pub fn generators(&self) -> &[Permutation] {
        &self.generators
    }
    pub fn degree(&self) -> usize {
        self.group.degree()
    }
    /// `|Mor(BG)| = |G|`, exactly.
    pub fn morphism_count(&self) -> GroupOrder {
        self.group.order()
    }
    /// Whether `p` is a morphism, i.e. an element of `G` (one sift).
    pub fn is_morphism(&self, p: &Permutation) -> Result<bool> {
        Ok(p.degree() == self.degree() && self.group.contains(p)?)
    }
    pub fn identity(&self) -> Permutation {
        Permutation::identity(self.degree()).expect("a valid degree")
    }
    /// `f ; g` (`f`, then `g`), for morphisms `f`, `g`.
    pub fn then(&self, f: &Permutation, g: &Permutation) -> Result<Permutation> {
        Ok(f.compose(g)?)
    }
    /// The inverse of a morphism (every morphism of `BG` is invertible).
    pub fn inverse(&self, f: &Permutation) -> Permutation {
        f.inverse()
    }

    /// The image of the morphism `p` under the functor sending generator
    /// `i` to `images[i]` (permutations of `degree` points), evaluated on a
    /// straight-line program for `p`. The caller has checked that the
    /// images define a functor; `Ok(None)` if `p` is not a morphism. The
    /// degree is passed, not read from `images`, so that a group given by
    /// no generators still acts on the right number of points.
    fn evaluate(
        &self,
        p: &Permutation,
        images: &[Permutation],
        degree: usize,
    ) -> Result<Option<Permutation>> {
        if p.degree() != self.degree() {
            return Ok(None);
        }
        let Some(slp) = self.group.factorize_in_input_generators(p)? else {
            return Ok(None);
        };
        Ok(Some(slp.evaluate_on(degree, images)?))
    }

    /// The graph `Γ = ⟨(g_i, x_i)⟩ ≤ Sym(n + degree)` of generator images
    /// `x_i = images[i]` (permutations of `degree` points; see the module
    /// documentation), its Schreier–Sims run started from the base of `G`,
    /// which is a base of `Γ` exactly when the first projection `π: Γ → G`
    /// is injective (as it is for a homomorphism). The point stabilizers of
    /// `n + x` in `Γ`, projected onto the first `n` points, are the
    /// stabilizers `Stab_G(x)` of an action. [`Error::WrongLength`] unless
    /// there is one image per generator, [`Error::Engine`]
    /// (`DegreeMismatch`) for an image of another degree.
    pub fn action_graph(&self, degree: usize, images: &[Permutation]) -> Result<PermutationGroup> {
        if images.len() != self.generators.len() {
            return Err(Error::WrongLength {
                what: "generator images",
                expected: self.generators.len(),
                actual: images.len(),
            });
        }
        let n = self.degree();
        let mut pairs = Vec::with_capacity(images.len());
        for (g, x) in self.generators.iter().zip(images) {
            if x.degree() != degree {
                return Err(Error::Engine(caylex_core::Error::DegreeMismatch {
                    expected: degree,
                    actual: x.degree(),
                }));
            }
            let mut joined = g.images().to_vec();
            joined.extend(x.images().iter().map(|&y| y + n as u32));
            pairs.push(Permutation::new(joined)?);
        }
        Ok(PermutationGroup::with_base(
            n + degree,
            pairs,
            self.group.base(),
        )?)
    }

    /// Whether `generator i ↦ images[i]` (permutations of `degree` points)
    /// extends to a homomorphism, by `|Γ| = |G|` for the graph
    /// [`Self::action_graph`]: one Schreier–Sims run on `n + degree`
    /// points, without the image group `⟨x_i⟩` that [`Self::action`] also
    /// builds. The errors of [`Self::action_graph`].
    pub fn extends_to_homomorphism(&self, degree: usize, images: &[Permutation]) -> Result<bool> {
        Ok(self.action_graph(degree, images)?.order() == self.group.order())
    }

    /// Checks that `generator i ↦ images[i]` (permutations of `degree`
    /// points) extends to a homomorphism ([`Self::extends_to_homomorphism`];
    /// [`Error::NotAHomomorphism`] if not), and returns the image group
    /// `⟨x_i⟩`.
    fn homomorphism_image(
        &self,
        degree: usize,
        images: &[Permutation],
    ) -> Result<PermutationGroup> {
        if !self.extends_to_homomorphism(degree, images)? {
            return Err(Error::NotAHomomorphism);
        }
        Ok(PermutationGroup::new(degree, images.to_vec())?)
    }

    /// The functor `BG -> BH` sending generator `i` to `images[i] ∈ H`, if
    /// these images extend to a homomorphism `G -> H`.
    pub fn functor_to<'a>(
        &'a self,
        target: &'a DeloopedGroup,
        images: Vec<Permutation>,
    ) -> Result<GroupFunctor<'a>> {
        let image = self.homomorphism_image(target.degree(), &images)?;
        for x in &images {
            if !target.group.contains(x)? {
                return Err(Error::NotAMorphism);
            }
        }
        Ok(GroupFunctor {
            source: self,
            target,
            images,
            image,
        })
    }

    /// The `G`-set (functor `BG -> Set`) on `0..size` in which generator `i`
    /// acts by `images[i]`, if these images define an action of `G`.
    pub fn action(&self, size: usize, images: Vec<Permutation>) -> Result<GSet<'_>> {
        let image = self.homomorphism_image(size, &images)?;
        let data = CSetData {
            sizes: vec![size],
            maps: images.iter().map(|x| x.images().to_vec()).collect(),
            attributes: vec![],
        };
        Ok(GSet {
            group: self,
            cset: ValidatedCSet::new(Arc::clone(&self.schema), data)?,
            images,
            image,
        })
    }
    /// `G` acting on `0..n` by its own permutations. The identity is a
    /// homomorphism and its image is `G`, so neither is recomputed.
    pub fn natural_action(&self) -> GSet<'_> {
        let data = CSetData {
            sizes: vec![self.degree()],
            maps: self
                .generators
                .iter()
                .map(|x| x.images().to_vec())
                .collect(),
            attributes: vec![],
        };
        GSet {
            group: self,
            cset: ValidatedCSet::new(Arc::clone(&self.schema), data)
                .expect("permutations of the degree are maps of the set"),
            images: self.generators.clone(),
            image: self.group.clone(),
        }
    }

    /// `Aut(BG)`, which is `Aut(G)`: an automorphism of a one-object
    /// category is an automorphism of its monoid of endomorphisms. Computed
    /// by `caylex_search::automorphism_group` without enumerating `G`.
    pub fn automorphism_group(&self, budget: &Budget) -> Result<AutomorphismGroup> {
        Ok(caylex_search::automorphism_group(
            &self.group,
            &options(budget),
        )?)
    }
    /// An isomorphism of categories `BG ≅ BH` (an isomorphism of groups) as
    /// a functor, or `None`. It is found by `caylex_search::isomorphism` and
    /// then checked again by [`Self::functor_to`] on the generators of `G`.
    pub fn isomorphism_to<'a>(
        &'a self,
        other: &'a DeloopedGroup,
        budget: &Budget,
    ) -> Result<Option<GroupFunctor<'a>>> {
        let Some(iso) = caylex_search::isomorphism(&self.group, &other.group, &options(budget))?
        else {
            return Ok(None);
        };
        let images = self
            .generators
            .iter()
            .map(|g| {
                iso.apply(g)?.ok_or(caylex_core::Error::Verification(
                    "a generator outside G".into(),
                ))
            })
            .collect::<caylex_core::Result<Vec<_>>>()?;
        let functor = self.functor_to(other, images)?;
        if !functor.is_isomorphism() {
            return Err(Error::CertificateRejected("isomorphism of groups"));
        }
        Ok(Some(functor))
    }

    /// `BG` as a finite category with its composition table, if `|G| ≤
    /// limit`, with the element behind each morphism. This enumerates `G`
    /// and costs `|G|²` compositions; use it only for small groups.
    pub fn to_fincat(&self, limit: usize) -> Result<Option<(ValidatedFinCat, Vec<Permutation>)>> {
        let Some(elements) = self.group.elements(limit)? else {
            return Ok(None);
        };
        let index: HashMap<&[u32], u32> = elements
            .iter()
            .enumerate()
            .map(|(i, p)| (p.images(), i as u32))
            .collect();
        let unit = index[self.identity().images()];
        let m = elements.len();
        // Composition of permutations is associative with the identity as
        // unit, so only closure (the product is an element) needs checking.
        let mut product = Vec::with_capacity(self.degree());
        let category =
            ValidatedFinCat::from_fn_proven(1, vec![0; m], vec![0; m], vec![unit], |a, b| {
                elements[a as usize]
                    .compose_into(&elements[b as usize], &mut product)
                    .ok()?;
                index.get(product.as_slice()).copied()
            })?;
        Ok(Some((category, elements)))
    }
}

/// A functor `BG -> BH`, i.e. a homomorphism `G -> H`, given on generators
/// and checked by [`DeloopedGroup::functor_to`].
#[derive(Clone, Debug)]
pub struct GroupFunctor<'a> {
    source: &'a DeloopedGroup,
    target: &'a DeloopedGroup,
    images: Vec<Permutation>,
    /// The image subgroup of `H`.
    image: PermutationGroup,
}
impl GroupFunctor<'_> {
    pub fn images(&self) -> &[Permutation] {
        &self.images
    }
    /// The image of a morphism of `BG`, or `None` if it is not one.
    pub fn apply(&self, p: &Permutation) -> Result<Option<Permutation>> {
        self.source.evaluate(p, &self.images, self.target.degree())
    }
    /// The image subgroup `F(G) ≤ H`.
    pub fn image(&self) -> &PermutationGroup {
        &self.image
    }
    /// Faithful (injective on hom-sets): the homomorphism is injective,
    /// `|F(G)| = |G|`.
    pub fn is_faithful(&self) -> bool {
        self.image.order() == self.source.group.order()
    }
    /// Full (onto hom-sets): the homomorphism is onto, `|F(G)| = |H|`.
    pub fn is_full(&self) -> bool {
        self.image.order() == self.target.group.order()
    }
    /// An isomorphism of categories `BG ≅ BH`: faithful and full (both
    /// have one object).
    pub fn is_isomorphism(&self) -> bool {
        self.is_faithful() && self.is_full()
    }
}

/// A finite `G`-set, i.e. a functor `BG -> Set`, checked by
/// [`DeloopedGroup::action`]. As a C-set it has one set and one map per
/// generator (see the module documentation).
#[derive(Clone, Debug)]
pub struct GSet<'a> {
    group: &'a DeloopedGroup,
    cset: ValidatedCSet,
    images: Vec<Permutation>,
    /// The image of `G` in `Sym(X)`.
    image: PermutationGroup,
}
impl GSet<'_> {
    pub fn size(&self) -> usize {
        self.cset.data().sizes[0]
    }
    /// The permutation of the set by which generator `i` acts.
    pub fn generator_images(&self) -> &[Permutation] {
        &self.images
    }
    /// The permutation of the set by which the morphism `p` acts, or `None`
    /// if `p` is not in `G`.
    pub fn act(&self, p: &Permutation) -> Result<Option<Permutation>> {
        self.group.evaluate(p, &self.images, self.size())
    }
    /// The image of `G` in `Sym(X)`.
    pub fn image(&self) -> &PermutationGroup {
        &self.image
    }
    /// The orbits, each sorted, ordered by their least point.
    pub fn orbits(&self) -> Vec<Vec<u32>> {
        let mut orbits = self.image.orbits();
        for orbit in &mut orbits {
            orbit.sort_unstable();
        }
        orbits.sort_unstable();
        orbits
    }
    /// The C-set behind this `G`-set.
    pub fn cset(&self) -> &ValidatedCSet {
        &self.cset
    }
    /// `Aut(X)` (the centralizer of the image of `G` in `Sym(X)`) and the
    /// canonical form of `X` among the `G`-sets of this generating tuple.
    pub fn analyze(&self, budget: &Budget) -> Result<Analysis> {
        Ok(self.cset.analyze(budget)?)
    }
    /// A natural isomorphism `self ≅ other` (a `G`-equivariant bijection,
    /// `map[x]` the image of `x`), checked against every generator by
    /// `caylex-cset`, or `None`. Both must be `G`-sets of the same
    /// `DeloopedGroup` generators.
    pub fn isomorphism_to(&self, other: &Self, budget: &Budget) -> Result<Option<Vec<u32>>> {
        if self.group.generators != other.group.generators {
            return Err(Error::GroupMismatch);
        }
        let map: Option<ElementMap> = self.cset.isomorphism_to(&other.cset, budget)?;
        Ok(map.map(|mut map| map.maps.swap_remove(0)))
    }
}
