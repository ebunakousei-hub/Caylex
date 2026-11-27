//! The category `[C, FinSet]` of `C`-sets over a finite category `C`
//! (functors to finite sets, `caylex_fincat::Copresheaf`), with natural
//! transformations as morphisms. It is a topos; here it gets every finite
//! limit and colimit, computed pointwise from [`FinSets`].
//!
//! **Pointwise construction.** For a diagram of `C`-sets, the limit at each
//! object `c` is the limit in `FinSets` of the diagram at `c`, and a
//! morphism `f: c → d` acts by the universal morphism of the cone obtained
//! by following the legs at `c` with the diagram's action of `f` (for a
//! product, `P(f) = ⟨π_i ; X_i(f)⟩`). By uniqueness these actions compose
//! and preserve identities, the legs are natural, and a cone of `C`-sets
//! factors through it uniquely, componentwise. Colimits are dual. The
//! result is built with `Copresheaf::new`, which checks functoriality, and
//! universal morphisms with [`NaturalMap::new`], which checks naturality.
use crate::category::{Category, FiniteHomSets};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers,
    HasFiberProducts, HasInitialObject, HasPushouts, HasTerminalObject, IsomorphismTests,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::sync::Arc;

/// An object of [`Copresheaves`].
pub type CSet = Arc<Copresheaf>;

fn same_set(a: &CSet, b: &CSet) -> bool {
    Arc::ptr_eq(a, b) || a == b
}
fn same_category(a: &Arc<ValidatedFinCat>, b: &Arc<ValidatedFinCat>) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// A natural transformation between `C`-sets, checked on construction.
#[derive(Clone, Debug, PartialEq)]
pub struct NaturalMap {
    source: CSet,
    range: CSet,
    /// `components[c][x]` is the image of `x ∈ X(c)`.
    components: Vec<Vec<u32>>,
}

impl NaturalMap {
    /// Checks shapes, ranges and naturality (on a generating set).
    pub fn new(source: CSet, range: CSet, components: Vec<Vec<u32>>) -> Result<Self> {
        if !same_category(source.category(), range.category()) {
            return Err(Error::CategoryMismatch);
        }
        if !source.is_natural(&range, &components) {
            return Err(Error::NotWellDefined("natural transformation"));
        }
        Ok(Self {
            source,
            range,
            components,
        })
    }
    pub fn components(&self) -> &[Vec<u32>] {
        &self.components
    }
    /// The component at `c` as a map of finite sets.
    pub fn component(&self, c: u32) -> FinMap {
        FinMap::raw(
            self.source.size(c),
            self.range.size(c),
            self.components[c as usize].clone(),
        )
    }
}

/// The category of `C`-sets over a finite category `C`.
#[derive(Clone, Debug, PartialEq)]
pub struct Copresheaves {
    category: Arc<ValidatedFinCat>,
}

impl Copresheaves {
    pub fn new(category: Arc<ValidatedFinCat>) -> Self {
        Self { category }
    }
    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    fn objects(&self) -> u32 {
        self.category.object_count() as u32
    }
    fn check(&self, x: &CSet) -> Result<()> {
        if same_category(x.category(), &self.category) {
            Ok(())
        } else {
            Err(Error::CategoryMismatch)
        }
    }
    /// `X(f)` as a map of finite sets.
    fn action(&self, x: &Copresheaf, f: u32) -> FinMap {
        let c = &self.category;
        FinMap::raw(x.size(c.dom(f)), x.size(c.cod(f)), x.map(f).to_vec())
    }
    /// The `C`-set with the given sets, each morphism acting by `act(f)`.
    fn build(&self, sizes: Vec<usize>, act: impl Fn(u32) -> Result<FinMap>) -> Result<CSet> {
        let maps = (0..self.category.morphism_count() as u32)
            .map(|f| act(f).map(|m| m.images().to_vec()))
            .collect::<Result<Vec<_>>>()?;
        Ok(Arc::new(Copresheaf::new(
            Arc::clone(&self.category),
            sizes,
            maps,
        )?))
    }
    /// A cone of `C`-sets at the object `c`, as a cone of finite sets.
    fn at(&self, cone: &ConeOf<Self>, c: u32) -> ConeOf<FinSets> {
        Cone {
            vertex: cone.vertex.size(c),
            legs: cone.legs.iter().map(|l| l.component(c)).collect(),
        }
    }
    /// The components of a family of natural maps at `c`.
    fn components_at(family: &[NaturalMap], c: u32) -> Vec<FinMap> {
        family.iter().map(|m| m.component(c)).collect()
    }
    /// Legs `vertex → ends[i]` (or `ends[i] → vertex` for colimits) with
    /// the given components at each object.
    fn legs(
        &self,
        vertex: &CSet,
        ends: &[CSet],
        cones: &[ConeOf<FinSets>],
        into: bool,
    ) -> Result<Vec<NaturalMap>> {
        (0..ends.len())
            .map(|i| {
                let components = cones.iter().map(|k| k.legs[i].images().to_vec()).collect();
                if into {
                    NaturalMap::new(Arc::clone(&ends[i]), Arc::clone(vertex), components)
                } else {
                    NaturalMap::new(Arc::clone(vertex), Arc::clone(&ends[i]), components)
                }
            })
            .collect()
    }
    /// The natural map `source → range` with components `component(c)`.
    fn natural(
        &self,
        source: &CSet,
        range: &CSet,
        component: impl Fn(u32) -> Result<FinMap>,
    ) -> Result<NaturalMap> {
        let components = (0..self.objects())
            .map(|c| component(c).map(|m| m.images().to_vec()))
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(Arc::clone(source), Arc::clone(range), components)
    }
}

impl Category for Copresheaves {
    type Object = CSet;
    type Morphism = NaturalMap;
    fn source(&self, f: &NaturalMap) -> CSet {
        Arc::clone(&f.source)
    }
    fn range(&self, f: &NaturalMap) -> CSet {
        Arc::clone(&f.range)
    }
    fn identity_morphism(&self, a: &CSet) -> NaturalMap {
        NaturalMap {
            source: Arc::clone(a),
            range: Arc::clone(a),
            components: (0..self.objects())
                .map(|c| (0..a.size(c) as u32).collect())
                .collect(),
        }
    }
    fn pre_compose(&self, f: &NaturalMap, g: &NaturalMap) -> Result<NaturalMap> {
        if !same_set(&f.range, &g.source) {
            return Err(Error::NotComposable);
        }
        Ok(NaturalMap {
            source: Arc::clone(&f.source),
            range: Arc::clone(&g.range),
            components: f
                .components
                .iter()
                .zip(&g.components)
                .map(|(a, b)| a.iter().map(|&x| b[x as usize]).collect())
                .collect(),
        })
    }
    fn is_equal_for_morphisms(&self, f: &NaturalMap, g: &NaturalMap) -> bool {
        same_set(&f.source, &g.source)
            && same_set(&f.range, &g.range)
            && f.components == g.components
    }
    fn is_well_defined_object(&self, a: &CSet) -> bool {
        same_category(a.category(), &self.category)
    }
    fn is_well_defined_morphism(&self, f: &NaturalMap) -> bool {
        self.is_well_defined_object(&f.source)
            && self.is_well_defined_object(&f.range)
            && f.source.is_natural(&f.range, &f.components)
    }
}

impl FiniteHomSets for Copresheaves {
    /// The natural transformations, by the search of
    /// `Copresheaf::homomorphisms`.
    fn morphisms(&self, a: &CSet, b: &CSet, limit: usize) -> Result<Vec<NaturalMap>> {
        self.check(a)?;
        self.check(b)?;
        let found = a.homomorphisms(b, limit).map_err(|e| match e {
            caylex_fincat::Error::LimitExceeded { limit, .. } => Error::LimitExceeded { limit },
            e => Error::FinCat(e),
        })?;
        Ok(found
            .into_iter()
            .map(|components| NaturalMap {
                source: Arc::clone(a),
                range: Arc::clone(b),
                components,
            })
            .collect())
    }
}

impl HasTerminalObject for Copresheaves {
    fn terminal_object(&self) -> Result<CSet> {
        Ok(Arc::new(Copresheaf::terminal(Arc::clone(&self.category))))
    }
    fn universal_morphism_into_terminal_object(&self, t: &CSet, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        self.natural(a, t, |c| {
            FinSets.universal_morphism_into_terminal_object(&t.size(c), &a.size(c))
        })
    }
}

impl HasInitialObject for Copresheaves {
    fn initial_object(&self) -> Result<CSet> {
        self.build(vec![0; self.objects() as usize], |_| {
            Ok(FinMap::raw(0, 0, Vec::new()))
        })
    }
    fn universal_morphism_from_initial_object(&self, i: &CSet, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        self.natural(i, a, |c| {
            FinSets.universal_morphism_from_initial_object(&i.size(c), &a.size(c))
        })
    }
}

impl HasDirectProducts for Copresheaves {
    fn direct_product(&self, factors: &[CSet]) -> Result<ConeOf<Self>> {
        factors.iter().try_for_each(|x| self.check(x))?;
        let cones = (0..self.objects())
            .map(|c| FinSets.direct_product(&factors.iter().map(|x| x.size(c)).collect::<Vec<_>>()))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|p| p.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = cones[c]
                .legs
                .iter()
                .zip(factors)
                .map(|(p, x)| FinSets.pre_compose(p, &self.action(x, f)))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_into_direct_product(&cones[d], &cones[c].vertex, &tau)
        })?;
        let legs = self.legs(&vertex, factors, &cones, false)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &CSet,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        if tau.iter().any(|t| !same_set(&t.source, test)) {
            return Err(Error::NotACone);
        }
        self.natural(test, &product.vertex, |c| {
            FinSets.universal_morphism_into_direct_product(
                &self.at(product, c),
                &test.size(c),
                &Self::components_at(tau, c),
            )
        })
    }
}

impl HasCoproducts for Copresheaves {
    fn coproduct(&self, cofactors: &[CSet]) -> Result<ConeOf<Self>> {
        cofactors.iter().try_for_each(|x| self.check(x))?;
        let cones = (0..self.objects())
            .map(|c| FinSets.coproduct(&cofactors.iter().map(|x| x.size(c)).collect::<Vec<_>>()))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|p| p.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = cofactors
                .iter()
                .zip(&cones[d].legs)
                .map(|(x, i)| FinSets.pre_compose(&self.action(x, f), i))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_from_coproduct(&cones[c], &cones[d].vertex, &tau)
        })?;
        let legs = self.legs(&vertex, cofactors, &cones, true)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &CSet,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        if tau.iter().any(|t| !same_set(&t.range, test)) {
            return Err(Error::NotACone);
        }
        self.natural(&coproduct.vertex, test, |c| {
            FinSets.universal_morphism_from_coproduct(
                &self.at(coproduct, c),
                &test.size(c),
                &Self::components_at(tau, c),
            )
        })
    }
}

/// The common source and range of a non-empty parallel family.
fn parallel(morphisms: &[NaturalMap]) -> Result<(CSet, CSet)> {
    let first = morphisms.first().ok_or(Error::NotParallel)?;
    if morphisms
        .iter()
        .any(|f| !same_set(&f.source, &first.source) || !same_set(&f.range, &first.range))
    {
        return Err(Error::NotParallel);
    }
    Ok((Arc::clone(&first.source), Arc::clone(&first.range)))
}

impl HasEqualizers for Copresheaves {
    fn equalizer(&self, morphisms: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let (x, _) = parallel(morphisms)?;
        let cones = (0..self.objects())
            .map(|c| FinSets.equalizer(&Self::components_at(morphisms, c)))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|e| e.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = FinSets.pre_compose(&cones[c].legs[0], &self.action(&x, f))?;
            FinSets.universal_morphism_into_equalizer(
                &Self::components_at(morphisms, d as u32),
                &cones[d],
                &tau,
            )
        })?;
        let legs = self.legs(&vertex, &[x], &cones, false)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[NaturalMap],
        equalizer: &ConeOf<Self>,
        tau: &NaturalMap,
    ) -> Result<NaturalMap> {
        parallel(morphisms)?;
        self.natural(&tau.source, &equalizer.vertex, |c| {
            FinSets.universal_morphism_into_equalizer(
                &Self::components_at(morphisms, c),
                &self.at(equalizer, c),
                &tau.component(c),
            )
        })
    }
}

impl HasCoequalizers for Copresheaves {
    fn coequalizer(&self, morphisms: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let (_, y) = parallel(morphisms)?;
        let cones = (0..self.objects())
            .map(|c| FinSets.coequalizer(&Self::components_at(morphisms, c)))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|q| q.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = FinSets.pre_compose(&self.action(&y, f), &cones[d].legs[0])?;
            FinSets.universal_morphism_from_coequalizer(
                &Self::components_at(morphisms, c as u32),
                &cones[c],
                &tau,
            )
        })?;
        let legs = self.legs(&vertex, &[y], &cones, true)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[NaturalMap],
        coequalizer: &ConeOf<Self>,
        tau: &NaturalMap,
    ) -> Result<NaturalMap> {
        parallel(morphisms)?;
        self.natural(&coequalizer.vertex, &tau.range, |c| {
            FinSets.universal_morphism_from_coequalizer(
                &Self::components_at(morphisms, c),
                &self.at(coequalizer, c),
                &tau.component(c),
            )
        })
    }
}

impl HasFiberProducts for Copresheaves {
    fn fiber_product(&self, diagram: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| !same_set(&f.range, &first.range)) {
            return Err(Error::NotADiagram);
        }
        let ends: Vec<CSet> = diagram.iter().map(|f| Arc::clone(&f.source)).collect();
        let cones = (0..self.objects())
            .map(|c| FinSets.fiber_product(&Self::components_at(diagram, c)))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|p| p.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = cones[c]
                .legs
                .iter()
                .zip(&ends)
                .map(|(p, x)| FinSets.pre_compose(p, &self.action(x, f)))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_into_fiber_product(
                &Self::components_at(diagram, d as u32),
                &cones[d],
                &tau,
            )
        })?;
        let legs = self.legs(&vertex, &ends, &cones, false)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[NaturalMap],
        fiber_product: &ConeOf<Self>,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        let test = tau
            .first()
            .map(|t| Arc::clone(&t.source))
            .ok_or(Error::NotACone)?;
        if tau.iter().any(|t| !same_set(&t.source, &test)) {
            return Err(Error::NotACone);
        }
        self.natural(&test, &fiber_product.vertex, |c| {
            FinSets.universal_morphism_into_fiber_product(
                &Self::components_at(diagram, c),
                &self.at(fiber_product, c),
                &Self::components_at(tau, c),
            )
        })
    }
}

impl HasPushouts for Copresheaves {
    fn pushout(&self, diagram: &[NaturalMap]) -> Result<ConeOf<Self>> {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram.iter().any(|f| !same_set(&f.source, &first.source)) {
            return Err(Error::NotADiagram);
        }
        let ends: Vec<CSet> = diagram.iter().map(|f| Arc::clone(&f.range)).collect();
        let cones = (0..self.objects())
            .map(|c| FinSets.pushout(&Self::components_at(diagram, c)))
            .collect::<Result<Vec<_>>>()?;
        let k = &self.category;
        let vertex = self.build(cones.iter().map(|p| p.vertex).collect(), |f| {
            let (c, d) = (k.dom(f) as usize, k.cod(f) as usize);
            let tau = ends
                .iter()
                .zip(&cones[d].legs)
                .map(|(y, i)| FinSets.pre_compose(&self.action(y, f), i))
                .collect::<Result<Vec<_>>>()?;
            FinSets.universal_morphism_from_pushout(
                &Self::components_at(diagram, c as u32),
                &cones[c],
                &tau,
            )
        })?;
        let legs = self.legs(&vertex, &ends, &cones, true)?;
        Ok(Cone { vertex, legs })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[NaturalMap],
        pushout: &ConeOf<Self>,
        tau: &[NaturalMap],
    ) -> Result<NaturalMap> {
        let test = tau
            .first()
            .map(|t| Arc::clone(&t.range))
            .ok_or(Error::NotACone)?;
        if tau.iter().any(|t| !same_set(&t.range, &test)) {
            return Err(Error::NotACone);
        }
        self.natural(&pushout.vertex, &test, |c| {
            FinSets.universal_morphism_from_pushout(
                &Self::components_at(diagram, c),
                &self.at(pushout, c),
                &Self::components_at(tau, c),
            )
        })
    }
}

/// Monomorphisms, epimorphisms and isomorphisms of `C`-sets are pointwise
/// (limits and colimits are, and `f` is mono iff its kernel pair has equal
/// projections, epi iff its cokernel pair has equal injections).
impl IsomorphismTests for Copresheaves {
    fn is_monomorphism(&self, f: &NaturalMap) -> Result<bool> {
        (0..self.objects()).try_fold(true, |ok, c| {
            Ok(ok && FinSets.is_monomorphism(&f.component(c))?)
        })
    }
    fn is_epimorphism(&self, f: &NaturalMap) -> Result<bool> {
        (0..self.objects()).try_fold(true, |ok, c| {
            Ok(ok && FinSets.is_epimorphism(&f.component(c))?)
        })
    }
    fn is_isomorphism(&self, f: &NaturalMap) -> Result<bool> {
        (0..self.objects()).try_fold(true, |ok, c| {
            Ok(ok && FinSets.is_isomorphism(&f.component(c))?)
        })
    }
    /// The pointwise inverse, natural since `f` is.
    fn inverse(&self, f: &NaturalMap) -> Result<NaturalMap> {
        self.natural(&f.range, &f.source, |c| FinSets.inverse(&f.component(c)))
    }
}
