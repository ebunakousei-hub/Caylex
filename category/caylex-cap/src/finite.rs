//! A finite category (a `caylex_fincat::ValidatedFinCat`) as a computable
//! category: objects and morphisms are their indices. Its limits are found
//! by search ([`crate::search`]) and its colimits by the same search in the
//! opposite category, so each construction returns the universal cone or
//! [`Error::DoesNotExist`].
use crate::category::{Category, FiniteHomSets, FiniteObjects, Opposite};
use crate::error::{Error, Result};
use crate::limits::{
    ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, HasFiberProducts,
    HasInitialObject, HasPushouts, HasTerminalObject,
};
use crate::search;
use caylex_fincat::ValidatedFinCat;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq)]
pub struct FiniteCategory {
    category: Arc<ValidatedFinCat>,
}

impl FiniteCategory {
    pub fn new(category: Arc<ValidatedFinCat>) -> Self {
        Self { category }
    }
    pub fn category(&self) -> &Arc<ValidatedFinCat> {
        &self.category
    }
    /// Hom-sets are never larger than the category, so searches use this
    /// bound.
    fn bound(&self) -> usize {
        self.category.morphism_count().max(1)
    }
    fn op(&self) -> Opposite<Self> {
        Opposite(self.clone())
    }
}

impl Category for FiniteCategory {
    type Object = u32;
    type Morphism = u32;
    fn source(&self, &f: &u32) -> u32 {
        self.category.dom(f)
    }
    fn range(&self, &f: &u32) -> u32 {
        self.category.cod(f)
    }
    fn identity_morphism(&self, &a: &u32) -> u32 {
        self.category.identity(a)
    }
    fn pre_compose(&self, &f: &u32, &g: &u32) -> Result<u32> {
        self.category.then(f, g).ok_or(Error::NotComposable)
    }
    fn is_equal_for_morphisms(&self, f: &u32, g: &u32) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, &a: &u32) -> bool {
        (a as usize) < self.category.object_count()
    }
    fn is_well_defined_morphism(&self, &f: &u32) -> bool {
        (f as usize) < self.category.morphism_count()
    }
}

impl FiniteHomSets for FiniteCategory {
    fn morphisms(&self, &a: &u32, &b: &u32, limit: usize) -> Result<Vec<u32>> {
        let c = &self.category;
        let out: Vec<u32> = c
            .leaving(a)
            .iter()
            .copied()
            .filter(|&f| c.cod(f) == b)
            .collect();
        if out.len() > limit {
            return Err(Error::LimitExceeded { limit });
        }
        Ok(out)
    }
}

impl FiniteObjects for FiniteCategory {
    fn objects(&self) -> Vec<u32> {
        (0..self.category.object_count() as u32).collect()
    }
}

impl HasTerminalObject for FiniteCategory {
    fn terminal_object(&self) -> Result<u32> {
        search::terminal_object(self, self.bound())
    }
    fn universal_morphism_into_terminal_object(&self, t: &u32, a: &u32) -> Result<u32> {
        search::into_terminal(self, t, a, self.bound())
    }
}
impl HasInitialObject for FiniteCategory {
    fn initial_object(&self) -> Result<u32> {
        search::terminal_object(&self.op(), self.bound()).map_err(|e| match e {
            Error::DoesNotExist(_) => Error::DoesNotExist("initial object"),
            e => e,
        })
    }
    fn universal_morphism_from_initial_object(&self, i: &u32, a: &u32) -> Result<u32> {
        search::into_terminal(&self.op(), i, a, self.bound())
    }
}
impl HasDirectProducts for FiniteCategory {
    fn direct_product(&self, factors: &[u32]) -> Result<ConeOf<Self>> {
        search::direct_product(self, factors, self.bound())
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &u32,
        tau: &[u32],
    ) -> Result<u32> {
        search::universal_morphism(self, product, test, tau, self.bound())
    }
}
impl HasCoproducts for FiniteCategory {
    fn coproduct(&self, cofactors: &[u32]) -> Result<ConeOf<Self>> {
        search::direct_product(&self.op(), cofactors, self.bound()).map_err(|e| match e {
            Error::DoesNotExist(_) => Error::DoesNotExist("coproduct"),
            e => e,
        })
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &u32,
        tau: &[u32],
    ) -> Result<u32> {
        search::universal_morphism(&self.op(), coproduct, test, tau, self.bound())
    }
}
impl HasEqualizers for FiniteCategory {
    fn equalizer(&self, morphisms: &[u32]) -> Result<ConeOf<Self>> {
        search::equalizer(self, morphisms, self.bound())
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[u32],
        equalizer: &ConeOf<Self>,
        tau: &u32,
    ) -> Result<u32> {
        search::into_equalizer(self, morphisms, equalizer, tau, self.bound())
    }
}
impl HasCoequalizers for FiniteCategory {
    fn coequalizer(&self, morphisms: &[u32]) -> Result<ConeOf<Self>> {
        search::equalizer(&self.op(), morphisms, self.bound()).map_err(|e| match e {
            Error::DoesNotExist(_) => Error::DoesNotExist("coequalizer"),
            e => e,
        })
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[u32],
        coequalizer: &ConeOf<Self>,
        tau: &u32,
    ) -> Result<u32> {
        search::into_equalizer(&self.op(), morphisms, coequalizer, tau, self.bound())
    }
}
impl HasFiberProducts for FiniteCategory {
    fn fiber_product(&self, diagram: &[u32]) -> Result<ConeOf<Self>> {
        search::fiber_product(self, diagram, self.bound())
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[u32],
        fiber_product: &ConeOf<Self>,
        tau: &[u32],
    ) -> Result<u32> {
        search::into_fiber_product(self, diagram, fiber_product, tau, self.bound())
    }
}
impl HasPushouts for FiniteCategory {
    fn pushout(&self, diagram: &[u32]) -> Result<ConeOf<Self>> {
        search::fiber_product(&self.op(), diagram, self.bound()).map_err(|e| match e {
            Error::DoesNotExist(_) => Error::DoesNotExist("pushout"),
            e => e,
        })
    }
    fn universal_morphism_from_pushout(
        &self,
        diagram: &[u32],
        pushout: &ConeOf<Self>,
        tau: &[u32],
    ) -> Result<u32> {
        search::into_fiber_product(&self.op(), diagram, pushout, tau, self.bound())
    }
}
