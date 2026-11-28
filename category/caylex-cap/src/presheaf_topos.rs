//! Exponentials of `C`-sets: [`Copresheaves`] is cartesian closed, and with
//! its subobject classifier (cosieves) a topos. CAP's toposes of presheaves
//! and the standard construction (Mac Lane and Moerdijk, *Sheaves in
//! Geometry and Logic*, I.6, from my knowledge of it), here for covariant
//! functors `C → FinSet`.
//!
//! **The construction.** Write `y(c) = C(c, −)` for the representable
//! (numbered as by `Copresheaf::representable`). By the Yoneda lemma an
//! element of `B^A(c)` must be a natural map `y(c) → B^A`, that is (by the
//! adjunction) a natural map `y(c) × A → B`; so
//!
//! - `B^A(c) = Nat(y(c) × A, B)`, listed by [`FiniteHomSets::morphisms`]
//!   (at most [`Copresheaves::hom_limit`] of them), numbered in that order;
//! - for `f: c → d`, `B^A(f)(φ) = (y(f) × id_A) ; φ`, where `y(f): y(d) →
//!   y(c)` is `g ↦ f ; g`;
//! - `ev_c(φ, x) = φ_c(id_c, x)`;
//! - for `h: X × A → B`, `(λh)_c(z)` is the natural map `(g: c → e, x) ↦
//!   h_e(X(g) z, x)`.
//!
//! Each of these is checked when it is built: `B^A` as a copresheaf
//! (functoriality), `ev` and `λh` as natural maps, and `λh` lands in the
//! listed `Nat(y(c) × A, B)` (an error otherwise). The tests check the
//! adjunction `Hom(X × A, B) ≅ Hom(X, B^A)` by definition
//! ([`crate::check::closed_monoidal_axioms`] on [`crate::CartesianMonoidal`]).
use crate::category::{Category, FiniteHomSets};
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::limits::{ConeOf, HasDirectProducts};
use crate::structure::CartesianClosed;
use caylex_fincat::Copresheaf;
use std::collections::HashMap;
use std::sync::Arc;

/// What [`CartesianClosed::exponential`] computes, kept for the evaluation
/// and the transposes.
struct Exponential {
    object: CSet,
    /// `Nat(y(c) × A, B)` at each `c`, in the order of the numbering.
    lists: Vec<Vec<NaturalMap>>,
    /// The position of each listed natural map, by its components.
    index: Vec<HashMap<Vec<Vec<u32>>, u32>>,
    /// `index_in_representable[c][g]`: the number of `g ∈ C(c, e)` in
    /// `y(c)(e)` (for `g` leaving `c`).
    index_in_representable: Vec<Vec<u32>>,
}

impl Copresheaves {
    /// The representable `y(c)` and the number of each morphism leaving
    /// `c` in it.
    fn representable(&self, c: u32) -> (CSet, Vec<u32>) {
        let category = self.category();
        let mut index = vec![u32::MAX; category.morphism_count()];
        let mut counts = vec![0u32; category.object_count()];
        for &g in category.leaving(c) {
            let e = category.cod(g) as usize;
            index[g as usize] = counts[e];
            counts[e] += 1;
        }
        (
            Arc::new(Copresheaf::representable(Arc::clone(category), c)),
            index,
        )
    }

    fn exponential_data(&self, a: &CSet, b: &CSet) -> Result<Exponential> {
        self.check(a)?;
        self.check(b)?;
        let category = Arc::clone(self.category());
        let objects = category.object_count();
        let mut products: Vec<ConeOf<Self>> = Vec::with_capacity(objects);
        let mut representables = Vec::with_capacity(objects);
        let mut index_in_representable = Vec::with_capacity(objects);
        let mut lists = Vec::with_capacity(objects);
        let mut index: Vec<HashMap<Vec<Vec<u32>>, u32>> = Vec::with_capacity(objects);
        for c in 0..objects as u32 {
            let (y, numbers) = self.representable(c);
            let product = self.direct_product(&[Arc::clone(&y), Arc::clone(a)])?;
            let list = self.morphisms(&product.vertex, b, self.hom_limit())?;
            index.push(
                list.iter()
                    .enumerate()
                    .map(|(i, phi)| (phi.components().to_vec(), i as u32))
                    .collect(),
            );
            lists.push(list);
            products.push(product);
            representables.push(y);
            index_in_representable.push(numbers);
        }
        // `B^A(f)` for the generators `f: c → d`.
        let generators = category.generating_set().to_vec();
        let mut generator_maps = Vec::with_capacity(generators.len());
        for &f in &generators {
            let (c, d) = (category.dom(f) as usize, category.cod(f) as usize);
            // `y(f): y(d) → y(c)`, `g ↦ f ; g`, at each object `e`.
            let components = (0..objects)
                .map(|e| {
                    category
                        .leaving(d as u32)
                        .iter()
                        .filter(|&&g| category.cod(g) as usize == e)
                        .map(|&g| {
                            // `f ; g` is defined, as `cod f = d = dom g`.
                            category
                                .then(f, g)
                                .map(|fg| index_in_representable[c][fg as usize])
                                .ok_or(Error::NotComposable)
                        })
                        .collect::<Result<Vec<_>>>()
                })
                .collect::<Result<Vec<_>>>()?;
            let yf = NaturalMap::new(
                Arc::clone(&representables[d]),
                Arc::clone(&representables[c]),
                components,
            )?;
            let shift = self.direct_product_on_morphisms(
                &products[d],
                &[yf, self.identity_morphism(a)],
                &products[c],
            )?;
            let images =
                lists[c]
                    .iter()
                    .map(|phi| {
                        let moved = self.pre_compose(&shift, phi)?;
                        index[d].get(moved.components()).copied().ok_or(
                            Error::UniversalPropertyFails("B^A(f) leaves the listed natural maps"),
                        )
                    })
                    .collect::<Result<Vec<_>>>()?;
            generator_maps.push(images);
        }
        let sizes = lists.iter().map(Vec::len).collect();
        let object = Arc::new(Copresheaf::extend(
            category,
            sizes,
            &generators,
            generator_maps,
        )?);
        Ok(Exponential {
            object,
            lists,
            index,
            index_in_representable,
        })
    }
}

/// `B^A(c) = Nat(y(c) × A, B)` (see the module documentation).
impl CartesianClosed for Copresheaves {
    fn exponential(&self, a: &CSet, b: &CSet) -> Result<CSet> {
        Ok(self.exponential_data(a, b)?.object)
    }
    /// `ev_c(φ, x) = φ_c(id_c, x)`, its source the product of `[B^A, A]`.
    fn evaluation(&self, a: &CSet, b: &CSet) -> Result<NaturalMap> {
        let data = self.exponential_data(a, b)?;
        let category = self.category();
        let product = self.direct_product(&[Arc::clone(&data.object), Arc::clone(a)])?;
        let components = (0..category.object_count())
            .map(|c| {
                let size = a.size(c as u32);
                let id = data.index_in_representable[c][category.identity(c as u32) as usize];
                data.lists[c]
                    .iter()
                    .flat_map(|phi| {
                        (0..size).map(move |x| phi.components()[c][id as usize * size + x])
                    })
                    .collect()
            })
            .collect();
        NaturalMap::new(product.vertex, Arc::clone(b), components)
    }
    /// `(λh)_c(z) = ((g, x) ↦ h_e(X(g) z, x))`, looked up among the listed
    /// natural maps.
    fn cartesian_lambda(
        &self,
        product: &ConeOf<Self>,
        b: &CSet,
        f: &NaturalMap,
    ) -> Result<NaturalMap> {
        let [x, a] = match product.legs.as_slice() {
            [p, q] => [Arc::clone(p.range()), Arc::clone(q.range())],
            legs => {
                return Err(Error::WrongLength {
                    what: "legs of a binary product",
                    expected: 2,
                    actual: legs.len(),
                });
            }
        };
        if *f.source() != product.vertex || f.range() != b {
            return Err(Error::NotADiagram);
        }
        let data = self.exponential_data(&a, b)?;
        let category = self.category();
        let objects = category.object_count();
        let components = (0..objects as u32)
            .map(|c| {
                (0..x.size(c) as u32)
                    .map(|z| {
                        let psi: Vec<Vec<u32>> = (0..objects as u32)
                            .map(|e| {
                                let size = a.size(e);
                                category
                                    .leaving(c)
                                    .iter()
                                    .filter(|&&g| category.cod(g) == e)
                                    .flat_map(|&g| {
                                        let moved = x.map(g)[z as usize] as usize;
                                        (0..size).map(move |w| {
                                            f.components()[e as usize][moved * size + w]
                                        })
                                    })
                                    .collect()
                            })
                            .collect();
                        data.index[c as usize].get(&psi).copied().ok_or(
                            Error::UniversalPropertyFails(
                                "a transpose is not among the listed natural maps",
                            ),
                        )
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(x, data.object, components)
    }
}
