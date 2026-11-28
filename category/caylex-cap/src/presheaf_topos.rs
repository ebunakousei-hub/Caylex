//! Exponentials of `C`-sets: [`Copresheaves`] is cartesian closed, and with
//! its subobject classifier (cosieves) a topos. CAP's toposes of presheaves
//! and the standard construction (Mac Lane and Moerdijk, *Sheaves in
//! Geometry and Logic*, I.6, from my knowledge of it), here for covariant
//! functors `C → FinSet`.
//!
//! **The construction.** Write `y(c) = C(c, −)` for the representable
//! (numbered as by `Copresheaf::representable`). By the Yoneda lemma an
//! element of `B^A(c)` should be a natural map `y(c) → B^A`, that is (by
//! the adjunction) a natural map `y(c) × A → B`. This motivates the
//! definitions; the proof that they give an exponential follows.
//!
//! - `B^A(c) = Nat(y(c) × A, B)`, listed by [`FiniteHomSets::morphisms`]
//!   (at most [`Copresheaves::hom_limit`] of them), numbered in that order;
//! - for `f: c → d`, `B^A(f)(φ) = (y(f) × id_A) ; φ`, where `y(f): y(d) →
//!   y(c)` is `g ↦ f ; g`;
//! - `ev_c(φ, x) = φ_c(id_c, x)`;
//! - for `h: X × A → B`, `(λh)_c(z)` is the natural map `(g: c → e, x) ↦
//!   h_e(X(g) z, x)`.
//!
//! **Proof** (in diagrammatic order, `X(f ; g) = X(g) ∘ X(f)`).
//!
//! - *`B^A` is a functor.* `y(f ; f') = y(f') ; y(f)`, as `g ↦ f ; f' ; g`
//!   is `y(f')` followed by `y(f)`. So `B^A(f ; f')(φ) = (y(f') × id) ;
//!   (y(f) × id) ; φ = B^A(f')(B^A(f)(φ))`, and `B^A(id) = id`.
//! - *`ev` is natural.* For `f: c → d`, `ev_d(B^A(f) φ, A(f) x) = φ_d(f ;
//!   id_d, A(f) x)`, and `B(f)(φ_c(id_c, x)) = φ_d((y(c) × A)(f)(id_c, x)) =
//!   φ_d(id_c ; f, A(f) x)`, by the naturality of `φ`.
//! - *`(λh)_c(z)` is natural.* For `f': e → e'`, the element `(g ; f',
//!   A(f') x)` goes to `h_{e'}(X(g ; f') z, A(f') x) = h_{e'}((X × A)(f')(X(g)
//!   z, x)) = B(f')(h_e(X(g) z, x))`.
//! - *`λh` is natural.* For `f: c → d`, `B^A(f)((λh)_c z)` sends `(g': d →
//!   e, x)` to `(λh)_c(z)(f ; g', x) = h_e(X(f ; g') z, x) = h_e(X(g')(X(f) z),
//!   x) = (λh)_d(X(f) z)(g', x)`.
//! - *`(λh × id) ; ev = h`:* `(λh)_c(z)_c(id_c, x) = h_c(z, x)`.
//! - *`λ((k × id) ; ev) = k` for `k: X → B^A`:* the transpose sends `(g: c
//!   → e, x)` to `k_e(X(g) z)_e(id_e, x) = (B^A(g)(k_c z))_e(id_e, x) =
//!   k_c(z)_e(g ; id_e, x) = k_c(z)_e(g, x)`, by the naturality of `k`.
//!
//! So `λ` and `k ↦ (k × id) ; ev` are inverse bijections `Hom(X × A, B) ≅
//! Hom(X, B^A)`, and `(B^A, ev)` is an exponential. Each of these is also
//! checked when it is built: `B^A` as a copresheaf (functoriality), `ev`
//! and `λh` as natural maps, and `B^A(f)(φ)` and `λh` land in the listed
//! `Nat(y(−) × A, B)` (an error otherwise, which the proof excludes). The
//! tests check the adjunction by definition
//! ([`crate::check::closed_monoidal_axioms`] on [`crate::CartesianMonoidal`]).
//!
//! **Products.** `ev` and the products `y(c) × A` inside the construction
//! use the numbering of [`crate::HasDirectProducts::direct_product`] (`(p,
//! x) ↦ p · |A(e)| + x` at `e`). The product cone given to
//! [`CartesianClosed::cartesian_lambda`] may be any product of `[X, A]`: its
//! elements are paired with `X × A` by its legs, and a cone whose legs do
//! not pair its vertex bijectively with `X × A` is
//! [`Error::NotWellDefined`].
//!
//! **Cost and cache.** The listing of `Nat(y(c) × A, B)` at every object is
//! the cost of all three operations, and the adjunction's checks call them
//! once per morphism. So a [`Copresheaves`] keeps the last
//! [`CACHE_SIZE`] exponentials it computed (shared by its clones, dropped
//! by [`Copresheaves::with_limit`]): `B^A`, the lists and their order for
//! the lookups. A hit returns the same values (the computation is
//! deterministic) without listing again. The lists are looked up by binary
//! search in an order sorted once, instead of a hash map of the natural
//! maps.
use crate::category::{Category, FiniteHomSets};
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::limits::{ConeOf, HasDirectProducts};
use crate::structure::CartesianClosed;
use caylex_fincat::Copresheaf;
use std::fmt;
use std::sync::{Arc, Mutex};

/// How many exponentials a [`Copresheaves`] keeps.
pub(crate) const CACHE_SIZE: usize = 8;

fn same_set(a: &CSet, b: &CSet) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// What [`CartesianClosed::exponential`] computes for `B^A`, kept for the
/// evaluation and the transposes.
pub(crate) struct Exponential {
    a: CSet,
    b: CSet,
    object: CSet,
    /// `Nat(y(c) × A, B)` at each `c`, in the order of the numbering, each
    /// natural map as its components one after another (`width[c]` values).
    lists: Vec<Vec<u32>>,
    width: Vec<usize>,
    /// Where each component starts in those (`starts[c][e]`).
    starts: Vec<Vec<usize>>,
    /// The numbers `0..|B^A(c)|`, sorted by their natural maps.
    sorted: Vec<Vec<u32>>,
    /// `index_in_representable[c][g]`: the number of `g ∈ C(c, e)` in
    /// `y(c)(e)` (for `g` leaving `c`).
    index_in_representable: Vec<Vec<u32>>,
}

impl Exponential {
    /// The natural map numbered `i` in `B^A(c)`.
    fn row(&self, c: usize, i: u32) -> &[u32] {
        let w = self.width[c];
        &self.lists[c][i as usize * w..(i as usize + 1) * w]
    }
    /// The number of the natural map `phi` (its components one after
    /// another) in `B^A(c)`, if listed.
    fn find(&self, c: usize, phi: &[u32]) -> Option<u32> {
        self.sorted[c]
            .binary_search_by(|&i| self.row(c, i).cmp(phi))
            .ok()
            .map(|k| self.sorted[c][k])
    }
}

/// The exponentials a [`Copresheaves`] computed last, most recent last
/// (see the module documentation).
#[derive(Clone, Default)]
pub(crate) struct ExponentialCache(Arc<Mutex<Vec<Arc<Exponential>>>>);

impl fmt::Debug for ExponentialCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ExponentialCache")
    }
}

impl ExponentialCache {
    /// The cached `B^A`, if any (made the most recent). A poisoned lock
    /// counts as a miss.
    fn get(&self, a: &CSet, b: &CSet) -> Option<Arc<Exponential>> {
        let mut entries = self.0.lock().ok()?;
        let at = entries
            .iter()
            .position(|e| same_set(&e.a, a) && same_set(&e.b, b))?;
        let entry = entries.remove(at);
        entries.push(Arc::clone(&entry));
        Some(entry)
    }
    fn insert(&self, entry: Arc<Exponential>) {
        if let Ok(mut entries) = self.0.lock() {
            if entries.len() == CACHE_SIZE {
                entries.remove(0);
            }
            entries.push(entry);
        }
    }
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

    /// `B^A` with its lists, from the cache or computed (and cached).
    fn exponential_data(&self, a: &CSet, b: &CSet) -> Result<Arc<Exponential>> {
        self.check(a)?;
        self.check(b)?;
        if let Some(hit) = self.exponentials().get(a, b) {
            return Ok(hit);
        }
        let data = Arc::new(self.compute_exponential(a, b)?);
        self.exponentials().insert(Arc::clone(&data));
        Ok(data)
    }

    fn compute_exponential(&self, a: &CSet, b: &CSet) -> Result<Exponential> {
        let category = Arc::clone(self.category());
        let objects = category.object_count();
        let mut products: Vec<ConeOf<Self>> = Vec::with_capacity(objects);
        let mut representables = Vec::with_capacity(objects);
        let mut index_in_representable = Vec::with_capacity(objects);
        let mut lists = Vec::with_capacity(objects);
        let mut width = Vec::with_capacity(objects);
        let mut starts = Vec::with_capacity(objects);
        let mut sorted = Vec::with_capacity(objects);
        for c in 0..objects as u32 {
            let (y, numbers) = self.representable(c);
            let product = self.direct_product(&[Arc::clone(&y), Arc::clone(a)])?;
            let listed = self.morphisms(&product.vertex, b, self.hom_limit())?;
            let w: usize = product.vertex.sizes().iter().sum();
            starts.push(component_starts(&product.vertex));
            let mut list = Vec::with_capacity(listed.len() * w);
            for phi in &listed {
                for component in phi.components() {
                    list.extend_from_slice(component);
                }
            }
            let mut order: Vec<u32> = (0..listed.len() as u32).collect();
            let row = |i: u32| &list[i as usize * w..(i as usize + 1) * w];
            // Distinct natural maps have distinct rows.
            order.sort_unstable_by(|&i, &j| row(i).cmp(row(j)));
            sorted.push(order);
            lists.push(list);
            width.push(w);
            products.push(product);
            representables.push(y);
            index_in_representable.push(numbers);
        }
        let mut data = Exponential {
            a: Arc::clone(a),
            b: Arc::clone(b),
            object: Arc::clone(b),
            lists,
            width,
            starts,
            sorted,
            index_in_representable,
        };
        // `B^A(f)` for the generators `f: c → d`.
        let generators = category.generating_set().to_vec();
        let mut generator_maps = Vec::with_capacity(generators.len());
        let mut moved = Vec::new();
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
                                .map(|fg| data.index_in_representable[c][fg as usize])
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
            // `(y(f) × id) ; φ` for each listed `φ`, its components one
            // after another: `φ_e` read at the images of `shift_e`.
            let starts = &data.starts[c];
            let images = (0..data.sorted[c].len() as u32)
                .map(|i| {
                    let phi = data.row(c, i);
                    moved.clear();
                    for (e, component) in shift.components().iter().enumerate() {
                        moved.extend(component.iter().map(|&t| phi[starts[e] + t as usize]));
                    }
                    data.find(d, &moved).ok_or(Error::UniversalPropertyFails(
                        "B^A(f) leaves the listed natural maps",
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            generator_maps.push(images);
        }
        let sizes = data.sorted.iter().map(Vec::len).collect();
        data.object = Arc::new(Copresheaf::extend(
            category,
            sizes,
            &generators,
            generator_maps,
        )?);
        Ok(data)
    }
}

/// Where each component starts when the components of a natural map out of
/// `x` are put one after another.
fn component_starts(x: &CSet) -> Vec<usize> {
    let mut starts = Vec::with_capacity(x.sizes().len());
    let mut total = 0;
    for &size in x.sizes() {
        starts.push(total);
        total += size;
    }
    starts
}

/// `B^A(c) = Nat(y(c) × A, B)` (see the module documentation).
impl CartesianClosed for Copresheaves {
    fn exponential(&self, a: &CSet, b: &CSet) -> Result<CSet> {
        Ok(Arc::clone(&self.exponential_data(a, b)?.object))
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
                // `(id_c, x)` is `id · |A(c)| + x` in `(y(c) × A)(c)`.
                let start = data.starts[c][c];
                (0..data.sorted[c].len() as u32)
                    .flat_map(|i| {
                        let phi = data.row(c, i);
                        (0..size).map(move |x| phi[start + id as usize * size + x])
                    })
                    .collect()
            })
            .collect();
        NaturalMap::new(product.vertex, Arc::clone(b), components)
    }
    /// `(λh)_c(z) = ((g, x) ↦ h_e(X(g) z, x))`, looked up among the listed
    /// natural maps; the pairs `(X(g) z, x)` are found in `product` by its
    /// legs.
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
        let pairs = pairing(product, &x, &a)?;
        let mut psi = Vec::new();
        let components = (0..objects as u32)
            .map(|c| {
                (0..x.size(c) as u32)
                    .map(|z| {
                        psi.clear();
                        for e in 0..objects as u32 {
                            let size = a.size(e);
                            let (pairs, h) = (&pairs[e as usize], &f.components()[e as usize]);
                            for &g in category.leaving(c) {
                                if category.cod(g) == e {
                                    let moved = x.map(g)[z as usize] as usize;
                                    let row = &pairs[moved * size..(moved + 1) * size];
                                    psi.extend(row.iter().map(|&t| h[t as usize]));
                                }
                            }
                        }
                        data.find(c as usize, &psi)
                            .ok_or(Error::UniversalPropertyFails(
                                "a transpose is not among the listed natural maps",
                            ))
                    })
                    .collect::<Result<Vec<_>>>()
            })
            .collect::<Result<Vec<_>>>()?;
        NaturalMap::new(x, Arc::clone(&data.object), components)
    }
}

/// For a cone `product` with legs to `x` and `a`, the element of its
/// vertex over each pair: `pairs[e][p · |A(e)| + w]` lies over `(p, w)`.
/// [`Error::NotWellDefined`] unless the legs pair the vertex bijectively
/// with `X(e) × A(e)` at every `e` (as a product's legs do).
fn pairing(product: &ConeOf<Copresheaves>, x: &CSet, a: &CSet) -> Result<Vec<Vec<u32>>> {
    let not_a_product = Error::NotWellDefined("product cone");
    let (p, q) = (&product.legs[0], &product.legs[1]);
    if !same_set(p.source(), &product.vertex) || !same_set(q.source(), &product.vertex) {
        return Err(not_a_product);
    }
    (0..x.sizes().len())
        .map(|e| {
            let (m, n) = (x.sizes()[e], a.sizes()[e]);
            let size = product.vertex.sizes()[e];
            if m.checked_mul(n) != Some(size) {
                return Err(not_a_product.clone());
            }
            let mut pairs = vec![u32::MAX; size];
            for (t, (&i, &j)) in p.components()[e].iter().zip(&q.components()[e]).enumerate() {
                let slot = &mut pairs[i as usize * n + j as usize];
                if *slot != u32::MAX {
                    return Err(not_a_product.clone());
                }
                *slot = t as u32;
            }
            // Injective between sets of the same size: every slot is filled.
            Ok(pairs)
        })
        .collect()
}
