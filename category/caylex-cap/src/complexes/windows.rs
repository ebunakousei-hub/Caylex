//! Moving complexes between windows, truncations, and the mapping cone.
//!
//! **Windows.** A complex of a window is a complex over all of `Z` that is
//! zero outside it. [`ChainComplexes::pad`] puts it in a wider window (zero
//! objects and zero maps added), a fully faithful functor whose image is
//! the complexes zero outside the narrower window; [`ChainComplexes::restrict`]
//! is the inverse on that image, and refuses a complex with a nonzero object
//! outside ([`Error::NotWellDefined`]; "zero" is tested as `id = 0`, so an
//! object isomorphic to the zero object counts). Padding keeps the homology
//! (a zero object has zero homology, and the homology at a degree depends
//! on the degrees next to it only, which padding leaves as they were, up to
//! zero maps from and to zero objects).
//!
//! **Shifts** (Weibel's convention, from my knowledge of it): `X[n]_k =
//! X_{k+n}` with `d^{X[n]}_k = (−1)^n d_{k+n}`, and `f[n]_k = f_{k+n}`. The
//! window moves to `[lowest − n, …)`; a shift that would take a degree past
//! `i64` is [`Error::OutOfRange`]. The signs square to `1`, so `X[n]` is a
//! complex, and they cancel in the equation of a chain map. `H_k(X[n]) ≅
//! H_{k+n}(X)` by the isomorphism the identity of `X_{k+n}` induces: a sign
//! changes neither the kernel nor the image as a subobject. The computed
//! objects are equal when kernels and cokernels depend only on the
//! subobject (as the bases from the reduced row echelon form of
//! [`crate::MatrixCategory`] do, and so those computed from them in each
//! degree or at each object); with other choices they are only isomorphic.
//!
//! **Truncations** (in the same window), for any degree `n` of `i64`
//! (compared with the degrees of the window in `i128`; below the window a
//! truncation keeps all of `X` or none of it, and so above):
//!
//! - *brutal*, `σ_{≤n} X` (the degrees `≤ n` kept, the others zero) with
//!   the inclusion `σ_{≤n} X → X`, and `σ_{≥n} X` with the projection `X →
//!   σ_{≥n} X`. The inclusion commutes with the differentials as `d`
//!   lowers the degree (the one square with a zero corner goes from
//!   `(σ_{≤n} X)_{n+1} = 0` to `X_n`), and so does the projection (its
//!   square at `n` ends at `(σ_{≥n} X)_{n−1} = 0`); `0 → σ_{≤n} X → X →
//!   σ_{≥n+1} X → 0` is split exact in each degree;
//! - *good*, `τ_{≥n} X = … → X_{n+1} –b→ Z_n → 0` with the inclusion `τ_{≥n}
//!   X → X` (`ι: Z_n → X_n` at `n`): `b ; ι = d_{n+1}` and `ι ; d_n = 0`, so
//!   it is a chain map. It induces isomorphisms on `H_k` for `k ≥ n`: above
//!   `n + 1` the complexes agree; at `n + 1` the differential out is `b`
//!   instead of `d_{n+1}`, with the same kernel as `ι` is monic; at `n` both
//!   are `Z_n / im d_{n+1}` (the cycles of `τ_{≥n} X` at `n` are all of
//!   `Z_n`). And `H_k(τ_{≥n} X) = 0` below `n`. Dually `τ_{≤n} X = 0 → Q_n
//!   –d'→ X_{n−1} → …` with `Q_n = X_n / im d_{n+1}` and the projection `X →
//!   τ_{≤n} X` (`q` at `n`, `d'` the colift of `d_n`, `q ; d' = d_n`),
//!   inducing isomorphisms on `H_k` for `k ≤ n`: at `n − 1`, `im d' = im d_n`
//!   as `q` is epic; at `n`, `ker d' = q(ker d_n) ≅ ker d_n / im d_{n+1}`.
//!
//! **The mapping cone** of `f: X → Y` (in the window widened by one degree
//! above, so [`Error::OutOfRange`] when the window ends at `i64::MAX`):
//! `Cone(f)_k = X_{k−1} ⊕ Y_k`, with the differential
//! `(x, y) ↦ (−d x, f x + d y)`, as a matrix from summands to summands
//! `[[−d, f], [0, d]]`. It squares to `(x, y) ↦ (d d x, −f d x + d f x +
//! d d y) = 0`, as `f` is a chain map. (Weibel's cone, from my knowledge of
//! it, has `−f` for `f`; the two are isomorphic by `(x, y) ↦ (−x, y)`.) The
//! triangle `Y –i→ Cone(f) –p→ X[−1]` has `i(y) = (0, y)` and `p(x, y) =
//! x`; both commute with the differentials (`X[−1]` has differential `−d`),
//! and `0 → Y → Cone(f) → X[−1] → 0` is split exact in each degree. Its
//! connecting morphism `δ_k: H_k(X[−1]) → H_{k−1}(Y)` is `H_{k−1}(f)`
//! through the canonical isomorphism `φ: H_k(X[−1]) → H_{k−1}(X)` induced
//! by the identity of `X_{k−1}` (see the shifts): `δ_k = φ ; H_{k−1}(f)`,
//! as a cycle `x` lifts to `(x, 0)`, whose differential `(0, f x)` is `i(f
//! x)`. When kernels and cokernels depend only on the subobject (the
//! matrices, see the shifts), `φ` is the identity and `δ_k = H_{k−1}(f)` as
//! morphisms; otherwise they need not be equal (`tests/complexes_review.rs`
//! has a category of matrices with other kernel bases where they differ).
//! `f` is a homotopy equivalence if and only if its cone is contractible
//! ([`super::homotopy`]).
use super::{ChainComplex, ChainComplexes, ChainMap};
use crate::additive::{HasCokernels, HasDirectSums, HasKernels, HasZeroObject, PreAdditive};
use crate::category::Category;
use crate::error::{Error, Result};
use crate::functor::Functor;
use crate::limits::single_leg;
use std::sync::Arc;

/// The mapping cone of a chain map and its triangle (see the module
/// documentation), all in the window widened by one degree above.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct MappingCone<C: Category> {
    /// The complexes of the widened window.
    pub complexes: ChainComplexes<C>,
    /// `Cone(f)`.
    pub cone: ChainComplex<C>,
    /// `Y`, padded.
    pub range: ChainComplex<C>,
    /// `X[−1]`.
    pub shifted_source: ChainComplex<C>,
    /// `i: Y → Cone(f)`.
    pub inclusion: ChainMap<C>,
    /// `p: Cone(f) → X[−1]`.
    pub projection: ChainMap<C>,
}

impl<C: PreAdditive + HasZeroObject + Clone + PartialEq> ChainComplexes<C> {
    /// The complexes of the window `[lowest − below, lowest + length +
    /// above)` over the same category ([`Error::OutOfRange`] if a degree
    /// leaves `i64`).
    pub fn widened(&self, below: usize, above: usize) -> Result<Self> {
        let past = Error::OutOfRange {
            what: "widened window (a degree is past i64)",
            index: below.max(above),
        };
        let lowest = i64::try_from(below)
            .ok()
            .and_then(|b| self.lowest.checked_sub(b))
            .ok_or(past.clone())?;
        let length = self
            .length
            .checked_add(below)
            .and_then(|l| l.checked_add(above))
            .ok_or(past.clone())?;
        self.with_window(lowest, length).map_err(|_| past)
    }
    /// The complexes of the window of `X[n]`, `[lowest − n, lowest − n +
    /// length)` ([`Error::OutOfRange`] if a degree leaves `i64`).
    pub fn shifted(&self, n: i64) -> Result<Self> {
        let lowest = self.lowest.checked_sub(n).ok_or(Error::OutOfRange {
            what: "shifted window (a degree is past i64)",
            index: n.unsigned_abs() as usize,
        })?;
        self.with_window(lowest, self.length)
    }
    /// The window `[lowest, lowest + length)` over the same category (the
    /// complexes of both share it, as [`ChainComplexes::new`] checks).
    fn with_window(&self, lowest: i64, length: usize) -> Result<Self> {
        super::check_window(lowest, length)?;
        Ok(Self {
            category: Arc::clone(&self.category),
            lowest,
            length,
        })
    }
    /// Where this window starts inside `wide`, or
    /// [`Error::CategoryMismatch`] unless `wide` contains it (same category).
    fn offset_in(&self, wide: &Self) -> Result<usize> {
        let start = i128::from(self.lowest) - i128::from(wide.lowest);
        let end = start + self.length as i128;
        if !crate::category::same(&self.category, &wide.category)
            || start < 0
            || end > wide.length as i128
        {
            return Err(Error::CategoryMismatch);
        }
        Ok(start as usize)
    }
    /// `x` in the wider window `wide` (which must contain this one), zero
    /// outside ([`Error::CategoryMismatch`] otherwise).
    pub fn pad(&self, x: &ChainComplex<C>, wide: &Self) -> Result<ChainComplex<C>> {
        self.admit(x)?;
        let at = self.offset_in(wide)?;
        let c = &*self.category;
        let z = c.zero_object()?;
        let object = |k: usize| -> C::Object {
            if (at..at + self.length).contains(&k) {
                x.objects[k - at].clone()
            } else {
                z.clone()
            }
        };
        let objects: Vec<C::Object> = (0..wide.length).map(object).collect();
        let differentials = (0..wide.length - 1)
            .map(|k| {
                // `objects[k + 1] → objects[k]`: a differential of `x` when
                // both degrees are inside, else a map from or to zero.
                if k >= at && k + 1 < at + self.length {
                    Ok(x.differentials[k - at].clone())
                } else {
                    c.zero_morphism(&objects[k + 1], &objects[k])
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex: the squares `d ; d` are those of `x`, or contain a zero
        // map.
        wide.proven_complex(objects, differentials)
    }
    /// `f` in the wider window `wide`, zero outside.
    pub fn pad_map(&self, f: &ChainMap<C>, wide: &Self) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        let at = self.offset_in(wide)?;
        let (source, range) = (self.pad(&f.source, wide)?, self.pad(&f.range, wide)?);
        let c = &*self.category;
        let components = (0..wide.length)
            .map(|k| {
                if (at..at + self.length).contains(&k) {
                    Ok(f.components[k - at].clone())
                } else {
                    c.zero_morphism(&source.objects[k], &range.objects[k])
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A chain map: inside, the squares of `f`; at the edges, maps from or
        // to zero objects.
        wide.proven_map(source, range, components)
    }
    /// The complex `x` of the wider window `wide` in this window, when it is
    /// zero outside it ([`Error::NotWellDefined`] for a nonzero object
    /// outside, [`Error::CategoryMismatch`] unless `wide` contains this
    /// window and `x` belongs to it).
    pub fn restrict(&self, x: &ChainComplex<C>, wide: &Self) -> Result<ChainComplex<C>> {
        wide.admit(x)?;
        let at = self.offset_in(wide)?;
        let c = &*self.category;
        for (k, a) in x.objects.iter().enumerate() {
            if !(at..at + self.length).contains(&k)
                && !c.is_zero_for_morphisms(&c.identity_morphism(a))?
            {
                return Err(Error::NotWellDefined(
                    "restriction of a complex with a nonzero object outside the window",
                ));
            }
        }
        let objects = x.objects[at..at + self.length].to_vec();
        let differentials = x.differentials[at..at + self.length - 1].to_vec();
        // A part of a complex is a complex.
        self.proven_complex(objects, differentials)
    }
    /// The chain map `f` of the wider window `wide` in this window, when its
    /// source and range are zero outside it.
    pub fn restrict_map(&self, f: &ChainMap<C>, wide: &Self) -> Result<ChainMap<C>> {
        let (source, range) = (
            self.restrict(&f.source, wide)?,
            self.restrict(&f.range, wide)?,
        );
        let at = self.offset_in(wide)?;
        let components = f.components[at..at + self.length].to_vec();
        self.proven_map(source, range, components)
    }
    /// `x[n]` (see the module documentation), a complex of
    /// [`Self::shifted`]`(n)`.
    pub fn shift(&self, x: &ChainComplex<C>, n: i64) -> Result<ChainComplex<C>> {
        self.admit(x)?;
        let target = self.shifted(n)?;
        let c = &*self.category;
        let differentials = if n % 2 == 0 {
            x.differentials.clone()
        } else {
            x.differentials
                .iter()
                .map(|d| c.additive_inverse_for_morphisms(d))
                .collect::<Result<Vec<_>>>()?
        };
        // `(±d) ; (±d) = d ; d = 0`.
        target.proven_complex(x.objects.clone(), differentials)
    }
    /// `f[n]`, the same components between the shifted complexes.
    pub fn shift_map(&self, f: &ChainMap<C>, n: i64) -> Result<ChainMap<C>> {
        self.admit_map(f)?;
        let target = self.shifted(n)?;
        let (source, range) = (self.shift(&f.source, n)?, self.shift(&f.range, n)?);
        // The same sign on both sides of each square.
        target.proven_map(source, range, f.components.clone())
    }
    /// The shift functor `X ↦ X[n]` into [`Self::shifted`]`(n)`.
    pub fn shift_functor(&self, n: i64) -> Result<Shift<C>> {
        Ok(Shift {
            range: self.shifted(n)?,
            source: self.clone(),
            n,
        })
    }
    /// The degree of window position `k`.
    fn degree_at(&self, k: usize) -> i128 {
        i128::from(self.lowest) + k as i128
    }
    /// The brutal truncation `σ_{≤n} x` and its inclusion into `x`.
    pub fn brutal_truncation_below(
        &self,
        x: &ChainComplex<C>,
        n: i64,
    ) -> Result<(ChainComplex<C>, ChainMap<C>)> {
        self.brutal(x, |degree| degree <= i128::from(n), true)
    }
    /// The brutal truncation `σ_{≥n} x` and the projection of `x` onto it.
    pub fn brutal_truncation_above(
        &self,
        x: &ChainComplex<C>,
        n: i64,
    ) -> Result<(ChainComplex<C>, ChainMap<C>)> {
        self.brutal(x, |degree| degree >= i128::from(n), false)
    }
    /// The degrees where `keep` holds kept, zero elsewhere; the map into `x`
    /// (`into`) or from it.
    fn brutal(
        &self,
        x: &ChainComplex<C>,
        keep: impl Fn(i128) -> bool,
        into: bool,
    ) -> Result<(ChainComplex<C>, ChainMap<C>)> {
        self.admit(x)?;
        let c = &*self.category;
        let z = c.zero_object()?;
        let kept: Vec<bool> = (0..self.length).map(|k| keep(self.degree_at(k))).collect();
        let objects: Vec<C::Object> = (0..self.length)
            .map(|k| {
                if kept[k] {
                    x.objects[k].clone()
                } else {
                    z.clone()
                }
            })
            .collect();
        let differentials = (0..self.length - 1)
            .map(|k| {
                if kept[k] && kept[k + 1] {
                    Ok(x.differentials[k].clone())
                } else {
                    c.zero_morphism(&objects[k + 1], &objects[k])
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex: its squares are those of `x` or contain a zero map.
        let t = self.proven_complex(objects, differentials)?;
        let components = (0..self.length)
            .map(|k| match (kept[k], into) {
                (true, _) => Ok(c.identity_morphism(&x.objects[k])),
                (false, true) => c.zero_morphism(&t.objects[k], &x.objects[k]),
                (false, false) => c.zero_morphism(&x.objects[k], &t.objects[k]),
            })
            .collect::<Result<Vec<_>>>()?;
        // A chain map (module documentation).
        let map = if into {
            self.proven_map(t.clone(), x.clone(), components)?
        } else {
            self.proven_map(x.clone(), t.clone(), components)?
        };
        Ok((t, map))
    }
}

impl<C: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq> ChainComplexes<C> {
    /// The good truncation `τ_{≥n} x` and its inclusion into `x` (see the
    /// module documentation).
    pub fn good_truncation_above(
        &self,
        x: &ChainComplex<C>,
        n: i64,
    ) -> Result<(ChainComplex<C>, ChainMap<C>)> {
        self.admit(x)?;
        let c = &*self.category;
        let z = c.zero_object()?;
        let n = i128::from(n);
        let mut objects = Vec::with_capacity(self.length);
        let mut components = Vec::with_capacity(self.length);
        let mut boundaries = None;
        for k in 0..self.length {
            let degree = self.degree_at(k);
            if degree > n {
                objects.push(x.objects[k].clone());
                components.push(c.identity_morphism(&x.objects[k]));
            } else if degree == n {
                let h = self.degree_homology(x, k)?;
                let iota = single_leg(&h.cycles)?.clone();
                objects.push(c.source(&iota));
                components.push(iota);
                boundaries = Some(h.boundaries);
            } else {
                objects.push(z.clone());
                components.push(c.zero_morphism(&z, &x.objects[k])?);
            }
        }
        let differentials = (0..self.length - 1)
            .map(|k| {
                let degree = self.degree_at(k);
                if degree > n {
                    Ok(x.differentials[k].clone())
                } else if degree == n {
                    // `b: X_{n+1} → Z_n`.
                    Ok(boundaries.clone().expect("the cycles at n were computed"))
                } else {
                    c.zero_morphism(&objects[k + 1], &objects[k])
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex and a chain map (module documentation).
        let t = self.proven_complex(objects, differentials)?;
        let map = self.proven_map(t.clone(), x.clone(), components)?;
        Ok((t, map))
    }
    /// The good truncation `τ_{≤n} x` and the projection of `x` onto it (see
    /// the module documentation).
    pub fn good_truncation_below(
        &self,
        x: &ChainComplex<C>,
        n: i64,
    ) -> Result<(ChainComplex<C>, ChainMap<C>)> {
        self.admit(x)?;
        let c = &*self.category;
        let z = c.zero_object()?;
        let n = i128::from(n);
        let mut objects = Vec::with_capacity(self.length);
        let mut components = Vec::with_capacity(self.length);
        let mut quotient = None;
        for k in 0..self.length {
            let degree = self.degree_at(k);
            if degree < n {
                objects.push(x.objects[k].clone());
                components.push(c.identity_morphism(&x.objects[k]));
            } else if degree == n {
                // `q: X_n → X_n / im d_{n+1}`.
                let (incoming, _) = self.around(x, k)?;
                let cokernel = c.cokernel(&incoming)?;
                let q = single_leg(&cokernel)?.clone();
                objects.push(c.range(&q));
                components.push(q);
                quotient = Some((incoming, cokernel));
            } else {
                objects.push(z.clone());
                components.push(c.zero_morphism(&x.objects[k], &z)?);
            }
        }
        let differentials = (0..self.length - 1)
            .map(|k| {
                let degree = self.degree_at(k);
                if degree + 1 < n {
                    Ok(x.differentials[k].clone())
                } else if degree + 1 == n {
                    // `d': Q_n → X_{n−1}`, the colift of `d_n` along `q`.
                    let (incoming, cokernel) =
                        quotient.as_ref().expect("the quotient at n was computed");
                    c.cokernel_colift(incoming, cokernel, &x.differentials[k])
                } else {
                    c.zero_morphism(&objects[k + 1], &objects[k])
                }
            })
            .collect::<Result<Vec<_>>>()?;
        // A complex and a chain map (module documentation).
        let t = self.proven_complex(objects, differentials)?;
        let map = self.proven_map(x.clone(), t.clone(), components)?;
        Ok((t, map))
    }
}

impl<C: HasDirectSums + HasZeroObject + Clone + PartialEq> ChainComplexes<C> {
    /// The mapping cone of `f` and its triangle (see the module
    /// documentation), in the window widened by one degree above.
    pub fn mapping_cone(&self, f: &ChainMap<C>) -> Result<MappingCone<C>> {
        self.admit_map(f)?;
        let wide = self.widened(0, 1)?;
        let c = &*self.category;
        let z = c.zero_object()?;
        let (x, y) = (&f.source, &f.range);
        // `X_{k−1}` and `Y_k` at wide position `k` (zero past the window).
        let below = |k: usize| -> C::Object {
            if k == 0 {
                z.clone()
            } else {
                x.objects[k - 1].clone()
            }
        };
        let at = |k: usize| -> C::Object {
            if k < self.length {
                y.objects[k].clone()
            } else {
                z.clone()
            }
        };
        let sums = (0..wide.length)
            .map(|k| c.direct_sum(&[below(k), at(k)]))
            .collect::<Result<Vec<_>>>()?;
        let objects: Vec<C::Object> = sums.iter().map(|s| s.vertex.clone()).collect();
        let mut differentials = Vec::with_capacity(wide.length - 1);
        for k in 1..wide.length {
            // From `X_{k−1} ⊕ Y_k` to `X_{k−2} ⊕ Y_{k−1}`.
            let (from, to) = (&sums[k], &sums[k - 1]);
            let minus_d = if k >= 2 {
                c.additive_inverse_for_morphisms(&x.differentials[k - 2])?
            } else {
                c.zero_morphism(&below(k), &below(k - 1))?
            };
            let on_x = c.addition_for_morphisms(
                &c.pre_compose(&minus_d, &to.injections[0])?,
                &c.pre_compose(&f.components[k - 1], &to.injections[1])?,
            )?;
            let d_y = if k < self.length {
                y.differentials[k - 1].clone()
            } else {
                c.zero_morphism(&at(k), &at(k - 1))?
            };
            let on_y = c.pre_compose(&d_y, &to.injections[1])?;
            differentials.push(c.universal_morphism_from_direct_sum(
                from,
                &to.vertex,
                &[on_x, on_y],
            )?);
        }
        // A complex (module documentation).
        let cone = wide.proven_complex(objects, differentials)?;
        let range = self.pad(y, &wide)?;
        let shifted_source = {
            let objects: Vec<C::Object> = (0..wide.length).map(below).collect();
            let differentials = (1..wide.length)
                .map(|k| {
                    if k >= 2 {
                        c.additive_inverse_for_morphisms(&x.differentials[k - 2])
                    } else {
                        c.zero_morphism(&below(k), &below(k - 1))
                    }
                })
                .collect::<Result<Vec<_>>>()?;
            // `X[−1]` padded: `(−d) ; (−d) = 0`, and zero maps at the ends.
            wide.proven_complex(objects, differentials)?
        };
        let inclusion = wide.proven_map(
            range.clone(),
            cone.clone(),
            sums.iter().map(|s| s.injections[1].clone()).collect(),
        )?;
        let projection = wide.proven_map(
            cone.clone(),
            shifted_source.clone(),
            sums.iter().map(|s| s.projections[0].clone()).collect(),
        )?;
        Ok(MappingCone {
            complexes: wide,
            cone,
            range,
            shifted_source,
            inclusion,
            projection,
        })
    }
}

/// The shift functor `X ↦ X[n]` between the complexes of a window and of the
/// shifted window.
#[derive(Clone, Debug)]
pub struct Shift<C> {
    source: ChainComplexes<C>,
    range: ChainComplexes<C>,
    n: i64,
}

impl<C: PreAdditive + HasZeroObject + Clone + PartialEq> Functor for Shift<C> {
    type Source = ChainComplexes<C>;
    type Range = ChainComplexes<C>;
    fn source_category(&self) -> &ChainComplexes<C> {
        &self.source
    }
    fn range_category(&self) -> &ChainComplexes<C> {
        &self.range
    }
    fn apply_object(&self, a: &ChainComplex<C>) -> Result<ChainComplex<C>> {
        self.source.shift(a, self.n)
    }
    fn apply_morphism(&self, f: &ChainMap<C>) -> Result<ChainMap<C>> {
        self.source.shift_map(f, self.n)
    }
}
