//! Subobjects: the Heyting algebra of the subobjects of an object (CAP's
//! `IntersectionSubobject`, `UnionSubobject`, `ImplicationSubobject`,
//! `PseudoComplementSubobject`; Catlab's `meet`, `join`, `implies`,
//! `negate`, `top`, `bottom` on `SubCSet`), for finite sets and `C`-sets,
//! and the subobject classifier of the `C`-sets (CAP's `Toposes`).
//!
//! A subobject of `A` is given by a monomorphism `m: S → A`; the results
//! are the canonical representatives, the inclusions of the subsets (of
//! each `A(c)`, for `C`-sets) with their elements in increasing order.
//! Inputs that are not monomorphisms are refused
//! ([`Error::NotMonomorphism`]).
//!
//! **`C`-sets.** The subobjects of `X` are the families of subsets `S(c) ⊆
//! X(c)` closed under the action. Meets and joins are pointwise
//! intersections and unions (closed when both are). The implication is
//! `(A ⇒ B)(c) = {x ∈ X(c) : X(f)(x) ∈ A(d) implies X(f)(x) ∈ B(d) for
//! every f: c → d}`: it is closed (for `g: c → c'` and `f': c' → d`, `X(f')(X(g)
//! x) = X(g ; f')(x)`), it contains `K` iff `K ∧ A ≤ B` (if `K ≤ A ⇒ B`, an
//! `x ∈ K ∧ A` gives `f = id`; conversely `X(f)(x) ∈ K` for `x ∈ K`), and so
//! it is the Heyting implication. The pseudo-complement is `A ⇒ ∅`.
//!
//! **Subobject classifier of `C`-sets.** `Ω(c)` is the set of cosieves on
//! `c`: sets of morphisms out of `c` closed under composition after (`f ∈
//! S` implies `f ; g ∈ S`), and `Ω(f: c → d)(S) = {g : f ; g ∈ S}`. `true` is
//! the maximal cosieve, and a subobject `S ⊆ X` is classified by `χ(x) = {f:
//! c → d : X(f)(x) ∈ S(d)}`, so that `x ∈ S(c)` iff `id_c ∈ χ(x)` iff
//! `χ(x)` is maximal. The cosieves on `c` are the up-sets of the preorder
//! `f ≤ f ; g` on the morphisms out of `c`; they are listed by a search that
//! decides one morphism at a time (out with all below it, or in with all
//! above it), at most [`COSIEVE_LIMIT`] per object.
use crate::category::Category;
use crate::copresheaves::{CSet, Copresheaves, NaturalMap};
use crate::error::{Error, Result};
use crate::finsets::{FinMap, FinSets};
use crate::limits::HasTerminalObject;
use crate::structure::HasSubobjectClassifier;
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::collections::HashMap;
use std::sync::Arc;

/// The Heyting algebra of the subobjects of each object (see the module
/// documentation).
pub trait HasSubobjectLattice: Category {
    /// `id_A`, the largest subobject.
    fn top_subobject(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// The least subobject (the empty one).
    fn bottom_subobject(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// `m ∧ n`, the greatest subobject below both.
    fn intersection_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// `m ∨ n`, the least subobject above both.
    fn union_subobject(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<Self::Morphism>;
    /// `m ⇒ n`, the greatest `k` with `k ∧ m ≤ n`.
    fn implication_subobject(
        &self,
        m: &Self::Morphism,
        n: &Self::Morphism,
    ) -> Result<Self::Morphism>;
    /// `¬m = m ⇒ ⊥`, the greatest subobject disjoint from `m`.
    fn pseudo_complement_subobject(&self, m: &Self::Morphism) -> Result<Self::Morphism> {
        let bottom = self.bottom_subobject(&self.range(m))?;
        self.implication_subobject(m, &bottom)
    }
    /// Whether `m ≤ n`: `m` factors through `n`.
    fn is_subobject_contained(&self, m: &Self::Morphism, n: &Self::Morphism) -> Result<bool>;
}

/// The indicator of the image of a monomorphism of finite sets.
fn indicator(m: &FinMap) -> Result<Vec<bool>> {
    let mut flags = vec![false; m.range()];
    for &y in m.images() {
        if std::mem::replace(&mut flags[y as usize], true) {
            return Err(Error::NotMonomorphism);
        }
    }
    Ok(flags)
}

/// The inclusion of the flagged elements, in increasing order.
fn inclusion(flags: &[bool]) -> FinMap {
    let images: Vec<u32> = (0..flags.len() as u32)
        .filter(|&x| flags[x as usize])
        .collect();
    FinMap::raw(images.len(), flags.len(), images)
}

/// The indicators of two subobjects of one set.
fn indicators(m: &FinMap, n: &FinMap) -> Result<(Vec<bool>, Vec<bool>)> {
    if m.range() != n.range() {
        return Err(Error::NotADiagram);
    }
    Ok((indicator(m)?, indicator(n)?))
}

impl HasSubobjectLattice for FinSets {
    fn top_subobject(&self, &a: &usize) -> Result<FinMap> {
        Ok(self.identity_morphism(&a))
    }
    fn bottom_subobject(&self, &a: &usize) -> Result<FinMap> {
        Ok(FinMap::raw(0, a, Vec::new()))
    }
    fn intersection_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| x && y).collect::<Vec<_>>(),
        ))
    }
    fn union_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| x || y).collect::<Vec<_>>(),
        ))
    }
    /// `(A \ M) ∪ N`.
    fn implication_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        let (a, b) = indicators(m, n)?;
        Ok(inclusion(
            &a.iter().zip(&b).map(|(&x, &y)| !x || y).collect::<Vec<_>>(),
        ))
    }
    fn is_subobject_contained(&self, m: &FinMap, n: &FinMap) -> Result<bool> {
        let (a, b) = indicators(m, n)?;
        Ok(a.iter().zip(&b).all(|(&x, &y)| !x || y))
    }
}

/// At most this many cosieves on an object are listed (more is
/// [`Error::LimitExceeded`]).
pub const COSIEVE_LIMIT: usize = 1 << 20;

/// The flags of a sub-`C`-set: `flags[c][x]` for `x ∈ X(c)`.
type Flags = Vec<Vec<bool>>;

/// The indicator of the image of a monomorphism of `C`-sets.
fn cset_indicator(csets: &Copresheaves, m: &NaturalMap) -> Result<Flags> {
    let range = csets.range(m);
    csets.check(&range)?;
    let objects = range.category().object_count() as u32;
    (0..objects)
        .map(|c| {
            let component = m.component(c);
            indicator(&component)
        })
        .collect()
}

/// The flags of two subobjects of one `C`-set.
fn cset_indicators(
    csets: &Copresheaves,
    m: &NaturalMap,
    n: &NaturalMap,
) -> Result<(CSet, Flags, Flags)> {
    let x = csets.range(m);
    if csets.range(n) != x {
        return Err(Error::NotADiagram);
    }
    Ok((x, cset_indicator(csets, m)?, cset_indicator(csets, n)?))
}

/// The sub-`C`-set of `x` with the flagged elements (closed under the
/// action, which every caller ensures), in increasing order at each
/// object, and its inclusion.
fn sub_cset(x: &CSet, flags: &Flags) -> Result<NaturalMap> {
    let category = Arc::clone(x.category());
    let elements: Vec<Vec<u32>> = flags
        .iter()
        .map(|f| (0..f.len() as u32).filter(|&y| f[y as usize]).collect())
        .collect();
    let rank: Vec<Vec<u32>> = flags
        .iter()
        .map(|f| {
            let mut next = 0;
            f.iter()
                .map(|&flag| {
                    let r = next;
                    next += u32::from(flag);
                    r
                })
                .collect()
        })
        .collect();
    let maps = (0..category.morphism_count() as u32)
        .map(|f| {
            let (c, d) = (category.dom(f) as usize, category.cod(f) as usize);
            elements[c]
                .iter()
                .map(|&y| {
                    let image = x.map(f)[y as usize] as usize;
                    if !flags[d][image] {
                        return Err(Error::NotWellDefined(
                            "subobject (not closed under the action)",
                        ));
                    }
                    Ok(rank[d][image])
                })
                .collect::<Result<Vec<u32>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    let sizes = elements.iter().map(Vec::len).collect();
    let sub = Arc::new(Copresheaf::new(category, sizes, maps)?);
    // The inclusion commutes with the action by the construction of `maps`.
    Ok(NaturalMap::proven(sub, Arc::clone(x), elements))
}

/// The pointwise combination of two subobjects, or of one, by `op`.
fn combine(
    csets: &Copresheaves,
    m: &NaturalMap,
    n: &NaturalMap,
    op: impl Fn(bool, bool) -> bool,
) -> Result<NaturalMap> {
    let (x, a, b) = cset_indicators(csets, m, n)?;
    let flags: Flags = a
        .iter()
        .zip(&b)
        .map(|(a, b)| a.iter().zip(b).map(|(&p, &q)| op(p, q)).collect())
        .collect();
    sub_cset(&x, &flags)
}

impl HasSubobjectLattice for Copresheaves {
    fn top_subobject(&self, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        Ok(self.identity_morphism(a))
    }
    fn bottom_subobject(&self, a: &CSet) -> Result<NaturalMap> {
        self.check(a)?;
        let flags = a.sizes().iter().map(|&n| vec![false; n]).collect();
        sub_cset(a, &flags)
    }
    fn intersection_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        combine(self, m, n, |p, q| p && q)
    }
    fn union_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        combine(self, m, n, |p, q| p || q)
    }
    /// `x ∈ (A ⇒ B)(c)` iff `X(f)(x) ∈ A(d)` implies `X(f)(x) ∈ B(d)` for
    /// every `f: c → d` (see the module documentation).
    fn implication_subobject(&self, m: &NaturalMap, n: &NaturalMap) -> Result<NaturalMap> {
        let (x, a, b) = cset_indicators(self, m, n)?;
        let category = x.category();
        let flags: Flags = (0..category.object_count() as u32)
            .map(|c| {
                (0..x.size(c))
                    .map(|y| {
                        category.leaving(c).iter().all(|&f| {
                            let d = category.cod(f) as usize;
                            let image = x.map(f)[y] as usize;
                            !a[d][image] || b[d][image]
                        })
                    })
                    .collect()
            })
            .collect();
        sub_cset(&x, &flags)
    }
    fn is_subobject_contained(&self, m: &NaturalMap, n: &NaturalMap) -> Result<bool> {
        let (_, a, b) = cset_indicators(self, m, n)?;
        Ok(a.iter()
            .zip(&b)
            .all(|(a, b)| a.iter().zip(b).all(|(&p, &q)| !p || q)))
    }
}

/// The cosieves on every object of a finite category, numbered, with the
/// position of each morphism among those leaving its domain.
struct Cosieves {
    /// `sieves[c][k]`: cosieve `k` on `c`, as flags over `leaving(c)`.
    sieves: Vec<Vec<Vec<bool>>>,
    number: Vec<HashMap<Vec<bool>, u32>>,
    /// The position of each morphism in `leaving(dom f)`.
    position: Vec<usize>,
}

impl Cosieves {
    fn new(category: &ValidatedFinCat) -> Result<Self> {
        let mut position = vec![0; category.morphism_count()];
        for c in 0..category.object_count() as u32 {
            for (i, &f) in category.leaving(c).iter().enumerate() {
                position[f as usize] = i;
            }
        }
        let mut sieves = Vec::with_capacity(category.object_count());
        let mut number = Vec::with_capacity(category.object_count());
        for c in 0..category.object_count() as u32 {
            let leaving = category.leaving(c);
            // `above[i]`: the positions of `f_i ; g`; `below[i]`: those `j`
            // with `f_i` above `f_j`.
            let above: Vec<Vec<usize>> = leaving
                .iter()
                .map(|&f| {
                    category
                        .leaving(category.cod(f))
                        .iter()
                        .map(|&g| position[category.then(f, g).expect("composable") as usize])
                        .collect()
                })
                .collect();
            let mut below = vec![Vec::new(); leaving.len()];
            for (i, ups) in above.iter().enumerate() {
                for &j in ups {
                    below[j].push(i);
                }
            }
            let found = up_sets(&above, &below)?;
            number.push(
                found
                    .iter()
                    .enumerate()
                    .map(|(k, s)| (s.clone(), k as u32))
                    .collect(),
            );
            sieves.push(found);
        }
        Ok(Self {
            sieves,
            number,
            position,
        })
    }
    /// The number of the cosieve on `c` given by its flags.
    fn number_of(&self, c: u32, flags: &[bool]) -> u32 {
        self.number[c as usize][flags]
    }
    /// The number of the maximal cosieve on `c`.
    fn maximal(&self, category: &ValidatedFinCat, c: u32) -> u32 {
        self.number_of(c, &vec![true; category.leaving(c).len()])
    }
}

/// The up-sets of a preorder on `0..n` given by `above[i]` (the elements
/// at or above `i`) and `below[i]`, by deciding the first undecided
/// element: out with everything below it, or in with everything above it.
fn up_sets(above: &[Vec<usize>], below: &[Vec<usize>]) -> Result<Vec<Vec<bool>>> {
    let n = above.len();
    let mut out = Vec::new();
    // `None` undecided.
    let mut stack: Vec<Vec<Option<bool>>> = vec![vec![None; n]];
    while let Some(state) = stack.pop() {
        let Some(i) = state.iter().position(Option::is_none) else {
            if out.len() == COSIEVE_LIMIT {
                return Err(Error::LimitExceeded {
                    limit: COSIEVE_LIMIT,
                });
            }
            out.push(state.into_iter().map(|x| x == Some(true)).collect());
            continue;
        };
        let mut inside = state.clone();
        for &j in &above[i] {
            inside[j] = Some(true);
        }
        let mut outside = state;
        for &j in &below[i] {
            outside[j] = Some(false);
        }
        // Pushed so that the branch with `i` out comes first.
        stack.push(inside);
        stack.push(outside);
    }
    Ok(out)
}

impl Copresheaves {
    /// `Ω`, from the cosieves.
    fn omega(&self, cosieves: &Cosieves) -> Result<CSet> {
        let category = self.category();
        let sizes = cosieves.sieves.iter().map(Vec::len).collect();
        let maps = (0..category.morphism_count() as u32)
            .map(|f| {
                let (c, d) = (category.dom(f), category.cod(f));
                cosieves.sieves[c as usize]
                    .iter()
                    .map(|s| {
                        // `{g : f ; g ∈ S}`.
                        let pulled: Vec<bool> = category
                            .leaving(d)
                            .iter()
                            .map(|&g| {
                                s[cosieves.position
                                    [category.then(f, g).expect("composable") as usize]]
                            })
                            .collect();
                        cosieves.number_of(d, &pulled)
                    })
                    .collect()
            })
            .collect();
        Ok(Arc::new(Copresheaf::new(
            Arc::clone(category),
            sizes,
            maps,
        )?))
    }
}

impl HasSubobjectClassifier for Copresheaves {
    /// The cosieves (see the module documentation).
    fn subobject_classifier(&self) -> Result<CSet> {
        self.omega(&Cosieves::new(self.category())?)
    }
    /// The maximal cosieve at each object.
    fn truth_morphism(&self) -> Result<NaturalMap> {
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        let omega = self.omega(&cosieves)?;
        let components = (0..category.object_count() as u32)
            .map(|c| vec![cosieves.maximal(category, c)])
            .collect();
        // Natural: `Ω(f)` of the maximal cosieve on `c` is maximal on `d`.
        Ok(NaturalMap::proven(
            self.terminal_object()?,
            omega,
            components,
        ))
    }
    /// `χ(x) = {f: c → d : X(f)(x) ∈ S(d)}`.
    fn classifying_morphism(&self, m: &NaturalMap) -> Result<NaturalMap> {
        let flags = cset_indicator(self, m)?;
        let x = self.range(m);
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        let omega = self.omega(&cosieves)?;
        let components = (0..category.object_count() as u32)
            .map(|c| {
                (0..x.size(c))
                    .map(|y| {
                        let sieve: Vec<bool> = category
                            .leaving(c)
                            .iter()
                            .map(|&f| flags[category.cod(f) as usize][x.map(f)[y] as usize])
                            .collect();
                        cosieves.number_of(c, &sieve)
                    })
                    .collect()
            })
            .collect();
        // Natural: for `g: c → c'`, `χ(X(g) x) = {f' : X(g ; f')(x) ∈ S} = Ω(g)(χ(x))`.
        Ok(NaturalMap::proven(x, omega, components))
    }
    /// The elements whose cosieve is maximal.
    fn subobject(&self, chi: &NaturalMap) -> Result<NaturalMap> {
        let category = self.category();
        let cosieves = Cosieves::new(category)?;
        let omega = self.omega(&cosieves)?;
        if self.range(chi) != omega {
            return Err(Error::NotADiagram);
        }
        let x = self.source(chi);
        let flags: Flags = (0..category.object_count() as u32)
            .map(|c| {
                let top = cosieves.maximal(category, c);
                chi.components()[c as usize]
                    .iter()
                    .map(|&k| k == top)
                    .collect()
            })
            .collect();
        // Closed: `Ω(f)` takes the maximal cosieve to the maximal one.
        sub_cset(&x, &flags)
    }
}
