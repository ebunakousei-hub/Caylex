//! The derived and functorial constructions against a reference copy of
//! their algorithms as of commit 334e07c (written on the public API, in
//! [`reference`]): values and errors on many random inputs, for finite
//! sets, matrices over `F_2`, `F_3` and `F_5`, finite categories and
//! `C`-sets over a few small categories (graphs, the arrow, the chain of
//! three, `BZ/2` and the idempotent monoid). Then each operation on
//! ill-formed input, which must be refused with its documented error (some
//! panicked or answered wrongly before).
use caylex_cap::hom_structure::derived;
use caylex_cap::{
    ByListing, CSet, CartesianClosed, Category, Cone, ConeOf, Copresheaves, Diagram, DiagramOf,
    Error, FinMap, FinSets, FiniteCategory, FiniteHomSets, HasCoequalizers, HasCokernels,
    HasCoproducts, HasDirectProducts, HasDirectSums, HasEqualizers, HasFiberProducts,
    HasFiniteColimits, HasFiniteLimits, HasHomomorphismStructure, HasKernels, HasLifts,
    HasPushouts, HasTerminalObject, Matrix, MatrixCategory, NaturalMap, Result,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn size(&mut self, max: usize) -> usize {
        self.below(max + 1) as usize
    }
    fn coin(&mut self, in_n: usize) -> bool {
        self.below(in_n) == 0
    }
    /// A map `source → range` (with `range` raised to 1 if a map needs it).
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        let range = if source > 0 { range.max(1) } else { range };
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
    /// A map taking at most two values, so that equations hold often.
    fn coarse(&mut self, source: usize, range: usize) -> FinMap {
        let range = if source > 0 { range.max(1) } else { range };
        let (x, y) = (self.below(range), self.below(range));
        FinMap::new(
            source,
            range,
            (0..source)
                .map(|_| if self.coin(2) { x } else { y })
                .collect(),
        )
        .unwrap()
    }
    /// One of the maps above, or the identity when the ends agree.
    fn any_map(&mut self, source: usize, range: usize) -> FinMap {
        match self.below(4) {
            0 if source == range => FinSets.identity_morphism(&source),
            1 | 2 => self.coarse(source, range),
            _ => self.map(source, range),
        }
    }
    fn matrix(&mut self, m: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = m.field().characteristic() as usize;
        let sparse = self.coin(3);
        m.matrix(
            rows,
            cols,
            (0..rows * cols)
                .map(|_| {
                    if sparse && !self.coin(3) {
                        0
                    } else {
                        self.below(p)
                    }
                })
                .collect(),
        )
        .unwrap()
    }
}

fn compose<C: Category>(c: &C, f: &C::Morphism, g: &C::Morphism) -> C::Morphism {
    c.pre_compose(f, g).unwrap()
}

thread_local! {
    /// The outcomes compared in this test (each test has its thread).
    static OUTCOMES: RefCell<BTreeMap<String, usize>> = RefCell::default();
}

/// The kind of a result, from its debug form: `Ok(Some`, `Ok(None`,
/// `Ok(FinMap`, `Err(NotACone`, and so on.
fn note<T: Debug>(result: &Result<T>) {
    let text = format!("{result:?}");
    let end = text
        .char_indices()
        .skip_while(|&(_, c)| c != '(')
        .skip(1)
        .find(|&(_, c)| !c.is_alphanumeric() && c != '_')
        .map_or(text.len(), |(i, _)| i);
    OUTCOMES.with(|o| *o.borrow_mut().entry(text[..end].to_string()).or_default() += 1);
}

/// That the comparisons of this test met each kind of outcome (by prefix)
/// at least so many times, so that they exercised what they claim to.
#[track_caller]
fn met(wanted: &[(&str, usize)]) {
    OUTCOMES.with(|o| {
        let o = o.borrow();
        for &(prefix, least) in wanted {
            let count: usize = o
                .iter()
                .filter(|(k, _)| k.starts_with(prefix))
                .map(|(_, n)| n)
                .sum();
            assert!(
                count >= least,
                "{count} outcomes {prefix} (of {least}) in {o:?}"
            );
        }
    });
}

/// The same value, or the same error.
#[track_caller]
fn same<T: PartialEq + Debug>(new: Result<T>, old: Result<T>) {
    note(&new);
    assert_eq!(new, old);
}

/// The same value, or an error of the same kind (for ill-formed input,
/// where the reports may differ in detail).
#[track_caller]
fn same_kind<T: PartialEq + Debug>(new: Result<T>, old: Result<T>) {
    note(&new);
    match (&new, &old) {
        (Ok(a), Ok(b)) => assert_eq!(a, b),
        (Err(a), Err(b)) => assert_eq!(
            std::mem::discriminant(a),
            std::mem::discriminant(b),
            "{a:?} against {b:?}"
        ),
        _ => panic!("{new:?} against {old:?}"),
    }
}

/// The algorithms as of 334e07c, on the public API.
mod reference {
    use super::*;

    // `limits.rs`: the functorial operations.

    pub fn check_on_morphisms<C: Category>(
        c: &C,
        source: &[C::Morphism],
        morphisms: &[C::Morphism],
        range: &[C::Morphism],
        out: bool,
    ) -> Result<()> {
        for (what, legs) in [("morphisms", source), ("range legs", range)] {
            if legs.len() != morphisms.len() {
                return Err(Error::WrongLength {
                    what,
                    expected: legs.len(),
                    actual: morphisms.len(),
                });
            }
        }
        let end = |l: &C::Morphism| if out { c.range(l) } else { c.source(l) };
        if source
            .iter()
            .zip(morphisms)
            .zip(range)
            .any(|((s, f), r)| c.source(f) != end(s) || c.range(f) != end(r))
        {
            return Err(Error::NotADiagram);
        }
        Ok(())
    }

    pub fn single_leg<O, M>(cone: &Cone<O, M>) -> Result<&M> {
        match cone.legs.as_slice() {
            [leg] => Ok(leg),
            legs => Err(Error::WrongLength {
                what: "legs of a cone with one leg",
                expected: 1,
                actual: legs.len(),
            }),
        }
    }

    pub fn direct_product_on_morphisms<C: HasDirectProducts>(
        c: &C,
        source: &ConeOf<C>,
        morphisms: &[C::Morphism],
        range: &ConeOf<C>,
    ) -> Result<C::Morphism> {
        check_on_morphisms(c, &source.legs, morphisms, &range.legs, true)?;
        let tau = source
            .legs
            .iter()
            .zip(morphisms)
            .map(|(p, f)| c.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_into_direct_product(range, &source.vertex, &tau)
    }

    pub fn coproduct_on_morphisms<C: HasCoproducts>(
        c: &C,
        source: &ConeOf<C>,
        morphisms: &[C::Morphism],
        range: &ConeOf<C>,
    ) -> Result<C::Morphism> {
        check_on_morphisms(c, &source.legs, morphisms, &range.legs, false)?;
        let tau = morphisms
            .iter()
            .zip(&range.legs)
            .map(|(f, i)| c.pre_compose(f, i))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_from_coproduct(source, &range.vertex, &tau)
    }

    pub fn equalizer_functorial<C: HasEqualizers>(
        c: &C,
        source: (&[C::Morphism], &ConeOf<C>),
        mu: &C::Morphism,
        range: (&[C::Morphism], &ConeOf<C>),
    ) -> Result<C::Morphism> {
        let e = single_leg(source.1)?;
        if c.source(mu) != c.range(e) || c.range(mu) != c.range(single_leg(range.1)?) {
            return Err(Error::NotADiagram);
        }
        c.universal_morphism_into_equalizer(range.0, range.1, &c.pre_compose(e, mu)?)
    }

    pub fn coequalizer_functorial<C: HasCoequalizers>(
        c: &C,
        source: (&[C::Morphism], &ConeOf<C>),
        nu: &C::Morphism,
        range: (&[C::Morphism], &ConeOf<C>),
    ) -> Result<C::Morphism> {
        let q = single_leg(range.1)?;
        if c.range(nu) != c.source(q) || c.source(nu) != c.source(single_leg(source.1)?) {
            return Err(Error::NotADiagram);
        }
        c.universal_morphism_from_coequalizer(source.0, source.1, &c.pre_compose(nu, q)?)
    }

    pub fn fiber_product_functorial<C: HasFiberProducts>(
        c: &C,
        source: (&[C::Morphism], &ConeOf<C>),
        mu: &[C::Morphism],
        range: (&[C::Morphism], &ConeOf<C>),
    ) -> Result<C::Morphism> {
        check_on_morphisms(c, &source.1.legs, mu, &range.1.legs, true)?;
        let tau = source
            .1
            .legs
            .iter()
            .zip(mu)
            .map(|(p, m)| c.pre_compose(p, m))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_into_fiber_product(range.0, range.1, &tau)
    }

    pub fn pushout_functorial<C: HasPushouts>(
        c: &C,
        source: (&[C::Morphism], &ConeOf<C>),
        nu: &[C::Morphism],
        range: (&[C::Morphism], &ConeOf<C>),
    ) -> Result<C::Morphism> {
        check_on_morphisms(c, &source.1.legs, nu, &range.1.legs, false)?;
        let tau = nu
            .iter()
            .zip(&range.1.legs)
            .map(|(n, i)| c.pre_compose(n, i))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_from_pushout(source.0, source.1, &tau)
    }

    // `additive.rs`.

    pub fn direct_sum_functorial<C: HasDirectSums>(
        c: &C,
        source: &caylex_cap::BiproductOf<C>,
        morphisms: &[C::Morphism],
        range: &caylex_cap::BiproductOf<C>,
    ) -> Result<C::Morphism> {
        check_on_morphisms(c, &source.projections, morphisms, &range.projections, true)?;
        let tau = source
            .projections
            .iter()
            .zip(morphisms)
            .map(|(p, f)| c.pre_compose(p, f))
            .collect::<Result<Vec<_>>>()?;
        c.universal_morphism_into_direct_sum(range, &source.vertex, &tau)
    }

    pub fn kernel_object_functorial<C: HasKernels>(
        c: &C,
        source: (&C::Morphism, &ConeOf<C>),
        mu: &C::Morphism,
        range: (&C::Morphism, &ConeOf<C>),
    ) -> Result<C::Morphism> {
        let iota = single_leg(source.1)?;
        if c.source(mu) != c.source(source.0) || c.range(mu) != c.source(range.0) {
            return Err(Error::NotADiagram);
        }
        c.kernel_lift(range.0, range.1, &c.pre_compose(iota, mu)?)
    }

    pub fn cokernel_object_functorial<C: HasCokernels>(
        c: &C,
        source: (&C::Morphism, &ConeOf<C>),
        nu: &C::Morphism,
        range: (&C::Morphism, &ConeOf<C>),
    ) -> Result<C::Morphism> {
        let q = single_leg(range.1)?;
        if c.source(nu) != c.range(source.0) || c.range(nu) != c.range(range.0) {
            return Err(Error::NotADiagram);
        }
        c.cokernel_colift(source.0, source.1, &c.pre_compose(nu, q)?)
    }

    // `structure.rs` and `finsets.rs`: exponentials on morphisms.

    pub fn exponential_on_morphisms_derived<C: CartesianClosed>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<C::Morphism> {
        let (a_prime, a) = (c.source(alpha), c.range(alpha));
        let (b, b_prime) = (c.source(beta), c.range(beta));
        let exp = c.exponential(&a, &b)?;
        let sources = c.direct_product(&[exp.clone(), a_prime])?;
        let ranges = c.direct_product(&[exp.clone(), a.clone()])?;
        let shift = direct_product_on_morphisms(
            c,
            &sources,
            &[c.identity_morphism(&exp), alpha.clone()],
            &ranges,
        )?;
        let f = c.pre_compose_list(&[shift, c.evaluation(&a, &b)?, beta.clone()])?;
        c.cartesian_lambda(&sources, &b_prime, &f)
    }

    fn next_tuple(digits: &mut [u32], base: usize) -> bool {
        for d in digits.iter_mut().rev() {
            *d += 1;
            if (*d as usize) < base {
                return true;
            }
            *d = 0;
        }
        false
    }

    /// The odometer and Horner's rule.
    pub fn exponential_on_morphisms_sets(alpha: &FinMap, beta: &FinMap) -> Result<FinMap> {
        let (a, b, b_prime) = (alpha.range(), beta.source(), beta.range());
        let from = FinSets.exponential(&a, &b)?;
        let to = FinSets.exponential(&alpha.source(), &b_prime)?;
        let mut images = Vec::with_capacity(from);
        if from > 0 {
            let mut phi = vec![0u32; a];
            loop {
                let code = alpha.images().iter().fold(0usize, |acc, &i| {
                    acc * b_prime + beta.images()[phi[i as usize] as usize] as usize
                });
                images.push(code as u32);
                if !next_tuple(&mut phi, b) {
                    break;
                }
            }
        }
        FinMap::new(from, to, images)
    }

    // `hom_structure.rs`.

    pub fn matrix_interpret_as(
        m: &MatrixCategory,
        rows: usize,
        cols: usize,
        x: &Matrix,
    ) -> Result<Matrix> {
        if x.rows() != 1 || Some(x.cols()) != rows.checked_mul(cols) {
            return Err(Error::NotADiagram);
        }
        m.matrix(rows, cols, x.entries().to_vec())
    }

    pub fn derived_lift<C>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Option<C::Morphism>>
    where
        C: HasHomomorphismStructure,
        C::Values: HasLifts,
    {
        if c.range(alpha) != c.range(beta) {
            return Err(Error::NotADiagram);
        }
        let a = c.source(alpha);
        let along = c.hom_structure_on_morphisms(&c.identity_morphism(&a), beta)?;
        let found = c
            .hom_structure_category()
            .lift(&c.interpret_morphism(alpha)?, &along)?;
        found
            .map(|x| c.interpret_as_morphism(&a, &c.source(beta), &x))
            .transpose()
    }

    pub fn derived_colift<C>(
        c: &C,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Option<C::Morphism>>
    where
        C: HasHomomorphismStructure,
        C::Values: HasLifts,
    {
        if c.source(alpha) != c.source(beta) {
            return Err(Error::NotADiagram);
        }
        let target = c.range(alpha);
        let along = c.hom_structure_on_morphisms(beta, &c.identity_morphism(&target))?;
        let found = c
            .hom_structure_category()
            .lift(&c.interpret_morphism(alpha)?, &along)?;
        found
            .map(|x| c.interpret_as_morphism(&c.range(beta), &target, &x))
            .transpose()
    }

    fn position<C: Category>(c: &C, listed: &[C::Morphism], f: &C::Morphism) -> Option<usize> {
        listed.iter().position(|g| c.is_equal_for_morphisms(f, g))
    }

    /// `ByListing::hom_structure_on_morphisms` (the positions found by a
    /// search from the start: a listing names each morphism once, so the
    /// window search of `by_positions` finds the same).
    pub fn listing_hom_on_morphisms<C: FiniteHomSets>(
        c: &C,
        limit: usize,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<FinMap> {
        let from = c.morphisms(&c.range(alpha), &c.source(beta), limit)?;
        let to = c.morphisms(&c.source(alpha), &c.range(beta), limit)?;
        let images = from
            .iter()
            .map(|h| {
                let y = c.pre_compose_list(&[alpha.clone(), h.clone(), beta.clone()])?;
                position(c, &to, &y)
                    .map(|i| i as u32)
                    .ok_or(Error::NotWellDefined(
                        "hom-set listing (a composite is missing)",
                    ))
            })
            .collect::<Result<Vec<u32>>>()?;
        FinMap::new(from.len(), to.len(), images)
    }

    pub fn listing_interpret<C: FiniteHomSets>(
        c: &C,
        limit: usize,
        f: &C::Morphism,
    ) -> Result<FinMap> {
        let listed = c.morphisms(&c.source(f), &c.range(f), limit)?;
        let p = position(c, &listed, f).ok_or(Error::NotWellDefined(
            "hom-set listing (a morphism is missing)",
        ))?;
        FinMap::new(1, listed.len(), vec![p as u32])
    }

    pub fn listing_interpret_as<C: FiniteHomSets>(
        c: &C,
        limit: usize,
        a: &C::Object,
        b: &C::Object,
        x: &FinMap,
    ) -> Result<C::Morphism> {
        let mut listed = c.morphisms(a, b, limit)?;
        if x.source() != 1 || x.range() != listed.len() {
            return Err(Error::NotADiagram);
        }
        Ok(listed.swap_remove(x.images()[0] as usize))
    }

    /// The lift of `ByListing` (and, with positions in the index, of
    /// `FiniteCategory`): `derived::lift` through the listing.
    pub fn listing_lift<C: FiniteHomSets>(
        c: &C,
        limit: usize,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Option<C::Morphism>> {
        if c.range(alpha) != c.range(beta) {
            return Err(Error::NotADiagram);
        }
        let a = c.source(alpha);
        let along = listing_hom_on_morphisms(c, limit, &c.identity_morphism(&a), beta)?;
        let found = FinSets.lift(&listing_interpret(c, limit, alpha)?, &along)?;
        found
            .map(|x| listing_interpret_as(c, limit, &a, &c.source(beta), &x))
            .transpose()
    }

    pub fn listing_colift<C: FiniteHomSets>(
        c: &C,
        limit: usize,
        alpha: &C::Morphism,
        beta: &C::Morphism,
    ) -> Result<Option<C::Morphism>> {
        if c.source(alpha) != c.source(beta) {
            return Err(Error::NotADiagram);
        }
        let target = c.range(alpha);
        let along = listing_hom_on_morphisms(c, limit, beta, &c.identity_morphism(&target))?;
        let found = FinSets.lift(&listing_interpret(c, limit, alpha)?, &along)?;
        found
            .map(|x| listing_interpret_as(c, limit, &c.range(beta), &target, &x))
            .transpose()
    }

    // `diagrams.rs`: the derivations from products and equalizers.

    pub fn is_cone<C: Category>(diagram: &DiagramOf<C>, c: &C, family: &[C::Morphism]) -> bool {
        if family.len() != diagram.objects().len() {
            return false;
        }
        if let Some(first) = family.first() {
            let t = c.source(first);
            if family
                .iter()
                .zip(diagram.objects())
                .any(|(l, d)| c.source(l) != t || c.range(l) != *d)
            {
                return false;
            }
        }
        diagram.morphisms().iter().all(|(s, f, t)| {
            c.pre_compose(&family[*s], f)
                .is_ok_and(|g| c.is_equal_for_morphisms(&g, &family[*t]))
        })
    }

    pub fn is_cocone<C: Category>(diagram: &DiagramOf<C>, c: &C, family: &[C::Morphism]) -> bool {
        if family.len() != diagram.objects().len() {
            return false;
        }
        if let Some(first) = family.first() {
            let t = c.range(first);
            if family
                .iter()
                .zip(diagram.objects())
                .any(|(l, d)| c.range(l) != t || c.source(l) != *d)
            {
                return false;
            }
        }
        diagram.morphisms().iter().all(|(s, f, t)| {
            c.pre_compose(f, &family[*t])
                .is_ok_and(|g| c.is_equal_for_morphisms(&g, &family[*s]))
        })
    }

    type Pieces<C> = (ConeOf<C>, [<C as Category>::Morphism; 2]);

    fn pieces<C: HasDirectProducts>(c: &C, diagram: &DiagramOf<C>) -> Result<Pieces<C>> {
        let objects = diagram.objects();
        let product = c.direct_product(objects)?;
        let targets: Vec<C::Object> = diagram
            .morphisms()
            .iter()
            .map(|(_, _, t)| objects[*t].clone())
            .collect();
        let edges = c.direct_product(&targets)?;
        let s: Vec<C::Morphism> = diagram
            .morphisms()
            .iter()
            .map(|(_, _, t)| product.legs[*t].clone())
            .collect();
        let d = diagram
            .morphisms()
            .iter()
            .map(|(s, f, _)| c.pre_compose(&product.legs[*s], f))
            .collect::<Result<Vec<_>>>()?;
        let s = c.universal_morphism_into_direct_product(&edges, &product.vertex, &s)?;
        let d = c.universal_morphism_into_direct_product(&edges, &product.vertex, &d)?;
        Ok((product, [s, d]))
    }

    fn copieces<C: HasCoproducts>(c: &C, diagram: &DiagramOf<C>) -> Result<Pieces<C>> {
        let objects = diagram.objects();
        let coproduct = c.coproduct(objects)?;
        let sources: Vec<C::Object> = diagram
            .morphisms()
            .iter()
            .map(|(s, _, _)| objects[*s].clone())
            .collect();
        let edges = c.coproduct(&sources)?;
        let s: Vec<C::Morphism> = diagram
            .morphisms()
            .iter()
            .map(|(s, _, _)| coproduct.legs[*s].clone())
            .collect();
        let d = diagram
            .morphisms()
            .iter()
            .map(|(_, f, t)| c.pre_compose(f, &coproduct.legs[*t]))
            .collect::<Result<Vec<_>>>()?;
        let s = c.universal_morphism_from_coproduct(&edges, &coproduct.vertex, &s)?;
        let d = c.universal_morphism_from_coproduct(&edges, &coproduct.vertex, &d)?;
        Ok((coproduct, [s, d]))
    }

    pub fn limit<C: HasDirectProducts + HasEqualizers>(
        c: &C,
        diagram: &DiagramOf<C>,
    ) -> Result<ConeOf<C>> {
        if diagram.morphisms().is_empty() {
            return c.direct_product(diagram.objects());
        }
        let (product, pair) = pieces(c, diagram)?;
        let equalizer = c.equalizer(&pair)?;
        let iota = &equalizer.legs[0];
        let legs = product
            .legs
            .iter()
            .map(|p| c.pre_compose(iota, p))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: equalizer.vertex,
            legs,
        })
    }

    pub fn into_limit<C: HasDirectProducts + HasEqualizers>(
        c: &C,
        diagram: &DiagramOf<C>,
        limit: &ConeOf<C>,
        test: &C::Object,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism> {
        if !is_cone(diagram, c, tau) || tau.first().is_some_and(|t| c.source(t) != *test) {
            return Err(Error::NotACone);
        }
        if diagram.morphisms().is_empty() {
            return c.universal_morphism_into_direct_product(limit, test, tau);
        }
        let (product, pair) = pieces(c, diagram)?;
        let iota =
            c.universal_morphism_into_direct_product(&product, &limit.vertex, &limit.legs)?;
        let equalizer = Cone {
            vertex: limit.vertex.clone(),
            legs: vec![iota],
        };
        let into_product = c.universal_morphism_into_direct_product(&product, test, tau)?;
        c.universal_morphism_into_equalizer(&pair, &equalizer, &into_product)
    }

    pub fn colimit<C: HasCoproducts + HasCoequalizers>(
        c: &C,
        diagram: &DiagramOf<C>,
    ) -> Result<ConeOf<C>> {
        if diagram.morphisms().is_empty() {
            return c.coproduct(diagram.objects());
        }
        let (coproduct, pair) = copieces(c, diagram)?;
        let coequalizer = c.coequalizer(&pair)?;
        let q = &coequalizer.legs[0];
        let legs = coproduct
            .legs
            .iter()
            .map(|i| c.pre_compose(i, q))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: coequalizer.vertex,
            legs,
        })
    }

    pub fn from_colimit<C: HasCoproducts + HasCoequalizers>(
        c: &C,
        diagram: &DiagramOf<C>,
        colimit: &ConeOf<C>,
        test: &C::Object,
        tau: &[C::Morphism],
    ) -> Result<C::Morphism> {
        if !is_cocone(diagram, c, tau) || tau.first().is_some_and(|t| c.range(t) != *test) {
            return Err(Error::NotACone);
        }
        if diagram.morphisms().is_empty() {
            return c.universal_morphism_from_coproduct(colimit, test, tau);
        }
        let (coproduct, pair) = copieces(c, diagram)?;
        let q = c.universal_morphism_from_coproduct(&coproduct, &colimit.vertex, &colimit.legs)?;
        let coequalizer = Cone {
            vertex: colimit.vertex.clone(),
            legs: vec![q],
        };
        let from_coproduct = c.universal_morphism_from_coproduct(&coproduct, test, tau)?;
        c.universal_morphism_from_coequalizer(&pair, &coequalizer, &from_coproduct)
    }
}

// Inputs.

/// Graphs `E ⇉ V`: objects `E = 0`, `V = 1`; morphisms `id_E = 0`, `id_V =
/// 1`, `s = 2`, `t = 3`.
fn graphs() -> Arc<ValidatedFinCat> {
    Arc::new(
        ValidatedFinCat::from_fn(
            2,
            vec![0, 1, 0, 0],
            vec![0, 1, 1, 1],
            vec![0, 1],
            |f, g| match (f, g) {
                (0, g) => Some(g),
                (f, 1) => Some(f),
                _ => None,
            },
        )
        .unwrap(),
    )
}

/// How the generators of a small category may act.
#[derive(Clone, Copy)]
enum Action {
    /// Freely: any maps.
    Free,
    /// One object, the generator an involution.
    Involution,
    /// One object, the generator idempotent.
    Idempotent,
}

/// Small categories to take `C`-sets over, with how their generators act.
fn small_categories() -> Vec<(&'static str, Arc<ValidatedFinCat>, Action)> {
    vec![
        ("graphs", graphs(), Action::Free),
        (
            "arrow",
            Arc::new(ValidatedFinCat::preorder(2, |a, b| a <= b).unwrap()),
            Action::Free,
        ),
        (
            "chain of 3",
            Arc::new(ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap()),
            Action::Free,
        ),
        (
            "BZ/2",
            Arc::new(ValidatedFinCat::monoid(&[vec![0, 1], vec![1, 0]], 0).unwrap()),
            Action::Involution,
        ),
        (
            "idempotent",
            Arc::new(ValidatedFinCat::monoid(&[vec![0, 0], vec![0, 1]], 1).unwrap()),
            Action::Idempotent,
        ),
    ]
}

/// A random `C`-set with at most `max` elements at each object.
fn random_cset(k: &Arc<ValidatedFinCat>, action: Action, max: usize, rng: &mut Rng) -> CSet {
    let generators = k.generating_set().to_vec();
    loop {
        let sizes: Vec<usize> = (0..k.object_count()).map(|_| rng.size(max)).collect();
        if generators
            .iter()
            .any(|&g| sizes[k.cod(g) as usize] == 0 && sizes[k.dom(g) as usize] > 0)
        {
            continue;
        }
        let maps = generators
            .iter()
            .map(|&g| {
                let (a, b) = (sizes[k.dom(g) as usize], sizes[k.cod(g) as usize]);
                match action {
                    Action::Free => (0..a).map(|_| rng.below(b)).collect(),
                    Action::Involution => {
                        let mut map: Vec<u32> = (0..a as u32).collect();
                        for x in 0..a {
                            let y = rng.below(a) as usize;
                            if map[x] == x as u32 && map[y] == y as u32 {
                                map.swap(x, y);
                            }
                        }
                        map
                    }
                    Action::Idempotent => {
                        let fixed: Vec<u32> = (0..a as u32).filter(|_| rng.coin(2)).collect();
                        let fixed = if fixed.is_empty() && a > 0 {
                            vec![0]
                        } else {
                            fixed
                        };
                        (0..a as u32)
                            .map(|x| {
                                if fixed.contains(&x) {
                                    x
                                } else {
                                    fixed[rng.below(fixed.len()) as usize]
                                }
                            })
                            .collect()
                    }
                }
            })
            .collect();
        if let Ok(x) = Copresheaf::extend(Arc::clone(k), sizes, &generators, maps) {
            return Arc::new(x);
        }
    }
}

/// A random morphism `a → b` of `C`-sets, if there is one.
fn random_natural(c: &Copresheaves, a: &CSet, b: &CSet, rng: &mut Rng) -> Option<NaturalMap> {
    let all = c.morphisms(a, b, LIMIT).ok()?;
    (!all.is_empty()).then(|| all[rng.below(all.len()) as usize].clone())
}

/// The full transformation monoid generated by `maps` on `n` points (`a ;
/// b` is `b ∘ a`), as a one-object category.
fn transformation_monoid(n: usize, maps: &[Vec<u32>]) -> ValidatedFinCat {
    let identity: Vec<u32> = (0..n as u32).collect();
    let mut elements = vec![identity];
    let mut i = 0;
    while i < elements.len() {
        for g in maps {
            let product: Vec<u32> = elements[i].iter().map(|&x| g[x as usize]).collect();
            if !elements.contains(&product) {
                elements.push(product);
            }
        }
        i += 1;
    }
    let table: Vec<Vec<u32>> = elements
        .iter()
        .map(|a| {
            elements
                .iter()
                .map(|b| {
                    let ab: Vec<u32> = a.iter().map(|&x| b[x as usize]).collect();
                    elements.iter().position(|e| *e == ab).unwrap() as u32
                })
                .collect()
        })
        .collect();
    ValidatedFinCat::monoid(&table, 0).unwrap()
}

/// Finite categories: preorders (random, a chain, a lattice), monoids
/// (random transformation monoids, a cyclic group) and graphs.
fn finite_categories(rng: &mut Rng) -> Vec<FiniteCategory> {
    let mut out = vec![
        FiniteCategory::new(Arc::new(
            ValidatedFinCat::preorder(4, |a, b| a <= b).unwrap(),
        )),
        // Divisibility on 1, 2, 3, 6: a lattice (products are gcds).
        FiniteCategory::new(Arc::new(
            ValidatedFinCat::preorder(4, |a, b| {
                [1, 2, 3, 6][b as usize] % [1, 2, 3, 6][a as usize] == 0
            })
            .unwrap(),
        )),
        FiniteCategory::new(Arc::new(
            ValidatedFinCat::monoid(
                &(0..4)
                    .map(|a| (0..4).map(|b| (a + b) % 4).collect())
                    .collect::<Vec<_>>(),
                0,
            )
            .unwrap(),
        )),
        FiniteCategory::new(graphs()),
    ];
    for _ in 0..3 {
        // A random preorder: the reflexive and transitive closure of random
        // arrows.
        let n = 2 + rng.below(4) as usize;
        let mut leq = vec![vec![false; n]; n];
        for (a, row) in leq.iter_mut().enumerate() {
            row[a] = true;
        }
        for _ in 0..n {
            let (a, b) = (rng.below(n) as usize, rng.below(n) as usize);
            leq[a][b] = true;
        }
        for k in 0..n {
            for a in 0..n {
                for b in 0..n {
                    if leq[a][k] && leq[k][b] {
                        leq[a][b] = true;
                    }
                }
            }
        }
        out.push(FiniteCategory::new(Arc::new(
            ValidatedFinCat::preorder(n, |a, b| leq[a as usize][b as usize]).unwrap(),
        )));
        let maps: Vec<Vec<u32>> = (0..1 + rng.below(2))
            .map(|_| (0..3).map(|_| rng.below(3)).collect())
            .collect();
        out.push(FiniteCategory::new(Arc::new(transformation_monoid(
            3, &maps,
        ))));
    }
    out
}

/// A random diagram of finite sets: loops, parallel edges, isolated and
/// empty vertices allowed.
fn random_set_diagram(
    rng: &mut Rng,
    vertices: usize,
    size: usize,
    edges: usize,
) -> DiagramOf<FinSets> {
    let n = rng.size(vertices);
    let sizes: Vec<usize> = (0..n)
        .map(|_| {
            if rng.coin(8) {
                0
            } else {
                1 + rng.size(size - 1)
            }
        })
        .collect();
    let mut morphisms = Vec::new();
    if n > 0 {
        for _ in 0..rng.size(edges) {
            let (s, t) = (rng.below(n) as usize, rng.below(n) as usize);
            if sizes[t] == 0 && sizes[s] > 0 {
                continue;
            }
            morphisms.push((s, rng.any_map(sizes[s], sizes[t]), t));
        }
    }
    Diagram::new(&FinSets, sizes, morphisms).unwrap()
}

/// A family over `diagram` from `test`: a cone through the limit (after a
/// random map into it) or, half the time, random maps.
fn random_family(
    diagram: &DiagramOf<FinSets>,
    limit: &ConeOf<FinSets>,
    rng: &mut Rng,
) -> (usize, Vec<FinMap>) {
    if rng.coin(2) && (limit.vertex > 0 || rng.coin(2)) {
        let test = if limit.vertex > 0 { rng.size(4) } else { 0 };
        let into = rng.map(test, limit.vertex);
        (
            test,
            limit
                .legs
                .iter()
                .map(|l| compose(&FinSets, &into, l))
                .collect(),
        )
    } else {
        let test = rng.size(3);
        let family = diagram
            .objects()
            .iter()
            .map(|&d| {
                if d == 0 {
                    FinMap::new(0, 0, Vec::new()).unwrap()
                } else {
                    rng.map(test, d)
                }
            })
            .collect();
        (test, family)
    }
}

/// A cocone under `diagram`, through the colimit or random.
fn random_cofamily(
    diagram: &DiagramOf<FinSets>,
    colimit: &ConeOf<FinSets>,
    rng: &mut Rng,
) -> (usize, Vec<FinMap>) {
    let test = 1 + rng.size(3);
    if rng.coin(2) {
        let out = rng.map(colimit.vertex, test);
        let test = out.range();
        (
            test,
            colimit
                .legs
                .iter()
                .map(|l| compose(&FinSets, l, &out))
                .collect(),
        )
    } else {
        (
            test,
            diagram
                .objects()
                .iter()
                .map(|&d| rng.map(d, test))
                .collect(),
        )
    }
}

// Comparisons.

/// Limits and colimits of random diagrams of finite sets (the limits now
/// computed directly), with their universal morphisms on random families.
#[test]
fn diagrams_of_finite_sets() {
    let mut rng = Rng(1);
    // Limits with edges and elements, and nonempty cones factored through
    // them.
    let (mut limits, mut factored) = (0, 0);
    for round in 0..1500 {
        let diagram = if round % 5 == 0 {
            random_set_diagram(&mut rng, 6, 3, 8)
        } else {
            random_set_diagram(&mut rng, 4, 4, 5)
        };
        let limit = FinSets.limit(&diagram);
        same(limit.clone(), reference::limit(&FinSets, &diagram));
        let limit = limit.unwrap();
        limits += usize::from(limit.vertex > 0 && !diagram.morphisms().is_empty());
        for _ in 0..3 {
            let (test, tau) = random_family(&diagram, &limit, &mut rng);
            let u = FinSets.universal_morphism_into_limit(&diagram, &limit, &test, &tau);
            factored += usize::from(u.is_ok() && test > 0 && !diagram.morphisms().is_empty());
            same(
                u,
                reference::into_limit(&FinSets, &diagram, &limit, &test, &tau),
            );
        }
        let colimit = FinSets.colimit(&diagram);
        same(colimit.clone(), reference::colimit(&FinSets, &diagram));
        let colimit = colimit.unwrap();
        for _ in 0..2 {
            let (test, tau) = random_cofamily(&diagram, &colimit, &mut rng);
            same(
                FinSets.universal_morphism_from_colimit(&diagram, &colimit, &test, &tau),
                reference::from_colimit(&FinSets, &diagram, &colimit, &test, &tau),
            );
        }
        assert_eq!(
            diagram.is_cone(&FinSets, &limit.legs),
            reference::is_cone(&diagram, &FinSets, &limit.legs)
        );
    }
    met(&[
        ("Ok(Cone", 2000),
        ("Ok(FinMap", 3000),
        ("Err(NotACone", 1000),
    ]);
    assert!(
        limits > 400 && factored > 400,
        "{limits} limits, {factored} cones"
    );
}

/// The errors of a limit of finite sets: too large products (of the
/// objects, or of the targets of the edges, which the derivation built), in
/// the same cases as the derivation.
#[test]
fn limits_of_finite_sets_too_large() {
    let big = 70_000;
    let cases = [
        // The product of the objects.
        (vec![big, big], vec![(0, 1)]),
        // Fits, but three loops make the product of their targets `big³`.
        (vec![big], vec![(0, 0), (0, 0), (0, 0)]),
        // An empty object: the product is empty, but not that of the
        // targets.
        (vec![0, big, big], vec![(1, 1), (2, 2), (0, 1)]),
        // An empty target: both are empty.
        (vec![0, big, big], vec![(0, 0), (1, 1), (2, 2)]),
    ];
    for (objects, edges) in cases {
        let morphisms = edges
            .iter()
            .map(|&(s, t)| (s, FinSets.identity_morphism(&objects[s]), t))
            .filter(|(_, f, t)| f.range() == objects[*t])
            .collect();
        let diagram = Diagram::new(&FinSets, objects, morphisms).unwrap();
        let limit = FinSets.limit(&diagram);
        same(limit.clone(), reference::limit(&FinSets, &diagram));
        if let Ok(limit) = limit {
            let tau = limit.legs.clone();
            same(
                FinSets.universal_morphism_into_limit(&diagram, &limit, &limit.vertex, &tau),
                reference::into_limit(&FinSets, &diagram, &limit, &limit.vertex, &tau),
            );
        }
    }
    met(&[("Err(TooLarge", 3), ("Ok(Cone", 1)]);
}

/// Limits and colimits of random diagrams of matrices (the defaults).
#[test]
fn diagrams_of_matrices() {
    let mut rng = Rng(2);
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        for _ in 0..60 {
            let n = rng.size(3);
            let dims: Vec<usize> = (0..n).map(|_| rng.size(3)).collect();
            let morphisms: Vec<(usize, Matrix, usize)> = if n == 0 {
                Vec::new()
            } else {
                (0..rng.size(3))
                    .map(|_| {
                        let (s, t) = (rng.below(n) as usize, rng.below(n) as usize);
                        (s, rng.matrix(&m, dims[s], dims[t]), t)
                    })
                    .collect()
            };
            let diagram = Diagram::new(&m, dims, morphisms).unwrap();
            let limit = m.limit(&diagram);
            same(limit.clone(), reference::limit(&m, &diagram));
            let limit = limit.unwrap();
            let test = rng.size(2);
            let into = rng.matrix(&m, test, limit.vertex);
            let tau: Vec<Matrix> = limit.legs.iter().map(|l| compose(&m, &into, l)).collect();
            same(
                m.universal_morphism_into_limit(&diagram, &limit, &test, &tau),
                reference::into_limit(&m, &diagram, &limit, &test, &tau),
            );
            let wild: Vec<Matrix> = diagram
                .objects()
                .iter()
                .map(|&d| rng.matrix(&m, test, d))
                .collect();
            same(
                m.universal_morphism_into_limit(&diagram, &limit, &test, &wild),
                reference::into_limit(&m, &diagram, &limit, &test, &wild),
            );
            let colimit = m.colimit(&diagram);
            same(colimit.clone(), reference::colimit(&m, &diagram));
            let colimit = colimit.unwrap();
            let out = rng.matrix(&m, colimit.vertex, test);
            let tau: Vec<Matrix> = colimit.legs.iter().map(|l| compose(&m, l, &out)).collect();
            same(
                m.universal_morphism_from_colimit(&diagram, &colimit, &test, &tau),
                reference::from_colimit(&m, &diagram, &colimit, &test, &tau),
            );
        }
    }
    met(&[("Ok(Cone", 300), ("Ok(Matrix", 400), ("Err(NotACone", 30)]);
}

/// Limits and colimits of random cospans and parallel pairs of `C`-sets.
#[test]
fn diagrams_of_csets() {
    let mut rng = Rng(3);
    for (_, k, action) in small_categories() {
        let c = Copresheaves::new(Arc::clone(&k));
        for _ in 0..12 {
            let (a, b, x) = (
                random_cset(&k, action, 2, &mut rng),
                random_cset(&k, action, 2, &mut rng),
                random_cset(&k, action, 3, &mut rng),
            );
            let (Some(f), Some(g), Some(h)) = (
                random_natural(&c, &a, &x, &mut rng),
                random_natural(&c, &b, &x, &mut rng),
                random_natural(&c, &a, &x, &mut rng),
            ) else {
                continue;
            };
            let diagram = Diagram::new(
                &c,
                vec![a.clone(), b.clone(), x.clone()],
                vec![(0, f, 2), (1, g, 2), (0, h, 2)],
            )
            .unwrap();
            let limit = c.limit(&diagram);
            same(limit.clone(), reference::limit(&c, &diagram));
            let limit = limit.unwrap();
            same(
                c.universal_morphism_into_limit(&diagram, &limit, &limit.vertex, &limit.legs),
                reference::into_limit(&c, &diagram, &limit, &limit.vertex, &limit.legs),
            );
            let colimit = c.colimit(&diagram);
            same(colimit.clone(), reference::colimit(&c, &diagram));
            let colimit = colimit.unwrap();
            same(
                c.universal_morphism_from_colimit(
                    &diagram,
                    &colimit,
                    &colimit.vertex,
                    &colimit.legs,
                ),
                reference::from_colimit(&c, &diagram, &colimit, &colimit.vertex, &colimit.legs),
            );
        }
    }
    met(&[("Ok(Cone", 60), ("Ok(NaturalMap", 60)]);
}

/// The functorial operations of finite sets on random inputs: morphisms of
/// diagrams (so that the induced morphism exists), random morphisms (so
/// that it may not), and morphisms with the wrong ends.
#[test]
fn functorial_finite_sets() {
    let mut rng = Rng(4);
    for _ in 0..300 {
        let k = rng.size(3);
        let sizes: Vec<usize> = (0..k).map(|_| rng.size(3)).collect();
        let sizes2: Vec<usize> = sizes
            .iter()
            .map(|&n| if n > 0 { 1 + rng.size(2) } else { rng.size(2) })
            .collect();
        let mut fs: Vec<FinMap> = sizes
            .iter()
            .zip(&sizes2)
            .map(|(&a, &b)| rng.map(a, b))
            .collect();
        if k > 1 && rng.coin(5) {
            fs.swap(0, 1);
        }
        if rng.coin(8) {
            fs.pop();
        }
        // One morphism too few is ill-formed input: the error is of the same
        // kind, its text more precise.
        let (source, range) = (
            FinSets.direct_product(&sizes).unwrap(),
            FinSets.direct_product(&sizes2).unwrap(),
        );
        same_kind(
            FinSets.direct_product_on_morphisms(&source, &fs, &range),
            reference::direct_product_on_morphisms(&FinSets, &source, &fs, &range),
        );
        let (cosource, corange) = (
            FinSets.coproduct(&sizes).unwrap(),
            FinSets.coproduct(&sizes2).unwrap(),
        );
        same_kind(
            FinSets.coproduct_on_morphisms(&cosource, &fs, &corange),
            reference::coproduct_on_morphisms(&FinSets, &cosource, &fs, &corange),
        );

        // Equalizers and coequalizers.
        let (a, a2, b) = (rng.size(4), 1 + rng.size(3), 1 + rng.size(2));
        let mu = rng.map(a, a2);
        let range = [rng.coarse(a2, b), rng.coarse(a2, b)];
        let source = if rng.coin(3) {
            [rng.coarse(a, b), rng.coarse(a, b)]
        } else {
            [
                compose(&FinSets, &mu, &range[0]),
                compose(&FinSets, &mu, &range[1]),
            ]
        };
        let (eq, eq2) = (
            FinSets.equalizer(&source).unwrap(),
            FinSets.equalizer(&range).unwrap(),
        );
        let wild = if rng.coin(6) {
            rng.map(a2, a2)
        } else {
            mu.clone()
        };
        same(
            FinSets.equalizer_functorial((&source, &eq), &wild, (&range, &eq2)),
            reference::equalizer_functorial(&FinSets, (&source, &eq), &wild, (&range, &eq2)),
        );
        let (x, y, y2) = (rng.size(3), 1 + rng.size(3), 1 + rng.size(3));
        let nu = rng.map(y, y2);
        let cosource = [rng.coarse(x, y), rng.coarse(x, y)];
        let corange = if rng.coin(3) {
            [rng.map(x, y2), rng.map(x, y2)]
        } else {
            [
                compose(&FinSets, &cosource[0], &nu),
                compose(&FinSets, &cosource[1], &nu),
            ]
        };
        let (q, q2) = (
            FinSets.coequalizer(&cosource).unwrap(),
            FinSets.coequalizer(&corange).unwrap(),
        );
        same(
            FinSets.coequalizer_functorial((&cosource, &q), &nu, (&corange, &q2)),
            reference::coequalizer_functorial(&FinSets, (&cosource, &q), &nu, (&corange, &q2)),
        );

        // Fiber products and pushouts.
        let (c1, c2) = (rng.size(3), rng.size(3));
        let mus = [rng.map(c1, a2), rng.map(c2, a2)];
        let cospan2 = [rng.coarse(a2, b), rng.coarse(a2, b)];
        let cospan = if rng.coin(3) {
            [rng.map(c1, b), rng.map(c2, b)]
        } else {
            [
                compose(&FinSets, &mus[0], &cospan2[0]),
                compose(&FinSets, &mus[1], &cospan2[1]),
            ]
        };
        let (p, p2) = (
            FinSets.fiber_product(&cospan).unwrap(),
            FinSets.fiber_product(&cospan2).unwrap(),
        );
        same(
            FinSets.fiber_product_functorial((&cospan, &p), &mus, (&cospan2, &p2)),
            reference::fiber_product_functorial(&FinSets, (&cospan, &p), &mus, (&cospan2, &p2)),
        );
        let span = [rng.map(x, y), rng.map(x, c1.max(usize::from(x > 0)))];
        let d2 = 1 + rng.size(2);
        let nus = [rng.map(y, y2), rng.map(span[1].range(), d2)];
        let span2 = if rng.coin(3) {
            [rng.map(x, y2), rng.map(x, nus[1].range())]
        } else {
            [
                compose(&FinSets, &span[0], &nus[0]),
                compose(&FinSets, &span[1], &nus[1]),
            ]
        };
        let (s, s2) = (
            FinSets.pushout(&span).unwrap(),
            FinSets.pushout(&span2).unwrap(),
        );
        same(
            FinSets.pushout_functorial((&span, &s), &nus, (&span2, &s2)),
            reference::pushout_functorial(&FinSets, (&span, &s), &nus, (&span2, &s2)),
        );
    }
    met(&[
        ("Ok(FinMap", 1000),
        ("Err(NotACone", 50),
        ("Err(NotADiagram", 40),
        ("Err(WrongLength", 30),
    ]);
}

/// The functorial operations of matrices: products and coproducts (the
/// direct sums), equalizers, direct sums, kernels and cokernels.
#[test]
fn functorial_matrices() {
    let mut rng = Rng(5);
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        for _ in 0..60 {
            let k = rng.size(3);
            let dims: Vec<usize> = (0..k).map(|_| rng.size(3)).collect();
            let dims2: Vec<usize> = (0..k).map(|_| rng.size(3)).collect();
            let fs: Vec<Matrix> = dims
                .iter()
                .zip(&dims2)
                .map(|(&a, &b)| rng.matrix(&m, a, b))
                .collect();
            let (source, range) = (
                m.direct_product(&dims).unwrap(),
                m.direct_product(&dims2).unwrap(),
            );
            same(
                m.direct_product_on_morphisms(&source, &fs, &range),
                reference::direct_product_on_morphisms(&m, &source, &fs, &range),
            );
            let (cosource, corange) = (m.coproduct(&dims).unwrap(), m.coproduct(&dims2).unwrap());
            same(
                m.coproduct_on_morphisms(&cosource, &fs, &corange),
                reference::coproduct_on_morphisms(&m, &cosource, &fs, &corange),
            );
            let (sum, sum2) = (m.direct_sum(&dims).unwrap(), m.direct_sum(&dims2).unwrap());
            same(
                m.direct_sum_functorial(&sum, &fs, &sum2),
                reference::direct_sum_functorial(&m, &sum, &fs, &sum2),
            );
            // Kernels: `f = mu ; f'` (so that `mu` induces), or random `f`.
            let (a, a2, b) = (rng.size(3), rng.size(3), rng.size(3));
            let mu = rng.matrix(&m, a, a2);
            let f2 = rng.matrix(&m, a2, b);
            let f = if rng.coin(3) {
                rng.matrix(&m, a, b)
            } else {
                compose(&m, &mu, &f2)
            };
            let (ker, ker2) = (m.kernel(&f).unwrap(), m.kernel(&f2).unwrap());
            same(
                m.kernel_object_functorial((&f, &ker), &mu, (&f2, &ker2)),
                reference::kernel_object_functorial(&m, (&f, &ker), &mu, (&f2, &ker2)),
            );
            let nu = rng.matrix(&m, b, a);
            let g2 = if rng.coin(3) {
                rng.matrix(&m, a, a)
            } else {
                compose(&m, &f, &nu)
            };
            let (coker, coker2) = (m.cokernel(&f).unwrap(), m.cokernel(&g2).unwrap());
            same(
                m.cokernel_object_functorial((&f, &coker), &nu, (&g2, &coker2)),
                reference::cokernel_object_functorial(&m, (&f, &coker), &nu, (&g2, &coker2)),
            );
            // Equalizers of parallel pairs, `mu` from the first source.
            let pair2 = [rng.matrix(&m, a2, b), rng.matrix(&m, a2, b)];
            let pair = [compose(&m, &mu, &pair2[0]), compose(&m, &mu, &pair2[1])];
            let (eq, eq2) = (m.equalizer(&pair).unwrap(), m.equalizer(&pair2).unwrap());
            same(
                m.equalizer_functorial((&pair, &eq), &mu, (&pair2, &eq2)),
                reference::equalizer_functorial(&m, (&pair, &eq), &mu, (&pair2, &eq2)),
            );
        }
    }
    met(&[("Ok(Matrix", 800), ("Err(NotACone", 10)]);
}

/// The functorial operations of `C`-sets and of a finite lattice.
#[test]
fn functorial_csets_and_finite_categories() {
    let mut rng = Rng(6);
    for (_, k, action) in small_categories() {
        let c = Copresheaves::new(Arc::clone(&k));
        for _ in 0..12 {
            let xs: Vec<CSet> = (0..2)
                .map(|_| random_cset(&k, action, 2, &mut rng))
                .collect();
            let ys: Vec<CSet> = (0..2)
                .map(|_| random_cset(&k, action, 2, &mut rng))
                .collect();
            let fs: Option<Vec<NaturalMap>> = xs
                .iter()
                .zip(&ys)
                .map(|(x, y)| random_natural(&c, x, y, &mut rng))
                .collect();
            let Some(fs) = fs else { continue };
            let (source, range) = (
                c.direct_product(&xs).unwrap(),
                c.direct_product(&ys).unwrap(),
            );
            same(
                c.direct_product_on_morphisms(&source, &fs, &range),
                reference::direct_product_on_morphisms(&c, &source, &fs, &range),
            );
            let (cosource, corange) = (c.coproduct(&xs).unwrap(), c.coproduct(&ys).unwrap());
            same(
                c.coproduct_on_morphisms(&cosource, &fs, &corange),
                reference::coproduct_on_morphisms(&c, &cosource, &fs, &corange),
            );
            let Some(g) = random_natural(&c, &xs[0], &ys[0], &mut rng) else {
                continue;
            };
            let pair = [fs[0].clone(), g];
            let eq = c.equalizer(&pair).unwrap();
            let id = c.identity_morphism(&xs[0]);
            same(
                c.equalizer_functorial((&pair, &eq), &id, (&pair, &eq)),
                reference::equalizer_functorial(&c, (&pair, &eq), &id, (&pair, &eq)),
            );
            let q = c.coequalizer(&pair).unwrap();
            let id = c.identity_morphism(&ys[0]);
            same(
                c.coequalizer_functorial((&pair, &q), &id, (&pair, &q)),
                reference::coequalizer_functorial(&c, (&pair, &q), &id, (&pair, &q)),
            );
        }
    }
    // Divisibility on 1, 2, 3, 6: products are gcds, coproducts lcms.
    let lattice = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(4, |a, b| {
            [1, 2, 3, 6][b as usize] % [1, 2, 3, 6][a as usize] == 0
        })
        .unwrap(),
    ));
    let n = lattice.category().morphism_count() as u32;
    for f in 0..n {
        for g in 0..n {
            let (a, b) = (lattice.source(&f), lattice.source(&g));
            let (a2, b2) = (lattice.range(&f), lattice.range(&g));
            let (source, range) = (
                lattice.direct_product(&[a, b]).unwrap(),
                lattice.direct_product(&[a2, b2]).unwrap(),
            );
            same(
                lattice.direct_product_on_morphisms(&source, &[f, g], &range),
                reference::direct_product_on_morphisms(&lattice, &source, &[f, g], &range),
            );
            let (cosource, corange) = (
                lattice.coproduct(&[a, b]).unwrap(),
                lattice.coproduct(&[a2, b2]).unwrap(),
            );
            same(
                lattice.coproduct_on_morphisms(&cosource, &[f, g], &corange),
                reference::coproduct_on_morphisms(&lattice, &cosource, &[f, g], &corange),
            );
            // With the cones in the wrong order.
            same(
                lattice.direct_product_on_morphisms(&source, &[g, f], &range),
                reference::direct_product_on_morphisms(&lattice, &source, &[g, f], &range),
            );
        }
    }
    met(&[("Ok(NaturalMap", 80), ("Ok(", 200), ("Err(NotADiagram", 40)]);
}

/// A cartesian closed category with only the required operations, those
/// of finite sets: `exponential_on_morphisms` is the default derivation.
struct DerivedSets;

impl Category for DerivedSets {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        FinSets.source(f)
    }
    fn range(&self, f: &FinMap) -> usize {
        FinSets.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> FinMap {
        FinSets.identity_morphism(a)
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        FinSets.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &FinMap, g: &FinMap) -> bool {
        FinSets.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        FinSets.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        FinSets.is_well_defined_morphism(f)
    }
}
impl HasDirectProducts for DerivedSets {
    fn direct_product(&self, factors: &[usize]) -> Result<ConeOf<Self>> {
        FinSets.direct_product(factors)
    }
    fn universal_morphism_into_direct_product(
        &self,
        product: &ConeOf<Self>,
        test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        FinSets.universal_morphism_into_direct_product(product, test, tau)
    }
}
impl CartesianClosed for DerivedSets {
    fn exponential(&self, a: &usize, b: &usize) -> Result<usize> {
        FinSets.exponential(a, b)
    }
    fn evaluation(&self, a: &usize, b: &usize) -> Result<FinMap> {
        FinSets.evaluation(a, b)
    }
    fn cartesian_lambda(&self, product: &ConeOf<Self>, b: &usize, f: &FinMap) -> Result<FinMap> {
        FinSets.cartesian_lambda(product, b, f)
    }
}

/// The exponential on morphisms of finite sets (now built digit by digit)
/// against the odometer of 334e07c and against the default derivation, and
/// so the homomorphism structure of finite sets.
#[test]
fn exponentials_on_morphisms() {
    let mut rng = Rng(7);
    for _ in 0..400 {
        let (a2, a, b, b2) = (rng.size(4), rng.size(4), rng.size(4), rng.size(4));
        let alpha = rng.map(a2, a);
        let beta = rng.map(b, b2);
        let direct = FinSets.exponential_on_morphisms(&alpha, &beta);
        same(
            direct.clone(),
            reference::exponential_on_morphisms_sets(&alpha, &beta),
        );
        same(
            direct.clone(),
            FinSets.hom_structure_on_morphisms(&alpha, &beta),
        );
        if FinSets
            .exponential(&alpha.range(), &beta.source())
            .unwrap_or(LIMIT)
            < 300
        {
            same(
                direct.clone(),
                DerivedSets.exponential_on_morphisms(&alpha, &beta),
            );
            same(
                DerivedSets.exponential_on_morphisms(&alpha, &beta),
                reference::exponential_on_morphisms_derived(&DerivedSets, &alpha, &beta),
            );
        }
    }
    // Large and too large.
    for (a2, a, b, b2) in [
        (9, 7, 4, 8),
        (30, 2, 3, 2),
        (33, 1, 2, 2),
        (2, 33, 2, 2),
        (5, 0, 0, 3),
    ] {
        let alpha = rng.map(a2, a);
        let beta = rng.map(b, b2);
        same(
            FinSets.exponential_on_morphisms(&alpha, &beta),
            reference::exponential_on_morphisms_sets(&alpha, &beta),
        );
    }
    met(&[("Ok(FinMap", 1000), ("Err(TooLarge", 2)]);
}

/// The homomorphism structures of finite sets and matrices, and the lifts
/// derived from them.
#[test]
fn hom_structures_of_sets_and_matrices() {
    let mut rng = Rng(8);
    for _ in 0..200 {
        let (a, b, c) = (rng.size(3), rng.size(3), rng.size(3));
        let (alpha, beta) = (rng.map(a, c), rng.map(b, c));
        same(
            derived::lift(&FinSets, &alpha, &beta),
            reference::derived_lift(&FinSets, &alpha, &beta),
        );
        let (alpha, beta) = (rng.map(a, c), rng.map(a, b));
        same(
            derived::colift(&FinSets, &alpha, &beta),
            reference::derived_colift(&FinSets, &alpha, &beta),
        );
    }
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        for _ in 0..80 {
            let dims: Vec<usize> = (0..4).map(|_| rng.size(3)).collect();
            let alpha = rng.matrix(&m, dims[0], dims[1]);
            let beta = rng.matrix(&m, dims[2], dims[3]);
            same(
                m.hom_structure_on_morphisms(&alpha, &beta),
                m.kronecker(&alpha.transpose(), &beta),
            );
            let f = rng.matrix(&m, dims[0], dims[2]);
            let x = m.interpret_morphism(&f).unwrap();
            same(
                m.interpret_as_morphism(&dims[0], &dims[2], &x),
                reference::matrix_interpret_as(&m, dims[0], dims[2], &x),
            );
            // `x` read with the wrong shape.
            same(
                m.interpret_as_morphism(&dims[1], &dims[3], &x),
                reference::matrix_interpret_as(&m, dims[1], dims[3], &x),
            );
            let (alpha, beta) = (
                rng.matrix(&m, dims[0], dims[2]),
                rng.matrix(&m, dims[1], dims[2]),
            );
            same(
                derived::lift(&m, &alpha, &beta),
                reference::derived_lift(&m, &alpha, &beta),
            );
            let (alpha, beta) = (
                rng.matrix(&m, dims[0], dims[2]),
                rng.matrix(&m, dims[0], dims[1]),
            );
            same(
                derived::colift(&m, &alpha, &beta),
                reference::derived_colift(&m, &alpha, &beta),
            );
        }
    }
    met(&[
        ("Ok(Some", 400),
        ("Ok(None", 150),
        ("Ok(Matrix", 400),
        ("Err(NotADiagram", 100),
    ]);
}

/// Finite categories: the structure on every pair of morphisms against the
/// listing, the lifts and colifts (now read from the table) against the
/// derivation through the listing, also by listing.
#[test]
fn hom_structures_of_finite_categories() {
    let mut rng = Rng(9);
    for k in finite_categories(&mut rng) {
        let n = k.category().morphism_count() as u32;
        let listing = ByListing::new(k.clone(), LIMIT);
        for alpha in 0..n {
            for beta in 0..n {
                same(
                    k.hom_structure_on_morphisms(&alpha, &beta),
                    reference::listing_hom_on_morphisms(&k, LIMIT, &alpha, &beta),
                );
                same(
                    listing.hom_structure_on_morphisms(&alpha, &beta),
                    reference::listing_hom_on_morphisms(&k, LIMIT, &alpha, &beta),
                );
                if k.range(&alpha) == k.range(&beta) {
                    let old = reference::listing_lift(&k, LIMIT, &alpha, &beta);
                    same(k.lift(&alpha, &beta), old.clone());
                    same(listing.lift(&alpha, &beta), old.clone());
                    same(derived::lift(&k, &alpha, &beta), old);
                } else {
                    same(k.lift(&alpha, &beta), Err(Error::NotADiagram));
                }
                if k.source(&alpha) == k.source(&beta) {
                    let old = reference::listing_colift(&k, LIMIT, &alpha, &beta);
                    same(k.colift(&alpha, &beta), old.clone());
                    same(listing.colift(&alpha, &beta), old.clone());
                    same(derived::colift(&k, &alpha, &beta), old);
                } else {
                    same(k.colift(&alpha, &beta), Err(Error::NotADiagram));
                }
            }
            same(
                listing.interpret_morphism(&alpha),
                reference::listing_interpret(&k, LIMIT, &alpha),
            );
        }
    }
    met(&[
        ("Ok(Some", 800),
        ("Ok(None", 500),
        ("Ok(FinMap", 800),
        ("Err(NotADiagram", 300),
    ]);
}

/// `C`-sets by listing: the structure, the interpretations and the lifts
/// against the derivation through the listing; with a small limit, the
/// same errors where a hom-set is too large.
#[test]
fn hom_structures_by_listing() {
    let mut rng = Rng(10);
    for (_, k, action) in small_categories() {
        let c = Copresheaves::new(Arc::clone(&k));
        for limit in [LIMIT, 3] {
            let listing = ByListing::new(c.clone(), limit);
            for _ in 0..8 {
                let xs: Vec<CSet> = (0..3)
                    .map(|_| random_cset(&k, action, 2, &mut rng))
                    .collect();
                for x in &xs {
                    for y in &xs {
                        same(
                            listing.hom_structure_on_objects(x, y),
                            c.morphisms(x, y, limit).map(|l| l.len()),
                        );
                    }
                }
                let (a, b, t) = (&xs[0], &xs[1], &xs[2]);
                let (Some(alpha), Some(beta)) = (
                    random_natural(&c, a, t, &mut rng),
                    random_natural(&c, b, t, &mut rng),
                ) else {
                    continue;
                };
                same(
                    listing.lift(&alpha, &beta),
                    reference::listing_lift(&c, limit, &alpha, &beta),
                );
                same(
                    derived::lift(&listing, &alpha, &beta),
                    reference::listing_lift(&c, limit, &alpha, &beta),
                );
                same(
                    listing.interpret_morphism(&alpha),
                    reference::listing_interpret(&c, limit, &alpha),
                );
                if let Ok(x) = reference::listing_interpret(&c, LIMIT, &alpha) {
                    same(
                        listing.interpret_as_morphism(a, t, &x),
                        reference::listing_interpret_as(&c, limit, a, t, &x),
                    );
                }
                if let Some(gamma) = random_natural(&c, a, b, &mut rng) {
                    same(
                        listing.colift(&alpha, &gamma),
                        reference::listing_colift(&c, limit, &alpha, &gamma),
                    );
                    same(
                        derived::colift(&listing, &alpha, &gamma),
                        reference::listing_colift(&c, limit, &alpha, &gamma),
                    );
                    same(
                        listing.hom_structure_on_morphisms(&gamma, &beta),
                        reference::listing_hom_on_morphisms(&c, limit, &gamma, &beta),
                    );
                }
                let id = c.identity_morphism(t);
                same(
                    listing.hom_structure_on_morphisms(&alpha, &id),
                    reference::listing_hom_on_morphisms(&c, limit, &alpha, &id),
                );
                let id = c.identity_morphism(a);
                same(
                    listing.hom_structure_on_morphisms(&id, &alpha),
                    reference::listing_hom_on_morphisms(&c, limit, &id, &alpha),
                );
            }
        }
    }
    // Finite sets and matrices by listing.
    let sets = ByListing::new(FinSets, LIMIT);
    for a in 0..3 {
        for b in 0..3 {
            for t in 0..3 {
                for alpha in FinSets.morphisms(&a, &t, LIMIT).unwrap() {
                    for beta in FinSets.morphisms(&b, &t, LIMIT).unwrap() {
                        same(
                            sets.lift(&alpha, &beta),
                            reference::listing_lift(&FinSets, LIMIT, &alpha, &beta),
                        );
                    }
                    for beta in FinSets.morphisms(&a, &b, LIMIT).unwrap() {
                        same(
                            sets.colift(&alpha, &beta),
                            reference::listing_colift(&FinSets, LIMIT, &alpha, &beta),
                        );
                    }
                }
            }
        }
    }
    let m = MatrixCategory::new(2).unwrap();
    let matrices = ByListing::new(m, LIMIT);
    for (a, b, t) in [(1, 2, 1), (2, 1, 2), (1, 1, 2), (2, 2, 1), (0, 1, 2)] {
        for alpha in m.morphisms(&a, &t, LIMIT).unwrap() {
            for beta in m.morphisms(&b, &t, LIMIT).unwrap().iter().step_by(3) {
                same(
                    matrices.lift(&alpha, beta),
                    reference::listing_lift(&m, LIMIT, &alpha, beta),
                );
            }
        }
    }
    met(&[
        ("Ok(Some", 150),
        ("Ok(None", 80),
        ("Err(LimitExceeded", 40),
        ("Ok(NaturalMap", 30),
    ]);
}

// Ill-formed input.

/// Out-of-range indices of a finite category, which panicked in the lifts
/// (by the homomorphism structure, directly or by listing) and in the
/// construction of a diagram.
#[test]
fn finite_category_indices_out_of_range() {
    let k = FiniteCategory::new(Arc::new(
        ValidatedFinCat::preorder(3, |a, b| a <= b).unwrap(),
    ));
    let bad = k.category().morphism_count() as u32 + 5;
    let listing = ByListing::new(k.clone(), LIMIT);
    let not = Error::NotWellDefined("morphism");
    for (alpha, beta) in [(bad, 0), (0, bad), (bad, bad)] {
        assert_eq!(k.lift(&alpha, &beta), Err(not.clone()));
        assert_eq!(k.colift(&alpha, &beta), Err(not.clone()));
        assert_eq!(derived::lift(&k, &alpha, &beta), Err(not.clone()));
        assert_eq!(derived::colift(&k, &alpha, &beta), Err(not.clone()));
        assert_eq!(listing.lift(&alpha, &beta), Err(not.clone()));
        assert_eq!(listing.colift(&alpha, &beta), Err(not.clone()));
        assert_eq!(
            listing.hom_structure_on_morphisms(&alpha, &beta),
            Err(not.clone())
        );
        assert_eq!(
            k.hom_structure_on_morphisms(&alpha, &beta),
            Err(not.clone())
        );
    }
    assert_eq!(listing.interpret_morphism(&bad), Err(not.clone()));
    assert_eq!(
        Diagram::new(&k, vec![0, 1], vec![(0, bad, 1)]),
        Err(Error::NotWellDefined("morphism of a diagram"))
    );
    assert_eq!(
        Diagram::new(&k, vec![0, 7], Vec::new()),
        Err(Error::NotWellDefined("object of a diagram"))
    );
}

/// Matrices of another field: the homomorphism structure reduced their
/// entries mod `p` and answered for other matrices.
#[test]
fn matrices_of_another_field() {
    let (m3, m5) = (
        MatrixCategory::new(3).unwrap(),
        MatrixCategory::new(5).unwrap(),
    );
    let four = m5.matrix(1, 2, vec![4, 1]).unwrap();
    let one = m3.matrix(1, 2, vec![1, 1]).unwrap();
    let out_of_range = Err(Error::OutOfRange {
        what: "matrix entry (not below p)",
        index: 0,
    });
    assert_eq!(m3.hom_structure_on_morphisms(&four, &one), out_of_range);
    assert_eq!(m3.hom_structure_on_morphisms(&one, &four), out_of_range);
    assert_eq!(m3.interpret_morphism(&four), out_of_range);
    let point = m5.matrix(1, 2, vec![4, 0]).unwrap();
    assert_eq!(m3.interpret_as_morphism(&1, &2, &point), out_of_range);
    assert_eq!(
        derived::lift(&m3, &four, &one),
        Err(Error::NotWellDefined("morphism"))
    );
    // `m n` too large for `H(m, n)`, and a point of the wrong shape.
    assert_eq!(
        m3.interpret_as_morphism(&usize::MAX, &2, &one),
        Err(Error::TooLarge)
    );
    assert_eq!(
        m3.interpret_as_morphism(&2, &2, &one),
        Err(Error::NotADiagram)
    );
}

/// The universal morphism into the limit of finite sets given a cone that
/// is not the computed limit: it panicked in debug builds (the embedding
/// out of order) and answered wrongly in release builds.
#[test]
fn finite_sets_limit_cones() {
    let swap = FinMap::new(2, 2, vec![1, 0]).unwrap();
    let id = FinSets.identity_morphism(&2);
    let diagram = Diagram::new(&FinSets, vec![2, 2], vec![(0, swap.clone(), 1)]).unwrap();
    let limit = FinSets.limit(&diagram).unwrap();
    assert_eq!(limit.vertex, 2);
    let tau = [
        FinMap::new(1, 2, vec![0]).unwrap(),
        FinMap::new(1, 2, vec![1]).unwrap(),
    ];
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &limit, &1, &tau),
        Ok(FinMap::new(1, 2, vec![0]).unwrap())
    );
    // The same limit, its elements exchanged: another limit cone, not the
    // computed one.
    let permuted = Cone {
        vertex: 2,
        legs: limit
            .legs
            .iter()
            .map(|l| compose(&FinSets, &swap, l))
            .collect(),
    };
    let not_a_limit = Err(Error::NotWellDefined("limit cone"));
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &permuted, &1, &tau),
        not_a_limit
    );
    // Too few elements, too few legs, legs with the wrong ends.
    let part = Cone {
        vertex: 1,
        legs: vec![
            FinMap::new(1, 2, vec![1]).unwrap(),
            FinMap::new(1, 2, vec![0]).unwrap(),
        ],
    };
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &part, &1, &tau),
        not_a_limit
    );
    let short = Cone {
        vertex: 2,
        legs: vec![id.clone()],
    };
    assert!(matches!(
        FinSets.universal_morphism_into_limit(&diagram, &short, &1, &tau),
        Err(Error::WrongLength {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    let wrong = Cone {
        vertex: 3,
        legs: vec![id.clone(), id.clone()],
    };
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &wrong, &1, &tau),
        not_a_limit
    );
    // A family that is not a cone, or not from the test object.
    assert_eq!(
        FinSets.universal_morphism_into_limit(
            &diagram,
            &limit,
            &1,
            &[tau[0].clone(), tau[0].clone()]
        ),
        Err(Error::NotACone)
    );
    assert_eq!(
        FinSets.universal_morphism_into_limit(&diagram, &limit, &2, &tau),
        Err(Error::NotACone)
    );
    // Objects that are not finite sets of this category.
    assert_eq!(
        Diagram::new(&FinSets, vec![usize::MAX], Vec::new()),
        Err(Error::NotWellDefined("object of a diagram"))
    );
}

/// Empty diagrams, empty sets and zero objects.
#[test]
fn edge_cases() {
    // The empty diagram: the terminal object, and the unique map into it.
    let empty = Diagram::new(&FinSets, Vec::new(), Vec::new()).unwrap();
    let limit = FinSets.limit(&empty).unwrap();
    assert_eq!(limit.vertex, FinSets.terminal_object().unwrap());
    assert_eq!(
        FinSets.universal_morphism_into_limit(&empty, &limit, &3, &[]),
        Ok(FinMap::new(3, 1, vec![0; 3]).unwrap())
    );
    // An empty vertex with a loop: the limit is empty.
    let loop_on_empty = Diagram::new(
        &FinSets,
        vec![0, 2],
        vec![(0, FinMap::new(0, 0, Vec::new()).unwrap(), 0)],
    )
    .unwrap();
    let limit = FinSets.limit(&loop_on_empty).unwrap();
    assert_eq!(limit.vertex, 0);
    assert_eq!(limit, reference::limit(&FinSets, &loop_on_empty).unwrap());
    // Nullary products and coproducts on morphisms: identities.
    let one = FinSets.direct_product(&[]).unwrap();
    assert_eq!(
        FinSets.direct_product_on_morphisms(&one, &[], &one),
        Ok(FinSets.identity_morphism(&1))
    );
    let zero = FinSets.coproduct(&[]).unwrap();
    assert_eq!(
        FinSets.coproduct_on_morphisms(&zero, &[], &zero),
        Ok(FinSets.identity_morphism(&0))
    );
    // Exponentials of empty sets: `0^0 = 1`, `0^1 = 0`, `B^0 = 1`.
    let e0 = FinMap::new(0, 0, Vec::new()).unwrap();
    assert_eq!(
        FinSets.exponential_on_morphisms(&e0, &e0),
        Ok(FinSets.identity_morphism(&1))
    );
    let into_one = FinMap::new(0, 1, Vec::new()).unwrap();
    assert_eq!(
        FinSets.exponential_on_morphisms(&FinSets.identity_morphism(&1), &e0),
        Ok(FinMap::new(0, 0, Vec::new()).unwrap())
    );
    assert_eq!(
        FinSets.exponential_on_morphisms(&e0, &into_one),
        Ok(FinMap::new(1, 1, vec![0]).unwrap())
    );
    // Matrices with a zero object, over `F_2`: the kernel of `0 → n` and the
    // cokernel of `n → 0`.
    let m = MatrixCategory::new(2).unwrap();
    let f = m.matrix(0, 2, Vec::new()).unwrap();
    let (ker, coker) = (m.kernel(&f).unwrap(), m.cokernel(&f).unwrap());
    let id0 = m.identity_morphism(&0);
    assert_eq!(
        m.kernel_object_functorial((&f, &ker), &id0, (&f, &ker)),
        Ok(m.identity_morphism(&ker.vertex))
    );
    let id2 = m.identity_morphism(&2);
    assert_eq!(
        m.cokernel_object_functorial((&f, &coker), &id2, (&f, &coker)),
        Ok(m.identity_morphism(&coker.vertex))
    );
    let sum = m.direct_sum(&[]).unwrap();
    assert_eq!(
        m.direct_sum_functorial(&sum, &[], &sum),
        Ok(m.identity_morphism(&0))
    );
}

/// The functorial operations given cones with the wrong number of legs or
/// morphisms with the wrong ends.
#[test]
fn functorial_ill_formed() {
    let s = FinSets;
    let f = FinMap::new(3, 2, vec![0, 1, 1]).unwrap();
    let g = FinMap::new(3, 2, vec![0, 1, 0]).unwrap();
    let pair = [f.clone(), g.clone()];
    let eq = s.equalizer(&pair).unwrap();
    let id3 = s.identity_morphism(&3);
    let no_legs = Cone {
        vertex: eq.vertex,
        legs: Vec::new(),
    };
    let two_legs = Cone {
        vertex: eq.vertex,
        legs: vec![eq.legs[0].clone(), eq.legs[0].clone()],
    };
    for bad in [&no_legs, &two_legs] {
        assert!(matches!(
            s.equalizer_functorial((&pair, bad), &id3, (&pair, &eq)),
            Err(Error::WrongLength { expected: 1, .. })
        ));
        assert!(matches!(
            s.equalizer_functorial((&pair, &eq), &id3, (&pair, bad)),
            Err(Error::WrongLength { expected: 1, .. })
        ));
    }
    assert_eq!(
        s.equalizer_functorial((&pair, &eq), &s.identity_morphism(&2), (&pair, &eq)),
        Err(Error::NotADiagram)
    );
    let q = s.coequalizer(&pair).unwrap();
    let id2 = s.identity_morphism(&2);
    let no_legs = Cone {
        vertex: q.vertex,
        legs: Vec::new(),
    };
    assert!(matches!(
        s.coequalizer_functorial((&pair, &no_legs), &id2, (&pair, &q)),
        Err(Error::WrongLength { expected: 1, .. })
    ));
    assert!(matches!(
        s.coequalizer_functorial((&pair, &q), &id2, (&pair, &no_legs)),
        Err(Error::WrongLength { expected: 1, .. })
    ));
    assert_eq!(
        s.coequalizer_functorial((&pair, &q), &id3, (&pair, &q)),
        Err(Error::NotADiagram)
    );
    // Products: one morphism too few, or too many for the range cone.
    let p = s.direct_product(&[2, 3]).unwrap();
    let p1 = s.direct_product(&[2]).unwrap();
    assert!(matches!(
        s.direct_product_on_morphisms(&p, std::slice::from_ref(&id2), &p1),
        Err(Error::WrongLength {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    assert!(matches!(
        s.direct_product_on_morphisms(&p, &[id2.clone(), id3.clone()], &p1),
        Err(Error::WrongLength {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    assert_eq!(
        s.direct_product_on_morphisms(&p, &[id3.clone(), id2.clone()], &p),
        Err(Error::NotADiagram)
    );
    let fp = s.fiber_product(&pair).unwrap();
    assert!(matches!(
        s.fiber_product_functorial((&pair, &fp), std::slice::from_ref(&id3), (&pair, &fp)),
        Err(Error::WrongLength { .. })
    ));
    let po = s.pushout(&[id3.clone(), id3.clone()]).unwrap();
    assert_eq!(
        s.pushout_functorial(
            (&[id3.clone(), id3.clone()], &po),
            &[id2.clone(), id3.clone()],
            (&[id3.clone(), id3.clone()], &po)
        ),
        Err(Error::NotADiagram)
    );

    // Kernels and cokernels over `F_3`: cones with the wrong number of legs,
    // a kernel cone of another morphism, and `mu` with the wrong ends.
    let m = MatrixCategory::new(3).unwrap();
    let a = m.matrix(3, 2, vec![1, 0, 1, 1, 0, 1]).unwrap();
    let b = m.matrix(2, 2, vec![1, 1, 1, 1]).unwrap();
    let (ka, kb) = (m.kernel(&a).unwrap(), m.kernel(&b).unwrap());
    let id = m.identity_morphism(&3);
    let empty = Cone {
        vertex: ka.vertex,
        legs: Vec::new(),
    };
    assert!(matches!(
        m.kernel_object_functorial((&a, &empty), &id, (&a, &ka)),
        Err(Error::WrongLength {
            expected: 1,
            actual: 0,
            ..
        })
    ));
    assert!(matches!(
        m.kernel_object_functorial((&a, &ka), &id, (&a, &empty)),
        Err(Error::WrongLength {
            expected: 1,
            actual: 0,
            ..
        })
    ));
    // The kernel of `b` (into `2`) given as that of `a` (from `3`): it was
    // `NotComposable`.
    assert_eq!(
        m.kernel_object_functorial((&a, &kb), &id, (&a, &ka)),
        Err(Error::NotADiagram)
    );
    assert_eq!(
        m.kernel_object_functorial((&a, &ka), &id, (&a, &kb)),
        Err(Error::NotADiagram)
    );
    assert_eq!(
        m.kernel_object_functorial((&a, &ka), &m.identity_morphism(&2), (&a, &ka)),
        Err(Error::NotADiagram)
    );
    let (ca, cb) = (m.cokernel(&a).unwrap(), m.cokernel(&b).unwrap());
    let id2 = m.identity_morphism(&2);
    let empty = Cone {
        vertex: ca.vertex,
        legs: Vec::new(),
    };
    assert!(matches!(
        m.cokernel_object_functorial((&a, &empty), &id2, (&a, &ca)),
        Err(Error::WrongLength {
            expected: 1,
            actual: 0,
            ..
        })
    ));
    assert!(matches!(
        m.cokernel_object_functorial((&a, &ca), &id2, (&a, &empty)),
        Err(Error::WrongLength {
            expected: 1,
            actual: 0,
            ..
        })
    ));
    let c32 = m.matrix(3, 3, vec![0; 9]).unwrap();
    let c3 = m.cokernel(&c32).unwrap();
    assert_eq!(
        m.cokernel_object_functorial((&a, &c3), &id2, (&a, &ca)),
        Err(Error::NotADiagram)
    );
    assert_eq!(
        m.cokernel_object_functorial((&a, &ca), &id, (&a, &ca)),
        Err(Error::NotADiagram)
    );
    let _ = cb;
    // Direct sums: lengths and ends.
    let sum = m.direct_sum(&[2, 3]).unwrap();
    assert!(matches!(
        m.direct_sum_functorial(&sum, std::slice::from_ref(&id2), &sum),
        Err(Error::WrongLength { .. })
    ));
    assert_eq!(
        m.direct_sum_functorial(&sum, &[id.clone(), id2.clone()], &sum),
        Err(Error::NotADiagram)
    );
}
