//! The monoidal structures and the category constructors against a copy of
//! their 334e07c algorithms (module `old`, on the public API): equal values
//! and errors on pseudo-random valid inputs, and on invalid ones that the
//! old code rejected too; one test per input that is now refused and was
//! not (with what the old code did); and the capabilities added to product
//! and slice categories, checked by definition (category, preadditive,
//! monoidal, braided and closed axioms, universal properties, images,
//! lifts, subobject classifiers and lattices).
use caylex_cap::{
    BraidedMonoidalCategory, CSet, CartesianClosed, CartesianMonoidal, Category,
    ClosedMonoidalCategory, CocartesianMonoidal, Cone, ConeOf, Copresheaves, Diagram, Error,
    FinMap, FinSets, FiniteCategory, FiniteHomSets, Functor, HasCoequalizers, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiberProducts, HasFiniteLimits, HasImages,
    HasInitialObject, HasLifts, HasPushouts, HasSubobjectLattice, HasTerminalObject, HasZeroObject,
    IsomorphismTests, Matrix, MatrixCategory, MonoidalCategory, Opposite, PreAdditive,
    ProductCategory, Result, SliceCategory, SliceForgetful, SliceMorphism, check,
};
use caylex_fincat::{Copresheaf, ValidatedFinCat};
use std::fmt::Debug;
use std::sync::Arc;

const LIMIT: usize = 1 << 16;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as usize
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        let images = (0..source).map(|_| self.below(range) as u32).collect();
        FinMap::new(source, range, images).unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic() as usize;
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p) as u32).collect(),
        )
        .unwrap()
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        (!items.is_empty()).then(|| &items[self.below(items.len())])
    }
}

/// The algorithms of 334e07c, copied onto the public API: the bodies of
/// `monoidal.rs` and of the slice category of `constructions.rs`, with the
/// unchecked construction of a morphism of the slice replaced by the checked
/// [`SliceCategory::morphism`] (equal on the inputs compared).
mod old {
    use super::*;

    type M<C> = <C as Category>::Morphism;
    type O<C> = <C as Category>::Object;

    pub struct Cartesian<'a, C>(pub &'a C);
    impl<C: HasDirectProducts + HasTerminalObject> Cartesian<'_, C> {
        fn product(&self, a: &O<C>, b: &O<C>) -> Result<ConeOf<C>> {
            self.0.direct_product(&[a.clone(), b.clone()])
        }
        fn pair(&self, a: &O<C>, b: &O<C>, test: &O<C>, tau: [M<C>; 2]) -> Result<M<C>> {
            self.0
                .universal_morphism_into_direct_product(&self.product(a, b)?, test, &tau)
        }
        pub fn diagonal(&self, a: &O<C>) -> Result<M<C>> {
            let id = self.0.identity_morphism(a);
            self.pair(a, a, a, [id.clone(), id])
        }
        pub fn delete(&self, a: &O<C>) -> Result<M<C>> {
            self.0
                .universal_morphism_into_terminal_object(&self.0.terminal_object()?, a)
        }
        pub fn tensor(&self, f: &M<C>, g: &M<C>) -> Result<M<C>> {
            let c = self.0;
            let source = self.product(&c.source(f), &c.source(g))?;
            let range = self.product(&c.range(f), &c.range(g))?;
            c.direct_product_on_morphisms(&source, &[f.clone(), g.clone()], &range)
        }
        pub fn associator_left_to_right(&self, a: &O<C>, b: &O<C>, x: &O<C>) -> Result<M<C>> {
            let c = self.0;
            let ab = self.product(a, b)?;
            let whole = self.product(&ab.vertex, x)?;
            let (p, q) = (&whole.legs[0], &whole.legs[1]);
            let to_a = c.pre_compose(p, &ab.legs[0])?;
            let to_b = c.pre_compose(p, &ab.legs[1])?;
            let bx = self.pair(b, x, &whole.vertex, [to_b, q.clone()])?;
            let bx_object = self.product(b, x)?.vertex;
            self.pair(a, &bx_object, &whole.vertex, [to_a, bx])
        }
        pub fn associator_right_to_left(&self, a: &O<C>, b: &O<C>, x: &O<C>) -> Result<M<C>> {
            let c = self.0;
            let bx = self.product(b, x)?;
            let whole = self.product(a, &bx.vertex)?;
            let (p, q) = (&whole.legs[0], &whole.legs[1]);
            let to_b = c.pre_compose(q, &bx.legs[0])?;
            let to_x = c.pre_compose(q, &bx.legs[1])?;
            let ab = self.pair(a, b, &whole.vertex, [p.clone(), to_b])?;
            let ab_object = self.product(a, b)?.vertex;
            self.pair(&ab_object, x, &whole.vertex, [ab, to_x])
        }
        pub fn left_unitor(&self, a: &O<C>) -> Result<M<C>> {
            Ok(self.product(&self.0.terminal_object()?, a)?.legs[1].clone())
        }
        pub fn left_unitor_inverse(&self, a: &O<C>) -> Result<M<C>> {
            let one = self.0.terminal_object()?;
            self.pair(&one, a, a, [self.delete(a)?, self.0.identity_morphism(a)])
        }
        pub fn right_unitor(&self, a: &O<C>) -> Result<M<C>> {
            Ok(self.product(a, &self.0.terminal_object()?)?.legs[0].clone())
        }
        pub fn right_unitor_inverse(&self, a: &O<C>) -> Result<M<C>> {
            let one = self.0.terminal_object()?;
            self.pair(a, &one, a, [self.0.identity_morphism(a), self.delete(a)?])
        }
        pub fn braiding(&self, a: &O<C>, b: &O<C>) -> Result<M<C>> {
            let ab = self.product(a, b)?;
            self.pair(b, a, &ab.vertex, [ab.legs[1].clone(), ab.legs[0].clone()])
        }
    }
    impl<C: CartesianClosed + HasTerminalObject> Cartesian<'_, C> {
        /// The default `internal_hom_to_tensor_product_adjunction`.
        pub fn uncurry(&self, a: &O<C>, b: &O<C>, g: &M<C>) -> Result<M<C>> {
            let lifted = self.tensor(g, &self.0.identity_morphism(a))?;
            self.0.pre_compose(&lifted, &self.0.evaluation(a, b)?)
        }
    }

    pub struct Cocartesian<'a, C>(pub &'a C);
    impl<C: HasCoproducts + HasInitialObject> Cocartesian<'_, C> {
        fn coproduct(&self, a: &O<C>, b: &O<C>) -> Result<ConeOf<C>> {
            self.0.coproduct(&[a.clone(), b.clone()])
        }
        fn copair(&self, a: &O<C>, b: &O<C>, test: &O<C>, tau: [M<C>; 2]) -> Result<M<C>> {
            self.0
                .universal_morphism_from_coproduct(&self.coproduct(a, b)?, test, &tau)
        }
        pub fn codiagonal(&self, a: &O<C>) -> Result<M<C>> {
            let id = self.0.identity_morphism(a);
            self.copair(a, a, a, [id.clone(), id])
        }
        pub fn create(&self, a: &O<C>) -> Result<M<C>> {
            self.0
                .universal_morphism_from_initial_object(&self.0.initial_object()?, a)
        }
        pub fn associator_left_to_right(&self, a: &O<C>, b: &O<C>, x: &O<C>) -> Result<M<C>> {
            let c = self.0;
            let bx = self.coproduct(b, x)?;
            let whole = self.coproduct(a, &bx.vertex)?;
            let (i, j) = (&whole.legs[0], &whole.legs[1]);
            let from_b = c.pre_compose(&bx.legs[0], j)?;
            let from_x = c.pre_compose(&bx.legs[1], j)?;
            let ab = self.copair(a, b, &whole.vertex, [i.clone(), from_b])?;
            let ab_object = self.coproduct(a, b)?.vertex;
            self.copair(&ab_object, x, &whole.vertex, [ab, from_x])
        }
        pub fn associator_right_to_left(&self, a: &O<C>, b: &O<C>, x: &O<C>) -> Result<M<C>> {
            let c = self.0;
            let ab = self.coproduct(a, b)?;
            let whole = self.coproduct(&ab.vertex, x)?;
            let (i, j) = (&whole.legs[0], &whole.legs[1]);
            let from_a = c.pre_compose(&ab.legs[0], i)?;
            let from_b = c.pre_compose(&ab.legs[1], i)?;
            let bx = self.copair(b, x, &whole.vertex, [from_b, j.clone()])?;
            let bx_object = self.coproduct(b, x)?.vertex;
            self.copair(a, &bx_object, &whole.vertex, [from_a, bx])
        }
        pub fn left_unitor(&self, a: &O<C>) -> Result<M<C>> {
            let zero = self.0.initial_object()?;
            self.copair(&zero, a, a, [self.create(a)?, self.0.identity_morphism(a)])
        }
        pub fn left_unitor_inverse(&self, a: &O<C>) -> Result<M<C>> {
            Ok(self.coproduct(&self.0.initial_object()?, a)?.legs[1].clone())
        }
        pub fn right_unitor(&self, a: &O<C>) -> Result<M<C>> {
            let zero = self.0.initial_object()?;
            self.copair(a, &zero, a, [self.0.identity_morphism(a), self.create(a)?])
        }
        pub fn right_unitor_inverse(&self, a: &O<C>) -> Result<M<C>> {
            Ok(self.coproduct(a, &self.0.initial_object()?)?.legs[0].clone())
        }
        pub fn braiding(&self, a: &O<C>, b: &O<C>) -> Result<M<C>> {
            let ba = self.coproduct(b, a)?;
            self.copair(a, b, &ba.vertex, [ba.legs[1].clone(), ba.legs[0].clone()])
        }
    }

    fn times(m: usize, n: usize) -> Result<usize> {
        m.checked_mul(n).ok_or(Error::TooLarge)
    }
    fn permutation(
        c: &MatrixCategory,
        rows: usize,
        cols: usize,
        column: impl Fn(usize) -> usize,
    ) -> Result<Matrix> {
        let mut entries = vec![0u32; times(rows, cols)?];
        for i in 0..rows {
            entries[i * cols + column(i)] = 1;
        }
        c.matrix(rows, cols, entries)
    }
    pub fn kronecker_braiding(c: &MatrixCategory, a: usize, b: usize) -> Result<Matrix> {
        permutation(c, times(a, b)?, times(b, a)?, |r| (r % b) * a + r / b)
    }
    pub fn kronecker_evaluation(c: &MatrixCategory, a: usize, b: usize) -> Result<Matrix> {
        let rows = times(times(a, b)?, a)?;
        let mut entries = vec![0u32; times(rows, b)?];
        for i in 0..a {
            for j in 0..b {
                entries[((i * b + j) * a + i) * b + j] = 1;
            }
        }
        c.matrix(rows, b, entries)
    }
    pub fn kronecker_transpose(
        c: &MatrixCategory,
        x: usize,
        a: usize,
        b: usize,
        f: &Matrix,
    ) -> Result<Matrix> {
        if f.rows() != times(x, a)? || f.cols() != b {
            return Err(Error::NotADiagram);
        }
        c.matrix(x, times(a, b)?, f.entries().to_vec())
    }
    /// The default `internal_hom_to_tensor_product_adjunction`, unchecked.
    pub fn kronecker_uncurry(c: &MatrixCategory, a: usize, b: usize, g: &Matrix) -> Result<Matrix> {
        let lifted = c.kronecker(g, &c.identity_morphism(&a))?;
        c.pre_compose(&lifted, &kronecker_evaluation(c, a, b)?)
    }

    type S<C> = SliceCategory<C>;
    type SM<C> = SliceMorphism<M<C>>;

    fn check_objects<C: Category>(s: &S<C>, objects: &[M<C>]) -> Result<()>
    where
        M<C>: PartialEq,
    {
        if objects.iter().any(|a| !s.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined("object of the slice category"));
        }
        Ok(())
    }
    fn over<C: Category>(s: &S<C>, a: &M<C>, m: M<C>, b: &M<C>) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        s.morphism(a, &m, b)
    }
    fn underlying<C: Category>(morphisms: &[SM<C>]) -> Vec<M<C>> {
        morphisms.iter().map(|f| f.morphism().clone()).collect()
    }

    pub fn morphisms<C: FiniteHomSets>(
        s: &S<C>,
        a: &M<C>,
        b: &M<C>,
        limit: usize,
    ) -> Result<Vec<SM<C>>>
    where
        M<C>: PartialEq,
    {
        check_objects(s, &[a.clone(), b.clone()])?;
        let c = s.category();
        let mut out = Vec::new();
        for m in c.morphisms(&c.source(a), &c.source(b), limit)? {
            if c.is_equal_for_morphisms(&c.pre_compose(&m, b)?, a) {
                out.push(over(s, a, m, b)?);
            }
        }
        Ok(out)
    }
    pub fn direct_product<C: HasFiberProducts>(
        s: &S<C>,
        factors: &[M<C>],
    ) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        check_objects(s, factors)?;
        if factors.is_empty() {
            return Ok(Cone {
                vertex: s.terminal_object()?,
                legs: Vec::new(),
            });
        }
        let c = s.category();
        let pullback = c.fiber_product(factors)?;
        let vertex = c.pre_compose(&pullback.legs[0], &factors[0])?;
        let legs = pullback
            .legs
            .into_iter()
            .zip(factors)
            .map(|(p, a)| over(s, &vertex, p, a))
            .collect::<Result<_>>()?;
        Ok(Cone { vertex, legs })
    }
    pub fn universal_into_direct_product<C: HasFiberProducts>(
        s: &S<C>,
        product: &Cone<M<C>, SM<C>>,
        test: &M<C>,
        tau: &[SM<C>],
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        check_objects(s, std::slice::from_ref(test))?;
        if tau.len() != product.legs.len()
            || tau
                .iter()
                .zip(&product.legs)
                .any(|(t, l)| t.source_object() != test || t.range_object() != l.range_object())
        {
            return Err(Error::NotACone);
        }
        if product.legs.is_empty() {
            return s.universal_morphism_into_terminal_object(&product.vertex, test);
        }
        let c = s.category();
        let factors: Vec<M<C>> = product
            .legs
            .iter()
            .map(|l| l.range_object().clone())
            .collect();
        let pullback = Cone {
            vertex: c.source(&product.vertex),
            legs: underlying::<C>(&product.legs),
        };
        let u =
            c.universal_morphism_into_fiber_product(&factors, &pullback, &underlying::<C>(tau))?;
        over(s, test, u, &product.vertex)
    }
    pub fn equalizer<C: HasEqualizers>(s: &S<C>, morphisms: &[SM<C>]) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !s.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let c = s.category();
        let equalizer = c.equalizer(&underlying::<C>(morphisms))?;
        let e = &equalizer.legs[0];
        let vertex = c.pre_compose(e, first.source_object())?;
        Ok(Cone {
            legs: vec![over(s, &vertex, e.clone(), first.source_object())?],
            vertex,
        })
    }
    pub fn universal_into_equalizer<C: HasEqualizers>(
        s: &S<C>,
        morphisms: &[SM<C>],
        equalizer: &Cone<M<C>, SM<C>>,
        tau: &SM<C>,
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        let leg = equalizer.legs.first().ok_or(Error::NotACone)?;
        if morphisms
            .first()
            .is_some_and(|f| tau.range_object() != f.source_object())
        {
            return Err(Error::NotACone);
        }
        let c = s.category();
        let cone = Cone {
            vertex: c.source(&equalizer.vertex),
            legs: vec![leg.morphism().clone()],
        };
        let u = c.universal_morphism_into_equalizer(
            &underlying::<C>(morphisms),
            &cone,
            tau.morphism(),
        )?;
        over(s, tau.source_object(), u, &equalizer.vertex)
    }
    pub fn fiber_product<C: HasFiberProducts>(
        s: &S<C>,
        diagram: &[SM<C>],
    ) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram
            .iter()
            .any(|f| f.range_object() != first.range_object())
        {
            return Err(Error::NotADiagram);
        }
        let c = s.category();
        let pullback = c.fiber_product(&underlying::<C>(diagram))?;
        let vertex = c.pre_compose(&pullback.legs[0], first.source_object())?;
        let legs = pullback
            .legs
            .into_iter()
            .zip(diagram)
            .map(|(p, f)| over(s, &vertex, p, f.source_object()))
            .collect::<Result<_>>()?;
        Ok(Cone { vertex, legs })
    }
    pub fn universal_into_fiber_product<C: HasFiberProducts>(
        s: &S<C>,
        diagram: &[SM<C>],
        fiber_product: &Cone<M<C>, SM<C>>,
        tau: &[SM<C>],
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        let test = tau
            .first()
            .map(|t| t.source_object().clone())
            .ok_or(Error::NotACone)?;
        if tau.len() != diagram.len()
            || tau
                .iter()
                .zip(diagram)
                .any(|(t, f)| *t.source_object() != test || t.range_object() != f.source_object())
        {
            return Err(Error::NotACone);
        }
        let c = s.category();
        let cone = Cone {
            vertex: c.source(&fiber_product.vertex),
            legs: underlying::<C>(&fiber_product.legs),
        };
        let u = c.universal_morphism_into_fiber_product(
            &underlying::<C>(diagram),
            &cone,
            &underlying::<C>(tau),
        )?;
        over(s, &test, u, &fiber_product.vertex)
    }
    pub fn coproduct<C: HasCoproducts>(s: &S<C>, cofactors: &[M<C>]) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        check_objects(s, cofactors)?;
        let c = s.category();
        let sum = c.coproduct(&cofactors.iter().map(|a| c.source(a)).collect::<Vec<_>>())?;
        let vertex = c.universal_morphism_from_coproduct(&sum, s.base(), cofactors)?;
        let legs = sum
            .legs
            .into_iter()
            .zip(cofactors)
            .map(|(i, a)| over(s, a, i, &vertex))
            .collect::<Result<_>>()?;
        Ok(Cone { vertex, legs })
    }
    pub fn universal_from_coproduct<C: HasCoproducts>(
        s: &S<C>,
        coproduct: &Cone<M<C>, SM<C>>,
        test: &M<C>,
        tau: &[SM<C>],
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        check_objects(s, std::slice::from_ref(test))?;
        if tau.len() != coproduct.legs.len()
            || tau
                .iter()
                .zip(&coproduct.legs)
                .any(|(t, l)| t.range_object() != test || t.source_object() != l.source_object())
        {
            return Err(Error::NotACone);
        }
        let c = s.category();
        let sum = Cone {
            vertex: c.source(&coproduct.vertex),
            legs: underlying::<C>(&coproduct.legs),
        };
        let u =
            c.universal_morphism_from_coproduct(&sum, &c.source(test), &underlying::<C>(tau))?;
        over(s, &coproduct.vertex, u, test)
    }
    pub fn coequalizer<C: HasCoequalizers>(
        s: &S<C>,
        morphisms: &[SM<C>],
    ) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        let first = morphisms.first().ok_or(Error::NotParallel)?;
        if morphisms.iter().any(|f| !s.is_parallel(f, first)) {
            return Err(Error::NotParallel);
        }
        let c = s.category();
        let morphisms = underlying::<C>(morphisms);
        let coequalizer = c.coequalizer(&morphisms)?;
        let vertex =
            c.universal_morphism_from_coequalizer(&morphisms, &coequalizer, first.range_object())?;
        let q = coequalizer.legs.into_iter().next().ok_or(Error::NotACone)?;
        Ok(Cone {
            legs: vec![over(s, first.range_object(), q, &vertex)?],
            vertex,
        })
    }
    pub fn universal_from_coequalizer<C: HasCoequalizers>(
        s: &S<C>,
        morphisms: &[SM<C>],
        coequalizer: &Cone<M<C>, SM<C>>,
        tau: &SM<C>,
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        let leg = coequalizer.legs.first().ok_or(Error::NotACone)?;
        if morphisms
            .first()
            .is_some_and(|f| tau.source_object() != f.range_object())
        {
            return Err(Error::NotACone);
        }
        let c = s.category();
        let cone = Cone {
            vertex: c.source(&coequalizer.vertex),
            legs: vec![leg.morphism().clone()],
        };
        let u = c.universal_morphism_from_coequalizer(
            &underlying::<C>(morphisms),
            &cone,
            tau.morphism(),
        )?;
        over(s, &coequalizer.vertex, u, tau.range_object())
    }
    pub fn pushout<C: HasPushouts>(s: &S<C>, diagram: &[SM<C>]) -> Result<Cone<M<C>, SM<C>>>
    where
        M<C>: PartialEq,
    {
        let first = diagram.first().ok_or(Error::NotADiagram)?;
        if diagram
            .iter()
            .any(|f| f.source_object() != first.source_object())
        {
            return Err(Error::NotADiagram);
        }
        let c = s.category();
        let morphisms = underlying::<C>(diagram);
        let pushout = c.pushout(&morphisms)?;
        let ranges: Vec<M<C>> = diagram.iter().map(|f| f.range_object().clone()).collect();
        let vertex = c.universal_morphism_from_pushout(&morphisms, &pushout, &ranges)?;
        let legs = pushout
            .legs
            .into_iter()
            .zip(&ranges)
            .map(|(i, b)| over(s, b, i, &vertex))
            .collect::<Result<_>>()?;
        Ok(Cone { vertex, legs })
    }
    pub fn universal_from_pushout<C: HasPushouts>(
        s: &S<C>,
        diagram: &[SM<C>],
        pushout: &Cone<M<C>, SM<C>>,
        tau: &[SM<C>],
    ) -> Result<SM<C>>
    where
        M<C>: PartialEq,
    {
        let test = tau
            .first()
            .map(|t| t.range_object().clone())
            .ok_or(Error::NotACone)?;
        if tau.len() != diagram.len()
            || tau
                .iter()
                .zip(diagram)
                .any(|(t, f)| *t.range_object() != test || t.source_object() != f.range_object())
        {
            return Err(Error::NotACone);
        }
        let c = s.category();
        let cone = Cone {
            vertex: c.source(&pushout.vertex),
            legs: underlying::<C>(&pushout.legs),
        };
        let u = c.universal_morphism_from_pushout(
            &underlying::<C>(diagram),
            &cone,
            &underlying::<C>(tau),
        )?;
        over(s, &pushout.vertex, u, &test)
    }
}

/// `new` and `old` agree, values and errors.
fn same<T: PartialEq + Debug>(what: &'static str, new: Result<T>, old: Result<T>) {
    OUTCOMES.with(|o| o.borrow_mut().entry(what).or_default()[usize::from(new.is_ok())] += 1);
    assert_eq!(new, old, "{what}");
}

thread_local! {
    /// How many comparisons of each kind ended in an error and in a value,
    /// on this thread (one test).
    static OUTCOMES: std::cell::RefCell<std::collections::BTreeMap<&'static str, [usize; 2]>> =
        Default::default();
}

/// Checks that every kind of comparison so far met values as well as errors
/// (`errors` too, for the kinds listed), and forgets them.
fn met_both(errors: &[&str]) {
    OUTCOMES.with(|o| {
        for (what, [err, ok]) in std::mem::take(&mut *o.borrow_mut()) {
            assert!(ok > 0, "{what}: no comparison of values");
            assert!(err > 0 || !errors.contains(&what), "{what}: no error");
        }
    });
}

/// The cartesian and cocartesian structures against the old ones on every
/// triple of the objects.
fn compare_cartesian<C>(c: &C, objects: &[C::Object])
where
    C: HasDirectProducts + HasTerminalObject + HasCoproducts + HasInitialObject + Clone,
    C::Morphism: PartialEq,
{
    let (new, old) = (CartesianMonoidal(c.clone()), old::Cartesian(c));
    let (new_sum, old_sum) = (CocartesianMonoidal(c.clone()), old::Cocartesian(c));
    for a in objects {
        same("λ", new.left_unitor(a), old.left_unitor(a));
        same(
            "λ⁻¹",
            new.left_unitor_inverse(a),
            old.left_unitor_inverse(a),
        );
        same("ρ", new.right_unitor(a), old.right_unitor(a));
        same(
            "ρ⁻¹",
            new.right_unitor_inverse(a),
            old.right_unitor_inverse(a),
        );
        same("Δ", new.diagonal(a), old.diagonal(a));
        same("!", new.delete(a), old.delete(a));
        same("+λ", new_sum.left_unitor(a), old_sum.left_unitor(a));
        same(
            "+λ⁻¹",
            new_sum.left_unitor_inverse(a),
            old_sum.left_unitor_inverse(a),
        );
        same("+ρ", new_sum.right_unitor(a), old_sum.right_unitor(a));
        same(
            "+ρ⁻¹",
            new_sum.right_unitor_inverse(a),
            old_sum.right_unitor_inverse(a),
        );
        same("∇", new_sum.codiagonal(a), old_sum.codiagonal(a));
        same("create", new_sum.create(a), old_sum.create(a));
        for b in objects {
            same("σ", new.braiding(a, b), old.braiding(a, b));
            same("+σ", new_sum.braiding(a, b), old_sum.braiding(a, b));
            for x in objects {
                same(
                    "α",
                    new.associator_left_to_right(a, b, x),
                    old.associator_left_to_right(a, b, x),
                );
                same(
                    "α⁻¹",
                    new.associator_right_to_left(a, b, x),
                    old.associator_right_to_left(a, b, x),
                );
                same(
                    "+α",
                    new_sum.associator_left_to_right(a, b, x),
                    old_sum.associator_left_to_right(a, b, x),
                );
                same(
                    "+α⁻¹",
                    new_sum.associator_right_to_left(a, b, x),
                    old_sum.associator_right_to_left(a, b, x),
                );
            }
        }
    }
}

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

fn graph(category: &Arc<ValidatedFinCat>, v: usize, s: Vec<u32>, t: Vec<u32>) -> CSet {
    let e = s.len();
    let maps = vec![(0..e as u32).collect(), (0..v as u32).collect(), s, t];
    Arc::new(Copresheaf::new(Arc::clone(category), vec![e, v], maps).unwrap())
}

#[test]
fn cartesian_structures_agree_with_the_old_ones() {
    compare_cartesian(&FinSets, &[0, 1, 2, 3, 4]);
    compare_cartesian(&Opposite(FinSets), &[0, 1, 2, 3]);
    for p in [2, 3] {
        compare_cartesian(&MatrixCategory::new(p).unwrap(), &[0, 1, 2, 3]);
    }
    let g = graphs();
    compare_cartesian(
        &Copresheaves::new(Arc::clone(&g)),
        &[
            graph(&g, 1, vec![0], vec![0]),
            graph(&g, 2, vec![0, 1], vec![1, 1]),
            graph(&g, 0, vec![], vec![]),
        ],
    );
    compare_cartesian(
        &ProductCategory(FinSets, MatrixCategory::new(2).unwrap()),
        &[(0, 1), (2, 0), (1, 2)],
    );
}

/// The Kronecker braiding, evaluation and both directions of the
/// adjunction against the old ones, on every shape up to 4 and
/// pseudo-random matrices, over `F_2`, `F_3` and `F_5`.
#[test]
fn kronecker_structure_agrees_with_the_old_one() {
    let mut rng = Rng(7);
    for p in [2, 3, 5] {
        let m = MatrixCategory::new(p).unwrap();
        for a in 0..=4 {
            for b in 0..=4 {
                same("σ", m.braiding(&a, &b), old::kronecker_braiding(&m, a, b));
                same(
                    "ev",
                    m.closed_monoidal_evaluation(&a, &b),
                    old::kronecker_evaluation(&m, a, b),
                );
                for x in 0..=4 {
                    let f = rng.matrix(&m, x * a, b);
                    same(
                        "λ",
                        m.tensor_product_to_internal_hom_adjunction(&x, &a, &b, &f),
                        old::kronecker_transpose(&m, x, a, b, &f),
                    );
                    let g = rng.matrix(&m, x, a * b);
                    same(
                        "λ⁻¹",
                        m.internal_hom_to_tensor_product_adjunction(&a, &b, &g),
                        old::kronecker_uncurry(&m, a, b, &g),
                    );
                    // The shapes that the old code rejected too (with `a ≠
                    // 0`, `g ⊗ id_a` and `ev` are not composable).
                    let wrong = rng.matrix(&m, x, a * b + 1);
                    if a > 0 {
                        assert!(old::kronecker_uncurry(&m, a, b, &wrong).is_err());
                        assert_eq!(
                            m.internal_hom_to_tensor_product_adjunction(&a, &b, &wrong),
                            Err(Error::NotADiagram)
                        );
                    }
                    let wrong = rng.matrix(&m, x * a + 1, b);
                    same(
                        "λ of a wrong shape",
                        m.tensor_product_to_internal_hom_adjunction(&x, &a, &b, &wrong),
                        old::kronecker_transpose(&m, x, a, b, &wrong),
                    );
                }
            }
        }
    }
    let m = MatrixCategory::new(2).unwrap();
    assert_eq!(m.braiding(&(1 << 33), &(1 << 33)), Err(Error::TooLarge));
}

/// The cartesian adjunction of finite sets, now by
/// `cartesian_lambda_elimination`, against the old composite `(g × id) ;
/// ev`.
#[test]
fn cartesian_adjunction_agrees_with_the_old_one() {
    let mut rng = Rng(11);
    let sets = CartesianMonoidal(FinSets);
    let old = old::Cartesian(&FinSets);
    for a in 0..=3 {
        for b in 0..=3 {
            let hom = FinSets.exponential(&a, &b).unwrap();
            for x in 0..=3 {
                if hom == 0 && x > 0 {
                    continue;
                }
                for _ in 0..3 {
                    let g = rng.map(x, hom);
                    same(
                        "(g × id) ; ev",
                        sets.internal_hom_to_tensor_product_adjunction(&a, &b, &g),
                        old.uncurry(&a, &b, &g),
                    );
                }
            }
        }
    }
}

/// Pseudo-random diagrams in a slice, from a pool of its objects, and the
/// constructions on them against the old ones: hom-sets, products and
/// coproducts (also empty), equalizers and coequalizers, fiber products and
/// pushouts, with their universal morphisms of families that are cones or
/// not, and the isomorphism tests.
fn compare_slice<C>(s: &SliceCategory<C>, objects: &[C::Morphism], rng: &mut Rng, rounds: usize)
where
    C: FiniteHomSets
        + HasFiberProducts
        + HasEqualizers
        + HasCoproducts
        + HasCoequalizers
        + HasPushouts
        + IsomorphismTests
        + Clone,
    C::Morphism: PartialEq,
{
    let hom = |a: &C::Morphism, b: &C::Morphism| s.morphisms(a, b, LIMIT).unwrap();
    for a in objects {
        for b in objects {
            same(
                "hom-set",
                s.morphisms(a, b, LIMIT),
                old::morphisms(s, a, b, LIMIT),
            );
        }
    }
    let forgetful = SliceForgetful(s.clone());
    let c = s.category();
    for _ in 0..rounds {
        let k = rng.below(4);
        let factors: Vec<_> = (0..k).map(|_| rng.pick(objects).unwrap().clone()).collect();
        let test = rng.pick(objects).unwrap().clone();
        let product = s.direct_product(&factors);
        same("product", product.clone(), old::direct_product(s, &factors));
        if let Ok(product) = &product {
            // Sometimes a member from another object, which is no cone.
            let tau: Option<Vec<_>> = factors
                .iter()
                .map(|f| {
                    let from = if rng.below(6) == 0 {
                        rng.pick(objects).unwrap().clone()
                    } else {
                        test.clone()
                    };
                    rng.pick(&hom(&from, f)).cloned()
                })
                .collect();
            if let Some(tau) = tau {
                same(
                    "into the product",
                    s.universal_morphism_into_direct_product(product, &test, &tau),
                    old::universal_into_direct_product(s, product, &test, &tau),
                );
            }
        }
        let sum = s.coproduct(&factors);
        same("coproduct", sum.clone(), old::coproduct(s, &factors));
        if let Ok(sum) = &sum {
            let tau: Option<Vec<_>> = factors
                .iter()
                .map(|f| {
                    let to = if rng.below(6) == 0 {
                        rng.pick(objects).unwrap().clone()
                    } else {
                        test.clone()
                    };
                    rng.pick(&hom(f, &to)).cloned()
                })
                .collect();
            if let Some(tau) = tau {
                same(
                    "out of the coproduct",
                    s.universal_morphism_from_coproduct(sum, &test, &tau),
                    old::universal_from_coproduct(s, sum, &test, &tau),
                );
            }
        }

        let (a, b) = (
            rng.pick(objects).unwrap().clone(),
            rng.pick(objects).unwrap().clone(),
        );
        let parallel = hom(&a, &b);
        if !parallel.is_empty() {
            let family: Vec<_> = (0..1 + rng.below(3))
                .map(|_| rng.pick(&parallel).unwrap().clone())
                .collect();
            let equalizer = s.equalizer(&family);
            same("equalizer", equalizer.clone(), old::equalizer(s, &family));
            if let (Ok(equalizer), Some(tau)) = (&equalizer, rng.pick(&hom(&test, &a))) {
                same(
                    "into the equalizer",
                    s.universal_morphism_into_equalizer(&family, equalizer, tau),
                    old::universal_into_equalizer(s, &family, equalizer, tau),
                );
            }
            let coequalizer = s.coequalizer(&family);
            same(
                "coequalizer",
                coequalizer.clone(),
                old::coequalizer(s, &family),
            );
            if let (Ok(coequalizer), Some(tau)) = (&coequalizer, rng.pick(&hom(&b, &test))) {
                same(
                    "out of the coequalizer",
                    s.universal_morphism_from_coequalizer(&family, coequalizer, tau),
                    old::universal_from_coequalizer(s, &family, coequalizer, tau),
                );
            }
            let f = rng.pick(&parallel).unwrap();
            same(
                "mono",
                s.is_monomorphism(f),
                c.is_monomorphism(f.morphism()),
            );
            same("epi", s.is_epimorphism(f), c.is_epimorphism(f.morphism()));
            same("iso", s.is_isomorphism(f), c.is_isomorphism(f.morphism()));
            same(
                "inverse",
                s.inverse(f),
                c.inverse(f.morphism())
                    .and_then(|m| s.morphism(f.range_object(), &m, f.source_object())),
            );
            same(
                "forgetful",
                forgetful.apply_morphism(f),
                Ok(f.morphism().clone()),
            );
        }

        let k = 1 + rng.below(3);
        let cospan: Option<Vec<_>> = (0..k)
            .map(|_| {
                let from = rng.pick(objects).unwrap().clone();
                rng.pick(&hom(&from, &b)).cloned()
            })
            .collect();
        if let Some(cospan) = cospan {
            let pullback = s.fiber_product(&cospan);
            same(
                "fiber product",
                pullback.clone(),
                old::fiber_product(s, &cospan),
            );
            let tau: Option<Vec<_>> = cospan
                .iter()
                .map(|f| rng.pick(&hom(&test, f.source_object())).cloned())
                .collect();
            if let (Ok(pullback), Some(tau)) = (&pullback, tau) {
                same(
                    "into the fiber product",
                    s.universal_morphism_into_fiber_product(&cospan, pullback, &tau),
                    old::universal_into_fiber_product(s, &cospan, pullback, &tau),
                );
            }
        }
        let span: Option<Vec<_>> = (0..k)
            .map(|_| {
                let to = rng.pick(objects).unwrap().clone();
                rng.pick(&hom(&a, &to)).cloned()
            })
            .collect();
        if let Some(span) = span {
            let pushout = s.pushout(&span);
            same("pushout", pushout.clone(), old::pushout(s, &span));
            let tau: Option<Vec<_>> = span
                .iter()
                .map(|f| rng.pick(&hom(f.range_object(), &test)).cloned())
                .collect();
            if let (Ok(pushout), Some(tau)) = (&pushout, tau) {
                same(
                    "out of the pushout",
                    s.universal_morphism_from_pushout(&span, pushout, &tau),
                    old::universal_from_pushout(s, &span, pushout, &tau),
                );
            }
        }
    }
}

/// Every map into `x` from a set of at most `n` elements.
fn maps_into(x: usize, n: usize) -> Vec<FinMap> {
    (0..=n)
        .flat_map(|k| FinSets.morphisms(&k, &x, LIMIT).unwrap())
        .collect()
}

#[test]
fn slices_agree_with_the_old_ones() {
    let mut rng = Rng(3);
    for x in 1..=3 {
        let mut objects = maps_into(x, 2);
        objects.extend((0..3).map(|_| rng.map(3, x)));
        compare_slice(&SliceCategory::new(FinSets, x), &objects, &mut rng, 150);
    }
    // The slices of the opposite of the finite sets (the coslices): objects
    // `x → A`.
    for x in 1..=2 {
        let objects: Vec<FinMap> = (0..=3)
            .flat_map(|n| FinSets.morphisms(&x, &n, LIMIT).unwrap())
            .collect();
        compare_slice(
            &SliceCategory::new(Opposite(FinSets), x),
            &objects,
            &mut rng,
            100,
        );
    }
    met_both(&[
        "into the product",
        "out of the coproduct",
        "into the equalizer",
        "out of the coequalizer",
        "into the fiber product",
        "out of the pushout",
        "inverse",
    ]);
}

/// The hom-sets of a product category against the old listing, also with
/// limits that some exceed.
#[test]
fn product_hom_sets_agree_with_the_old_ones() {
    let m = MatrixCategory::new(2).unwrap();
    let c = ProductCategory(FinSets, m);
    let objects = [(0, 0), (1, 1), (2, 1), (1, 2), (3, 0), (0, 3)];
    for a in &objects {
        for b in &objects {
            for limit in [5, 64, LIMIT] {
                let old = (|| {
                    let first = FinSets.morphisms(&a.0, &b.0, limit)?;
                    let second = m.morphisms(&a.1, &b.1, limit)?;
                    if first
                        .len()
                        .checked_mul(second.len())
                        .is_none_or(|n| n > limit)
                    {
                        return Err(Error::LimitExceeded { limit });
                    }
                    Ok(first
                        .iter()
                        .flat_map(|f| second.iter().map(move |g| (f.clone(), g.clone())))
                        .collect::<Vec<_>>())
                })();
                same("hom-set", c.morphisms(a, b, limit), old);
            }
        }
    }
}

// What is refused now, and what the old code did with it.

/// The Kronecker structure with `ClosedMonoidalCategory`'s default
/// inverse of the transpose, which now checks that `g` goes into `[a, b]`.
struct DefaultUncurry(MatrixCategory);

impl Category for DefaultUncurry {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.0.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.0.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.0.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.0.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, _: &usize) -> bool {
        true
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.0.is_well_defined_morphism(f)
    }
}
impl FiniteHomSets for DefaultUncurry {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        self.0.morphisms(a, b, limit)
    }
}
impl MonoidalCategory for DefaultUncurry {
    fn tensor_unit(&self) -> Result<usize> {
        self.0.tensor_unit()
    }
    fn tensor_product_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.0.tensor_product_on_objects(a, b)
    }
    fn tensor_product_on_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.0.tensor_product_on_morphisms(f, g)
    }
    fn associator_left_to_right(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.0.associator_left_to_right(a, b, c)
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<Matrix> {
        self.0.associator_right_to_left(a, b, c)
    }
    fn left_unitor(&self, a: &usize) -> Result<Matrix> {
        self.0.left_unitor(a)
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.0.left_unitor_inverse(a)
    }
    fn right_unitor(&self, a: &usize) -> Result<Matrix> {
        self.0.right_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<Matrix> {
        self.0.right_unitor_inverse(a)
    }
}
impl ClosedMonoidalCategory for DefaultUncurry {
    fn internal_hom_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.0.internal_hom_on_objects(a, b)
    }
    fn closed_monoidal_evaluation(&self, a: &usize, b: &usize) -> Result<Matrix> {
        self.0.closed_monoidal_evaluation(a, b)
    }
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &usize,
        a: &usize,
        b: &usize,
        f: &Matrix,
    ) -> Result<Matrix> {
        self.0.tensor_product_to_internal_hom_adjunction(x, a, b, f)
    }
}

/// `(g ⊗ id_a) ; ev` for `g` not into `[a, b]`: with `a = 0`, `g ⊗ id_0`
/// and `ev` are composable for any `g` (`0 → 0` and `0 → b`), so the old
/// code gave the zero map; with `a ≠ 0` it said `NotComposable`. Now every
/// instance says `NotADiagram`, and the Kronecker one refuses entries of
/// another field, which the old Kronecker product reduced.
#[test]
fn the_adjunction_refuses_a_morphism_not_into_the_internal_hom() {
    let m = MatrixCategory::new(3).unwrap();
    let default = DefaultUncurry(m);
    let g = m.matrix(2, 3, vec![1, 2, 0, 0, 1, 1]).unwrap();
    assert_eq!(
        old::kronecker_uncurry(&m, 0, 4, &g),
        Ok(m.zero_morphism(&0, &4).unwrap())
    );
    assert_eq!(
        m.internal_hom_to_tensor_product_adjunction(&0, &4, &g),
        Err(Error::NotADiagram)
    );
    assert_eq!(
        default.internal_hom_to_tensor_product_adjunction(&0, &4, &g),
        Err(Error::NotADiagram)
    );
    assert_eq!(
        old::kronecker_uncurry(&m, 2, 2, &g),
        Err(Error::NotComposable)
    );
    assert_eq!(
        m.internal_hom_to_tensor_product_adjunction(&2, &2, &g),
        Err(Error::NotADiagram)
    );
    let mut rng = Rng(5);
    for (a, b, x) in [(2, 2, 3), (1, 3, 2), (3, 1, 0), (0, 2, 2)] {
        let g = rng.matrix(&m, x, a * b);
        same(
            "default λ⁻¹",
            default.internal_hom_to_tensor_product_adjunction(&a, &b, &g),
            old::kronecker_uncurry(&m, a, b, &g),
        );
    }
    check::closed_monoidal_axioms(&default, &[0, 1, 2], LIMIT).unwrap();
    let f5 = MatrixCategory::new(5).unwrap();
    let foreign = f5.matrix(1, 4, vec![4, 3, 0, 1]).unwrap();
    assert!(old::kronecker_uncurry(&m, 2, 2, &foreign).is_ok());
    assert!(matches!(
        m.internal_hom_to_tensor_product_adjunction(&2, &2, &foreign),
        Err(Error::OutOfRange { .. })
    ));
    // Finite sets: `g: 2 → 5` is not into `3^0 = 1`.
    let g = FinMap::new(2, 5, vec![0, 4]).unwrap();
    assert!(old::Cartesian(&FinSets).uncurry(&0, &3, &g).is_ok());
    assert_eq!(
        CartesianMonoidal(FinSets).internal_hom_to_tensor_product_adjunction(&0, &3, &g),
        Err(Error::NotADiagram)
    );
}

/// Finite sets whose products and fiber products lose their last leg and
/// whose equalizers have two: a broken category, to see that what is built
/// on it reports the cones instead of indexing them.
#[derive(Clone, Debug, PartialEq)]
struct Broken;

impl Category for Broken {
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
        f == g
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        FinSets.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        FinSets.is_well_defined_morphism(f)
    }
}
impl HasTerminalObject for Broken {
    fn terminal_object(&self) -> Result<usize> {
        FinSets.terminal_object()
    }
    fn universal_morphism_into_terminal_object(&self, t: &usize, a: &usize) -> Result<FinMap> {
        FinSets.universal_morphism_into_terminal_object(t, a)
    }
}
impl HasDirectProducts for Broken {
    fn direct_product(&self, factors: &[usize]) -> Result<ConeOf<Self>> {
        let mut cone = FinSets.direct_product(factors)?;
        cone.legs.pop();
        Ok(cone)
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
impl HasFiberProducts for Broken {
    fn fiber_product(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        let mut cone = FinSets.fiber_product(diagram)?;
        cone.legs.pop();
        Ok(cone)
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[FinMap],
        fiber_product: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        FinSets.universal_morphism_into_fiber_product(diagram, fiber_product, tau)
    }
}
impl HasEqualizers for Broken {
    fn equalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        let mut cone = FinSets.equalizer(morphisms)?;
        cone.legs.push(cone.legs[0].clone());
        Ok(cone)
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[FinMap],
        equalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        FinSets.universal_morphism_into_equalizer(morphisms, equalizer, tau)
    }
}

/// The cartesian structure indexed the legs of binary products (a panic on
/// `Broken`), and the slice zipped the legs of the fiber product with the
/// factors (a product of two objects with one projection) and took the
/// first leg of an equalizer; now these are `WrongLength`.
#[test]
fn cones_with_a_wrong_number_of_legs_are_reported() {
    let broken = CartesianMonoidal(Broken);
    let legs = Err(Error::WrongLength {
        what: "legs of a binary product",
        expected: 2,
        actual: 1,
    });
    assert_eq!(broken.left_unitor(&2), legs);
    assert_eq!(broken.right_unitor(&2), legs);
    assert_eq!(broken.associator_left_to_right(&1, &2, &2), legs);
    assert_eq!(broken.associator_right_to_left(&1, &2, &2), legs);
    assert_eq!(broken.braiding(&2, &3), legs);
    assert!(std::panic::catch_unwind(|| old::Cartesian(&Broken).left_unitor(&2)).is_err());
    let slice = SliceCategory::new(Broken, 2);
    let (x, y) = (
        FinMap::new(2, 2, vec![0, 1]).unwrap(),
        FinMap::new(3, 2, vec![0, 0, 1]).unwrap(),
    );
    assert_eq!(
        old::direct_product(&slice, &[x.clone(), y.clone()])
            .unwrap()
            .legs
            .len(),
        1
    );
    assert_eq!(
        slice.direct_product(&[x.clone(), y.clone()]),
        Err(Error::WrongLength {
            what: "legs of a fiber product",
            expected: 2,
            actual: 1,
        })
    );
    let id = slice.identity_morphism(&y);
    assert!(old::equalizer(&slice, &[id.clone(), id.clone()]).is_ok());
    assert!(matches!(
        slice.equalizer(&[id.clone(), id]),
        Err(Error::WrongLength {
            expected: 1,
            actual: 2,
            ..
        })
    ));
}

fn finmap(source: usize, range: usize, images: Vec<u32>) -> FinMap {
    FinMap::new(source, range, images).unwrap()
}

/// Morphisms of `FinSets/3` given to `FinSets/2`: the old code computed
/// cones over `3` (the equalizer of `id_a` below, `id_a: a → 3`, which is
/// no object of `FinSets/2`; the copy in `old` builds its morphisms with the
/// checked `SliceCategory::morphism`, so it refuses them); now every
/// operation that takes morphisms of the slice checks their base.
#[test]
fn morphisms_of_another_slice_are_refused() {
    let (two, three) = (
        SliceCategory::new(FinSets, 2),
        SliceCategory::new(FinSets, 3),
    );
    let a = finmap(2, 3, vec![0, 2]);
    let f = three.identity_morphism(&a);
    let not_over = Error::NotWellDefined("object of the slice category");
    let family = std::slice::from_ref(&f);
    assert_eq!(two.equalizer(family).unwrap_err(), not_over);
    assert_eq!(two.coequalizer(family).unwrap_err(), not_over);
    assert_eq!(two.fiber_product(family).unwrap_err(), not_over);
    assert_eq!(two.pushout(family).unwrap_err(), not_over);
    assert_eq!(two.is_monomorphism(&f).unwrap_err(), not_over);
    assert_eq!(two.is_epimorphism(&f).unwrap_err(), not_over);
    assert_eq!(two.is_isomorphism(&f).unwrap_err(), not_over);
    assert_eq!(two.inverse(&f).unwrap_err(), not_over);
    assert_eq!(two.image_factorization(&f).unwrap_err(), not_over);
    assert_eq!(two.pseudo_complement_subobject(&f).unwrap_err(), not_over);
    assert_eq!(
        SliceForgetful(two.clone()).apply_morphism(&f).unwrap_err(),
        not_over
    );
    let cone = three.equalizer(family).unwrap();
    assert_eq!(
        two.universal_morphism_into_equalizer(family, &cone, &f)
            .unwrap_err(),
        not_over
    );
    assert_eq!(
        two.universal_morphism_from_coequalizer(family, &cone, &f)
            .unwrap_err(),
        not_over
    );
}

/// The slice of a finite category over a number that is none of its
/// objects: its terminal object was `id_X`, which the finite category
/// computes by indexing (a panic); now it is an error, and so is the empty
/// product.
#[test]
fn a_base_that_is_no_object_is_refused() {
    let c = FiniteCategory::new(graphs());
    assert!(
        std::panic::catch_unwind(|| FiniteCategory::new(graphs()).identity_morphism(&7)).is_err()
    );
    let s = SliceCategory::new(c, 7);
    let refused = Err(Error::NotWellDefined("base of the slice category"));
    assert_eq!(s.terminal_object(), refused);
    assert_eq!(s.direct_product(&[]).map(|cone| cone.vertex), refused);
    let s = SliceCategory::new(FiniteCategory::new(graphs()), 1);
    assert_eq!(s.terminal_object(), Ok(s.category().identity_morphism(&1)));
}

/// The universal morphisms check the diagram they are given as the
/// constructions do: the old ones took the family `[f, g]` below, parallel
/// in the finite sets but not in `FinSets/2` (`f: id → id`, `g: swap →
/// swap`), an equalizer cone with two legs, and a cospan of the finite sets
/// that is none of the slice, and computed a morphism.
#[test]
fn universal_morphisms_check_their_diagram() {
    let s = SliceCategory::new(FinSets, 2);
    let (id, swap) = (finmap(2, 2, vec![0, 1]), finmap(2, 2, vec![1, 0]));
    let f = s.identity_morphism(&id);
    let g = s.identity_morphism(&swap);
    let equalizer = s.equalizer(&[f.clone(), f.clone()]).unwrap();
    let tau = s.identity_morphism(&id);
    assert!(old::universal_into_equalizer(&s, &[f.clone(), g.clone()], &equalizer, &tau).is_ok());
    assert_eq!(
        s.universal_morphism_into_equalizer(&[f.clone(), g.clone()], &equalizer, &tau),
        Err(Error::NotParallel)
    );
    assert_eq!(
        s.universal_morphism_from_coequalizer(&[f.clone(), g.clone()], &equalizer, &tau),
        Err(Error::NotParallel)
    );
    let two_legs = Cone {
        vertex: equalizer.vertex.clone(),
        legs: vec![equalizer.legs[0].clone(), equalizer.legs[0].clone()],
    };
    assert!(old::universal_into_equalizer(&s, &[f.clone(), f.clone()], &two_legs, &tau).is_ok());
    assert!(matches!(
        s.universal_morphism_into_equalizer(&[f.clone(), f.clone()], &two_legs, &tau),
        Err(Error::WrongLength {
            expected: 1,
            actual: 2,
            ..
        })
    ));
    // `[f, g]` as a cospan: its ranges `id` and `swap` differ.
    let pullback = s.fiber_product(&[f.clone(), f.clone()]).unwrap();
    let empty = finmap(0, 2, vec![]);
    let into = |b: &FinMap| s.morphism(&empty, &finmap(0, 2, vec![]), b).unwrap();
    let tau = [into(&id), into(&swap)];
    assert!(
        old::universal_into_fiber_product(&s, &[f.clone(), g.clone()], &pullback, &tau).is_ok()
    );
    assert_eq!(
        s.universal_morphism_into_fiber_product(&[f.clone(), g.clone()], &pullback, &tau),
        Err(Error::NotADiagram)
    );
    // And as a span (the old code refused it as no cocone).
    let pushout = s.pushout(&[f.clone(), f.clone()]).unwrap();
    let one = s.terminal_object().unwrap();
    let out = [
        s.universal_morphism_into_terminal_object(&one, &id)
            .unwrap(),
        s.universal_morphism_into_terminal_object(&one, &swap)
            .unwrap(),
    ];
    assert!(old::universal_from_pushout(&s, &[f.clone(), g.clone()], &pushout, &out).is_err());
    assert_eq!(
        s.universal_morphism_from_pushout(&[f.clone(), g], &pushout, &out),
        Err(Error::NotADiagram)
    );
}

/// A cone given back that is not the computed one: the universal morphism
/// of `C` is then no morphism over the base, which the old code asserted
/// in debug builds (a panic) and returned in release builds (a morphism of
/// the slice whose square does not commute); now it is an error.
#[test]
fn cones_that_are_not_the_computed_ones_are_reported() {
    let s = SliceCategory::new(FinSets, 2);
    let (x, y) = (finmap(2, 2, vec![0, 1]), finmap(3, 2, vec![0, 0, 1]));
    let product = s.direct_product(&[x.clone(), y.clone()]).unwrap();
    assert_eq!(product.vertex, finmap(3, 2, vec![0, 0, 1]));
    let bogus = Cone {
        vertex: finmap(3, 2, vec![1, 1, 0]),
        legs: product.legs.clone(),
    };
    let t = finmap(1, 2, vec![0]);
    let tau = [
        s.morphism(&t, &finmap(1, 2, vec![0]), &x).unwrap(),
        s.morphism(&t, &finmap(1, 3, vec![0]), &y).unwrap(),
    ];
    assert!(
        s.universal_morphism_into_direct_product(&product, &t, &tau)
            .is_ok()
    );
    assert_eq!(
        s.universal_morphism_into_direct_product(&bogus, &t, &tau),
        Err(Error::NotWellDefined("product cone of the slice category"))
    );
    let sum = s.coproduct(&[x.clone(), y.clone()]).unwrap();
    let bogus = Cone {
        vertex: finmap(5, 2, vec![1, 1, 1, 1, 1]),
        legs: sum.legs.clone(),
    };
    let to = s.terminal_object().unwrap();
    let tau = [
        s.universal_morphism_into_terminal_object(&to, &x).unwrap(),
        s.universal_morphism_into_terminal_object(&to, &y).unwrap(),
    ];
    assert!(s.universal_morphism_from_coproduct(&sum, &to, &tau).is_ok());
    assert_eq!(
        s.universal_morphism_from_coproduct(&bogus, &to, &tau),
        Err(Error::NotWellDefined(
            "coproduct cone of the slice category"
        ))
    );
    let diagram = Diagram::new(&s, vec![x.clone(), y.clone()], vec![]).unwrap();
    let limit = s.limit(&diagram).unwrap();
    let bogus = Cone {
        vertex: finmap(3, 2, vec![1, 1, 0]),
        legs: limit.legs.clone(),
    };
    let tau = [
        s.morphism(&t, &finmap(1, 2, vec![0]), &x).unwrap(),
        s.morphism(&t, &finmap(1, 3, vec![0]), &y).unwrap(),
    ];
    assert!(
        s.universal_morphism_into_limit(&diagram, &limit, &t, &tau)
            .is_ok()
    );
    // (Here the finite sets already refuse the cone of `C` it gives.)
    assert!(
        s.universal_morphism_into_limit(&diagram, &bogus, &t, &tau)
            .is_err()
    );
}

/// Why a slice has no `HasLifts`: the colift of the finite sets need not be
/// over the base (see the documentation of `constructions`).
#[test]
fn colifts_of_the_category_need_not_be_over_the_base() {
    let s = SliceCategory::new(FinSets, 2);
    let (a, b, c) = (
        finmap(0, 2, vec![]),
        finmap(1, 2, vec![1]),
        FinSets.identity_morphism(&2),
    );
    let beta = s.morphism(&a, &finmap(0, 1, vec![]), &b).unwrap();
    let alpha = s.morphism(&a, &finmap(0, 2, vec![]), &c).unwrap();
    let l = FinSets
        .colift(alpha.morphism(), beta.morphism())
        .unwrap()
        .unwrap();
    assert_eq!(l, finmap(1, 2, vec![0]));
    assert!(s.morphism(&b, &l, &c).is_err());
    let over = s.morphism(&b, &finmap(1, 2, vec![1]), &c).unwrap();
    assert_eq!(s.pre_compose(&beta, &over).unwrap(), alpha);
}

// The capabilities added to product and slice categories, by definition.

/// The image factorization of `f` by definition, against the listed
/// monomorphisms into its range from `sources`: `f = q ; e` with the right
/// ends, `e` a monomorphism, and `e` through every listed monomorphism
/// through which `f` factors.
fn check_image<C: FiniteHomSets + HasImages + IsomorphismTests>(
    c: &C,
    f: &C::Morphism,
    sources: &[C::Object],
) {
    let image = c.image_factorization(f).unwrap();
    let (a, b) = (c.source(f), c.range(f));
    assert_eq!(
        (c.source(&image.coastriction), c.range(&image.coastriction)),
        (a.clone(), image.image.clone())
    );
    assert_eq!(
        (c.source(&image.embedding), c.range(&image.embedding)),
        (image.image.clone(), b.clone())
    );
    let composite = c
        .pre_compose(&image.coastriction, &image.embedding)
        .unwrap();
    assert!(c.is_equal_for_morphisms(&composite, f));
    assert!(c.is_monomorphism(&image.embedding).unwrap());
    for s in sources {
        for n in c.morphisms(s, &b, LIMIT).unwrap() {
            if !c.is_monomorphism(&n).unwrap() {
                continue;
            }
            let through = |m: &C::Morphism, from: &C::Object| {
                c.morphisms(from, s, LIMIT).unwrap().iter().any(|k| {
                    c.pre_compose(k, &n)
                        .is_ok_and(|kn| c.is_equal_for_morphisms(&kn, m))
                })
            };
            if through(f, &a) {
                assert!(through(&image.embedding, &image.image));
            }
        }
    }
}

/// A lift exists iff a listed one does, and the one found is a lift; the
/// same for colifts.
fn check_lifts<C: FiniteHomSets + HasLifts>(c: &C, alpha: &C::Morphism, beta: &C::Morphism) {
    let lifts = |l: &C::Morphism| {
        c.pre_compose(l, beta)
            .is_ok_and(|lb| c.is_equal_for_morphisms(&lb, alpha))
    };
    let listed = c
        .morphisms(&c.source(alpha), &c.source(beta), LIMIT)
        .unwrap();
    let found = c.lift(alpha, beta).unwrap();
    assert_eq!(found.is_some(), listed.iter().any(lifts));
    assert!(found.iter().all(lifts));
}
fn check_colifts<C: FiniteHomSets + HasLifts>(c: &C, alpha: &C::Morphism, beta: &C::Morphism) {
    let colifts = |l: &C::Morphism| {
        c.pre_compose(beta, l)
            .is_ok_and(|bl| c.is_equal_for_morphisms(&bl, alpha))
    };
    let listed = c.morphisms(&c.range(beta), &c.range(alpha), LIMIT).unwrap();
    let found = c.colift(alpha, beta).unwrap();
    assert_eq!(found.is_some(), listed.iter().any(colifts));
    assert!(found.iter().all(colifts));
}

/// `Mat_2 × Mat_3`: the category and preadditive axioms, direct sums
/// (also empty), kernels and cokernels, the zero object.
#[test]
fn product_of_additive_categories() {
    let (m2, m3) = (
        MatrixCategory::new(2).unwrap(),
        MatrixCategory::new(3).unwrap(),
    );
    let c = ProductCategory(m2, m3);
    let objects = [(0, 0), (1, 0), (0, 1), (1, 1)];
    check::category_axioms(&c, &objects, LIMIT).unwrap();
    check::preadditive_axioms(&c, &objects, LIMIT).unwrap();
    let tests = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1)];
    for summands in [vec![(1, 1), (1, 0)], vec![(2, 1)], vec![]] {
        check::direct_sum(&c, &summands, &tests, LIMIT).unwrap();
    }
    let mut rng = Rng(13);
    for _ in 0..4 {
        let f = (rng.matrix(&m2, 2, 1), rng.matrix(&m3, 1, 2));
        check::kernel(&c, &f, &tests, LIMIT).unwrap();
        check::cokernel(&c, &f, &tests, LIMIT).unwrap();
        assert_eq!(
            c.is_zero_for_morphisms(&f).unwrap(),
            m2.is_zero_for_morphisms(&f.0).unwrap() && m3.is_zero_for_morphisms(&f.1).unwrap()
        );
    }
    let zero = c.zero_object().unwrap();
    assert_eq!(zero, c.terminal_object().unwrap());
    assert_eq!(zero, c.initial_object().unwrap());
    for a in &tests {
        assert_eq!(
            c.universal_morphism_into_zero_object(a).unwrap(),
            c.universal_morphism_into_terminal_object(&zero, a).unwrap()
        );
        assert_eq!(
            c.universal_morphism_from_zero_object(a).unwrap(),
            c.universal_morphism_from_initial_object(&zero, a).unwrap()
        );
    }
}

/// `FinSets × Mat_2`: limits and colimits of finite diagrams (a loop on a
/// cycle, a parallel pair, a cospan, no edges, no objects), images, lifts
/// and colifts.
#[test]
fn product_category_limits_images_and_lifts() {
    let m2 = MatrixCategory::new(2).unwrap();
    let c = ProductCategory(FinSets, m2);
    let mut rng = Rng(17);
    let tests = [(1, 0), (0, 1), (2, 0), (1, 1)];
    let mut morphism =
        |a: (usize, usize), b: (usize, usize)| (rng.map(a.0, b.0), rng.matrix(&m2, a.1, b.1));
    let (f, g, h, k) = (
        morphism((2, 1), (2, 2)),
        morphism((2, 2), (2, 2)),
        morphism((2, 2), (2, 1)),
        morphism((2, 1), (2, 2)),
    );
    let diagrams = [
        vec![(0, f.clone(), 1), (1, g, 1), (1, h, 0)],
        vec![(0, f.clone(), 1), (0, k.clone(), 1)],
        vec![(0, f, 1), (2, k, 1)],
        vec![],
    ];
    for edges in diagrams {
        let objects = vec![(2, 1), (2, 2), (2, 1)];
        let diagram = Diagram::new(&c, objects, edges).unwrap();
        check::limit_of_diagram(&c, &diagram, &tests, LIMIT).unwrap();
        check::colimit_of_diagram(&c, &diagram, &tests, LIMIT).unwrap();
    }
    let empty = Diagram::new(&c, vec![], vec![]).unwrap();
    check::limit_of_diagram(&c, &empty, &tests, LIMIT).unwrap();
    check::colimit_of_diagram(&c, &empty, &tests, LIMIT).unwrap();
    let m3 = MatrixCategory::new(3).unwrap();
    let c = ProductCategory(FinSets, m3);
    let sources = [(0, 0), (1, 1), (2, 1), (2, 2)];
    for _ in 0..6 {
        let f = (rng.map(3, 2), rng.matrix(&m3, 2, 2));
        check_image(&c, &f, &sources);
        let image = c.image_factorization(&f).unwrap();
        assert_eq!((image.coastriction.0, image.embedding.0), {
            let i = FinSets.image_factorization(&f.0).unwrap();
            (i.coastriction, i.embedding)
        });
        let alpha = (rng.map(2, 3), rng.matrix(&m3, 1, 2));
        let beta = (rng.map(2, 3), rng.matrix(&m3, 1, 2));
        check_lifts(&c, &alpha, &beta);
        let beta = (rng.map(2, 2), rng.matrix(&m3, 1, 1));
        check_colifts(&c, &alpha, &beta);
    }
}

/// Products of monoidal categories, componentwise: `(FinSets, ×) ×
/// (Mat_2, ⊗)` symmetric and closed, `(FinSets, +) × (Mat_3, ⊕)`
/// symmetric. The monoidal axioms quantify over the triples of listed
/// morphisms (naturality of `α`), so they are checked on fewer objects.
#[test]
fn product_of_monoidal_categories() {
    let objects = [(0, 0), (1, 1), (2, 1)];
    let c = ProductCategory(CartesianMonoidal(FinSets), MatrixCategory::new(2).unwrap());
    check::monoidal_axioms(&c, &objects[1..], LIMIT).unwrap();
    check::monoidal_axioms(&c, &[(0, 1), (1, 0)], LIMIT).unwrap();
    check::braided_axioms(&c, &objects, true, LIMIT).unwrap();
    check::closed_monoidal_axioms(&c, &objects, LIMIT).unwrap();
    let c = ProductCategory(
        CocartesianMonoidal(FinSets),
        CartesianMonoidal(MatrixCategory::new(3).unwrap()),
    );
    check::monoidal_axioms(&c, &[(0, 0), (1, 1)], LIMIT).unwrap();
    check::braided_axioms(&c, &objects, true, LIMIT).unwrap();
}

/// `FinSets × FinSets` is a topos: cartesian closed (the closed axioms of
/// its cartesian structure, and exponentials of morphisms), a subobject
/// classifier, and the Heyting algebra of subobjects.
#[test]
fn product_of_toposes() {
    let c = ProductCategory(FinSets, FinSets);
    let objects = [(0, 1), (1, 2), (2, 1)];
    let cartesian = CartesianMonoidal(c.clone());
    check::monoidal_axioms(&cartesian, &objects[..2], LIMIT).unwrap();
    check::closed_monoidal_axioms(&cartesian, &objects, LIMIT).unwrap();
    let mut rng = Rng(19);
    for _ in 0..4 {
        let alpha = (rng.map(2, 3), rng.map(1, 2));
        let beta = (rng.map(2, 2), rng.map(3, 1));
        assert_eq!(
            c.exponential_on_morphisms(&alpha, &beta).unwrap(),
            (
                FinSets.exponential_on_morphisms(&alpha.0, &beta.0).unwrap(),
                FinSets.exponential_on_morphisms(&alpha.1, &beta.1).unwrap()
            )
        );
    }
    let tests = [(1, 0), (0, 1)];
    check::subobject_classifier(&c, &[(0, 1), (1, 0), (2, 1), (1, 2)], &tests, LIMIT).unwrap();
    let a = (2, 1);
    let subobjects: Vec<_> = [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]
        .iter()
        .flat_map(|s| c.morphisms(s, &a, LIMIT).unwrap())
        .filter(|m| c.is_monomorphism(m).unwrap())
        .collect();
    assert_eq!(subobjects.len(), 10);
    check::subobject_lattice(&c, &subobjects, LIMIT).unwrap();
}

/// The objects of `FinSets/2` used below: every map into `2` from a set of
/// at most two elements (positions 0 to 6), then `z = [0, 1, 1]`, `y = [0,
/// 0, 1]` and `w = [0, 1, 1, 1]`.
fn over_two() -> Vec<FinMap> {
    let mut out = maps_into(2, 2);
    out.push(finmap(3, 2, vec![0, 1, 1]));
    out.push(finmap(3, 2, vec![0, 0, 1]));
    out.push(finmap(4, 2, vec![0, 1, 1, 1]));
    out
}

/// Limits and colimits of finite diagrams in `FinSets/2` (and in the slice
/// of the opposite of the finite sets over `1`, the opposite of the pointed
/// sets): no objects, one, two without edges, a parallel pair, a cospan, a
/// loop, a cycle.
#[test]
fn slice_limits_and_colimits_of_diagrams() {
    let s = SliceCategory::new(FinSets, 2);
    let objects = over_two();
    let tests = &objects[..7];
    let (x, z, y) = (objects[3].clone(), objects[7].clone(), objects[8].clone());
    let hom = |a: &FinMap, b: &FinMap| s.morphisms(a, b, LIMIT).unwrap();
    let pair = hom(&z, &y);
    let into_y = hom(&x, &y);
    let loops = hom(&z, &z);
    let back = hom(&y, &z);
    assert!(pair.len() == 2 && !into_y.is_empty() && loops.len() > 1 && !back.is_empty());
    let diagrams = [
        (vec![], vec![]),
        (vec![y.clone()], vec![]),
        (vec![x.clone(), y.clone()], vec![]),
        (
            vec![z.clone(), y.clone()],
            vec![(0, pair[0].clone(), 1), (0, pair[1].clone(), 1)],
        ),
        (
            vec![x.clone(), z.clone(), y.clone()],
            vec![(0, into_y[0].clone(), 2), (1, pair[0].clone(), 2)],
        ),
        (vec![z.clone()], vec![(0, loops[1].clone(), 0)]),
        (
            vec![z.clone(), y.clone()],
            vec![(0, pair[1].clone(), 1), (1, back[0].clone(), 0)],
        ),
    ];
    for (objects, edges) in diagrams {
        let diagram = Diagram::new(&s, objects, edges).unwrap();
        check::limit_of_diagram(&s, &diagram, tests, LIMIT).unwrap();
        check::colimit_of_diagram(&s, &diagram, tests, LIMIT).unwrap();
        let limit = s.limit(&diagram).unwrap();
        assert!(s.is_well_defined_object(&limit.vertex));
    }
    // With no edges the limit is the product, up to isomorphism.
    let discrete = Diagram::new(&s, vec![x.clone(), y.clone()], vec![]).unwrap();
    let product = s.direct_product(&[x, y]).unwrap();
    assert_eq!(
        s.limit(&discrete).unwrap().vertex.source(),
        product.vertex.source()
    );
    let op = SliceCategory::new(Opposite(FinSets), 1);
    let points: Vec<FinMap> = (1..=3)
        .flat_map(|n| FinSets.morphisms(&1, &n, LIMIT).unwrap())
        .collect();
    let (a, b) = (points[1].clone(), points[3].clone());
    let maps = op.morphisms(&a, &b, LIMIT).unwrap();
    for (objects, edges) in [
        (vec![a.clone(), b.clone()], vec![]),
        (
            vec![a.clone(), b.clone()],
            vec![(0, maps[0].clone(), 1), (0, maps[1].clone(), 1)],
        ),
        (vec![], vec![]),
    ] {
        let diagram = Diagram::new(&op, objects, edges).unwrap();
        check::limit_of_diagram(&op, &diagram, &points, LIMIT).unwrap();
    }
}

/// Images and the Heyting algebra of subobjects in `FinSets/2`, by
/// definition.
#[test]
fn slice_images_and_subobjects() {
    let s = SliceCategory::new(FinSets, 2);
    let objects = over_two();
    for a in &objects[..9] {
        for b in &objects[7..] {
            for f in s.morphisms(a, b, LIMIT).unwrap().iter().take(6) {
                check_image(&s, f, &objects[..9]);
                let image = s.image_factorization(f).unwrap();
                let underlying = FinSets.image_factorization(f.morphism()).unwrap();
                assert_eq!(image.embedding.morphism(), &underlying.embedding);
            }
        }
    }
    let b = objects[7].clone();
    let subobjects: Vec<_> = objects[..9]
        .iter()
        .flat_map(|a| s.morphisms(a, &b, LIMIT).unwrap())
        .filter(|m| s.is_monomorphism(m).unwrap())
        .collect();
    check::subobject_lattice(&s, &subobjects, LIMIT).unwrap();
    let other = s.identity_morphism(&objects[8]);
    assert_eq!(
        s.intersection_subobject(&subobjects[0], &other),
        Err(Error::NotADiagram)
    );
}
