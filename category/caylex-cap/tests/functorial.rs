//! The functorial operations of the universal constructions
//! (`…_on_morphisms`, `…_functorial`): their defining equations, the
//! functor laws (identities to identities, composites to composites), and
//! the errors for ill-formed input; and `exponential_on_morphisms` of
//! finite sets against its definition `φ ↦ alpha ; φ ; beta`.
use caylex_cap::{
    CartesianClosed, Category, Error, FinMap, FinSets, HasCoequalizers, HasCokernels,
    HasCoproducts, HasDirectProducts, HasDirectSums, HasEqualizers, HasFiberProducts,
    HasHomomorphismStructure, HasKernels, HasPushouts, Matrix, MatrixCategory,
};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % n.max(1) as u64) as u32
    }
    fn map(&mut self, source: usize, range: usize) -> FinMap {
        let range = if source > 0 { range.max(1) } else { range };
        FinMap::new(
            source,
            range,
            (0..source).map(|_| self.below(range)).collect(),
        )
        .unwrap()
    }
    fn matrix(&mut self, c: &MatrixCategory, rows: usize, cols: usize) -> Matrix {
        let p = c.field().characteristic() as usize;
        c.matrix(
            rows,
            cols,
            (0..rows * cols).map(|_| self.below(p)).collect(),
        )
        .unwrap()
    }
}

fn compose(f: &FinMap, g: &FinMap) -> FinMap {
    FinSets.pre_compose(f, g).unwrap()
}

#[test]
fn products_and_coproducts_on_morphisms() {
    let mut rng = Rng(1);
    for _ in 0..40 {
        let (a, b, c) = (
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
            rng.below(3) as usize,
        );
        let (a2, b2, c2) = (
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
        );
        let fs = [rng.map(a, a2), rng.map(b, b2), rng.map(c, c2)];
        let source = FinSets.direct_product(&[a, b, c]).unwrap();
        let range = FinSets.direct_product(&[a2, b2, c2]).unwrap();
        let product = FinSets
            .direct_product_on_morphisms(&source, &fs, &range)
            .unwrap();
        for ((p, q), f) in source.legs.iter().zip(&range.legs).zip(&fs) {
            assert_eq!(compose(&product, q), compose(p, f));
        }
        let cosource = FinSets.coproduct(&[a, b, c]).unwrap();
        let corange = FinSets.coproduct(&[a2, b2, c2]).unwrap();
        let sum = FinSets
            .coproduct_on_morphisms(&cosource, &fs, &corange)
            .unwrap();
        for ((i, j), f) in cosource.legs.iter().zip(&corange.legs).zip(&fs) {
            assert_eq!(compose(i, &sum), compose(f, j));
        }
        // Functor laws: identities, and composites with a second family.
        let ids = [a, b, c].map(|n| FinSets.identity_morphism(&n));
        assert_eq!(
            FinSets
                .direct_product_on_morphisms(&source, &ids, &source)
                .unwrap(),
            FinSets.identity_morphism(&source.vertex)
        );
        let (a3, b3, c3) = (
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
        );
        let gs = [rng.map(a2, a3), rng.map(b2, b3), rng.map(c2, c3)];
        let last = FinSets.direct_product(&[a3, b3, c3]).unwrap();
        let both: Vec<FinMap> = fs.iter().zip(&gs).map(|(f, g)| compose(f, g)).collect();
        assert_eq!(
            FinSets
                .direct_product_on_morphisms(&source, &both, &last)
                .unwrap(),
            compose(
                &product,
                &FinSets
                    .direct_product_on_morphisms(&range, &gs, &last)
                    .unwrap()
            )
        );
    }
    let source = FinSets.direct_product(&[2, 2]).unwrap();
    let f = FinSets.identity_morphism(&2);
    assert!(matches!(
        FinSets.direct_product_on_morphisms(&source, std::slice::from_ref(&f), &source),
        Err(Error::WrongLength { .. })
    ));
    let three = FinSets.identity_morphism(&3);
    assert_eq!(
        FinSets.direct_product_on_morphisms(&source, &[f, three], &source),
        Err(Error::NotADiagram)
    );
}

/// `beta^alpha(φ) = alpha ; φ ; beta`, read through the numbering of the
/// maps (the homomorphism structure of finite sets); and the bifunctor
/// laws, contravariant in the exponent.
#[test]
fn exponentials_on_morphisms() {
    let mut rng = Rng(2);
    for _ in 0..60 {
        let (a2, a, b, b2) = (
            rng.below(3) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(4) as usize,
        );
        let alpha = rng.map(a2, a);
        let beta = rng.map(b, b2);
        let e = FinSets.exponential_on_morphisms(&alpha, &beta).unwrap();
        assert_eq!(e.source(), FinSets.exponential(&a, &b).unwrap());
        assert_eq!(e.range(), FinSets.exponential(&a2, &b2).unwrap());
        let one = FinSets.distinguished_object().unwrap();
        for code in 0..e.source() as u32 {
            let point = FinMap::new(one, e.source(), vec![code]).unwrap();
            let phi = FinSets.interpret_as_morphism(&a, &b, &point).unwrap();
            let moved = FinSets
                .pre_compose_list(&[alpha.clone(), phi, beta.clone()])
                .unwrap();
            assert_eq!(
                FinSets.interpret_morphism(&moved).unwrap().images()[0],
                e.images()[code as usize]
            );
        }
        // `(alpha2 ; alpha)` and `(beta ; beta2)`.
        let a3 = rng.below(3) as usize;
        let alpha2 = rng.map(a3, a2.max(usize::from(a3 > 0)));
        if alpha2.range() != a2 {
            continue;
        }
        let b3 = 1 + rng.below(3) as usize;
        let beta2 = rng.map(b2, b3);
        let whole = FinSets
            .exponential_on_morphisms(&compose(&alpha2, &alpha), &compose(&beta, &beta2))
            .unwrap();
        let parts = compose(
            &e,
            &FinSets.exponential_on_morphisms(&alpha2, &beta2).unwrap(),
        );
        assert_eq!(whole, parts);
    }
    let id = FinSets.identity_morphism(&3);
    assert_eq!(
        FinSets.exponential_on_morphisms(&id, &id).unwrap(),
        FinSets.identity_morphism(&27)
    );
}

/// The equalizer, coequalizer, fiber product and pushout functorial
/// operations satisfy their equations, take identities to identities and
/// composites to composites, and refuse what is not a morphism of
/// diagrams.
#[test]
fn limits_functorial() {
    let mut rng = Rng(3);
    for _ in 0..40 {
        // `f_i = mu ; f'_i` makes `mu` a morphism of parallel pairs (with `nu
        // = id`).
        let (a, a2, b) = (
            1 + rng.below(4) as usize,
            1 + rng.below(4) as usize,
            1 + rng.below(3) as usize,
        );
        let mu = rng.map(a, a2);
        let range = [rng.map(a2, b), rng.map(a2, b)];
        let source = [compose(&mu, &range[0]), compose(&mu, &range[1])];
        let (eq, eq2) = (
            FinSets.equalizer(&source).unwrap(),
            FinSets.equalizer(&range).unwrap(),
        );
        let u = FinSets
            .equalizer_functorial((&source, &eq), &mu, (&range, &eq2))
            .unwrap();
        assert_eq!(compose(&u, &eq2.legs[0]), compose(&eq.legs[0], &mu));
        let id = FinSets.identity_morphism(&a2);
        assert_eq!(
            FinSets
                .equalizer_functorial((&range, &eq2), &id, (&range, &eq2))
                .unwrap(),
            FinSets.identity_morphism(&eq2.vertex)
        );
        // Dually, `nu` from `B` with `f_i ; nu` the second family.
        let (x, y, y2) = (
            1 + rng.below(3) as usize,
            1 + rng.below(4) as usize,
            1 + rng.below(4) as usize,
        );
        let nu = rng.map(y, y2);
        let cosource = [rng.map(x, y), rng.map(x, y)];
        let corange = [compose(&cosource[0], &nu), compose(&cosource[1], &nu)];
        let (q, q2) = (
            FinSets.coequalizer(&cosource).unwrap(),
            FinSets.coequalizer(&corange).unwrap(),
        );
        let v = FinSets
            .coequalizer_functorial((&cosource, &q), &nu, (&corange, &q2))
            .unwrap();
        assert_eq!(compose(&q.legs[0], &v), compose(&nu, &q2.legs[0]));
        // Fiber products: `mu_i ; f'_i = f_i` (with `nu = id`).
        let (c, d) = (1 + rng.below(3) as usize, 1 + rng.below(3) as usize);
        let mus = [rng.map(c, a2), rng.map(d, a2)];
        let cospan2 = [rng.map(a2, b), rng.map(a2, b)];
        let cospan = [compose(&mus[0], &cospan2[0]), compose(&mus[1], &cospan2[1])];
        let (p, p2) = (
            FinSets.fiber_product(&cospan).unwrap(),
            FinSets.fiber_product(&cospan2).unwrap(),
        );
        let w = FinSets
            .fiber_product_functorial((&cospan, &p), &mus, (&cospan2, &p2))
            .unwrap();
        for ((l, l2), m) in p.legs.iter().zip(&p2.legs).zip(&mus) {
            assert_eq!(compose(&w, l2), compose(l, m));
        }
        // Pushouts: `f_i ; nu_i = f'_i`.
        let span = [rng.map(x, y), rng.map(x, c)];
        let nus = [rng.map(y, y2), rng.map(c, d)];
        let span2 = [compose(&span[0], &nus[0]), compose(&span[1], &nus[1])];
        let (s, s2) = (
            FinSets.pushout(&span).unwrap(),
            FinSets.pushout(&span2).unwrap(),
        );
        let z = FinSets
            .pushout_functorial((&span, &s), &nus, (&span2, &s2))
            .unwrap();
        for ((l, l2), n) in s.legs.iter().zip(&s2.legs).zip(&nus) {
            assert_eq!(compose(l, &z), compose(n, l2));
        }
        // A `mu` that does not take the equalizer into the other one.
        let wild = rng.map(a, a2);
        let through = compose(&eq.legs[0], &wild);
        let equalizes = FinSets
            .is_equal_for_morphisms(&compose(&through, &range[0]), &compose(&through, &range[1]));
        let result = FinSets.equalizer_functorial((&source, &eq), &wild, (&range, &eq2));
        assert_eq!(result.is_ok(), equalizes);
        if !equalizes {
            assert_eq!(result, Err(Error::NotACone));
        }
    }
}

/// The composite of two morphisms of parallel pairs induces the composite
/// of the morphisms of equalizers.
#[test]
fn equalizers_functorial_compose() {
    let mut rng = Rng(4);
    for _ in 0..40 {
        let (a, a2, a3, b) = (
            1 + rng.below(3) as usize,
            1 + rng.below(3) as usize,
            1 + rng.below(4) as usize,
            1 + rng.below(3) as usize,
        );
        let (mu, mu2) = (rng.map(a, a2), rng.map(a2, a3));
        let third = [rng.map(a3, b), rng.map(a3, b)];
        let second = [compose(&mu2, &third[0]), compose(&mu2, &third[1])];
        let first = [compose(&mu, &second[0]), compose(&mu, &second[1])];
        let eqs = [&first, &second, &third].map(|f| FinSets.equalizer(f).unwrap());
        let u = FinSets
            .equalizer_functorial((&first, &eqs[0]), &mu, (&second, &eqs[1]))
            .unwrap();
        let v = FinSets
            .equalizer_functorial((&second, &eqs[1]), &mu2, (&third, &eqs[2]))
            .unwrap();
        let w = FinSets
            .equalizer_functorial((&first, &eqs[0]), &compose(&mu, &mu2), (&third, &eqs[2]))
            .unwrap();
        assert_eq!(w, compose(&u, &v));
    }
}

/// Over `F_3`: the direct sum, kernel and cokernel functorial operations.
#[test]
fn additive_functorial() {
    let m = MatrixCategory::new(3).unwrap();
    let mut rng = Rng(5);
    for _ in 0..30 {
        let (n, k, n2, k2) = (
            rng.below(4) as usize,
            rng.below(4) as usize,
            rng.below(4) as usize,
            rng.below(4) as usize,
        );
        let fs = [rng.matrix(&m, n, n2), rng.matrix(&m, k, k2)];
        let (source, range) = (
            m.direct_sum(&[n, k]).unwrap(),
            m.direct_sum(&[n2, k2]).unwrap(),
        );
        let sum = m.direct_sum_functorial(&source, &fs, &range).unwrap();
        for ((p, q), f) in source.projections.iter().zip(&range.projections).zip(&fs) {
            assert_eq!(
                m.pre_compose(&sum, q).unwrap(),
                m.pre_compose(p, f).unwrap()
            );
        }
        for ((i, j), f) in source.injections.iter().zip(&range.injections).zip(&fs) {
            assert_eq!(
                m.pre_compose(i, &sum).unwrap(),
                m.pre_compose(f, j).unwrap()
            );
        }
        // `f ; nu = mu ; f'` with `f = mu ; f'` and `nu = id`.
        let (a, a2, b) = (
            rng.below(4) as usize,
            rng.below(4) as usize,
            rng.below(4) as usize,
        );
        let mu = rng.matrix(&m, a, a2);
        let f2 = rng.matrix(&m, a2, b);
        let f = m.pre_compose(&mu, &f2).unwrap();
        let (kernel, kernel2) = (m.kernel(&f).unwrap(), m.kernel(&f2).unwrap());
        let u = m
            .kernel_object_functorial((&f, &kernel), &mu, (&f2, &kernel2))
            .unwrap();
        assert_eq!(
            m.pre_compose(&u, &kernel2.legs[0]).unwrap(),
            m.pre_compose(&kernel.legs[0], &mu).unwrap()
        );
        let nu = rng.matrix(&m, b, a);
        let g2 = m.pre_compose(&f, &nu).unwrap();
        let (cokernel, cokernel2) = (m.cokernel(&f).unwrap(), m.cokernel(&g2).unwrap());
        let v = m
            .cokernel_object_functorial((&f, &cokernel), &nu, (&g2, &cokernel2))
            .unwrap();
        assert_eq!(
            m.pre_compose(&cokernel.legs[0], &v).unwrap(),
            m.pre_compose(&nu, &cokernel2.legs[0]).unwrap()
        );
    }
    let f = m.identity_morphism(&2);
    let kernel = m.kernel(&f).unwrap();
    assert_eq!(
        m.kernel_object_functorial((&f, &kernel), &m.identity_morphism(&3), (&f, &kernel)),
        Err(Error::NotADiagram)
    );
}

/// A cone given back that is not the computed equalizer (its embedding not
/// increasing) is refused, not looked up (it panicked in debug builds
/// before).
#[test]
fn given_back_equalizers_are_checked() {
    let id = FinSets.identity_morphism(&2);
    let swap = FinMap::new(2, 2, vec![1, 0]).unwrap();
    let cone = caylex_cap::Cone {
        vertex: 2,
        legs: vec![swap],
    };
    assert!(matches!(
        FinSets.universal_morphism_into_equalizer(&[id.clone(), id.clone()], &cone, &id),
        Err(Error::NotWellDefined(_))
    ));
}
