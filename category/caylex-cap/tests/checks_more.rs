//! The checks of `caylex_cap::check` reject what they must, and give the
//! same answers as the versions of e852848 (reimplemented in [`old`]):
//!
//! - fake preadditive structures on matrices, each breaking one law (the
//!   zero, the negatives, `is_zero`, commutativity — a non-abelian group —,
//!   associativity — a commutative loop —, subtraction, and each side of
//!   bilinearity — an addition transported by a homogeneous, non-additive
//!   bijection);
//! - wrong biproducts (each biproduct equation, each universal morphism),
//!   wrong kernels and cokernels (not monic, too small, not a cone, wrong
//!   or lenient lifts);
//! - non-functors (objects, identities, composites, ends), non-natural
//!   transformations, and functors taking a cone to a family that is not a
//!   cone ([`Error::AxiomFails`]);
//! - the new and old versions agree (`Ok`/`Err`, and the answer of
//!   `limit_cone`) on random perturbations of categories, additions and
//!   functors, on random cones of finite sets and their opposites, and on
//!   random faults of universal morphisms.
use caylex_cap::functor::instances::{Linearization, Representable};
use caylex_cap::search::ConeCondition;
use caylex_cap::{
    Biproduct, BiproductOf, Category, Cone, ConeOf, Error, FinMap, FinSets, FiniteHomSets, Functor,
    HasCokernels, HasDirectProducts, HasDirectSums, HasEqualizers, HasFiberProducts, HasKernels,
    IdentityFunctor, Matrix, MatrixCategory, NaturalTransformation, Opposite, PreAdditive, Result,
    check,
};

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
}

fn map(source: usize, range: usize, images: &[u32]) -> FinMap {
    FinMap::new(source, range, images.to_vec()).unwrap()
}

fn mat(p: u32) -> MatrixCategory {
    MatrixCategory::new(p).unwrap()
}

/// The message of an [`Error::AxiomFails`] or
/// [`Error::UniversalPropertyFails`], or a panic.
fn failure<T: std::fmt::Debug>(result: Result<T>) -> &'static str {
    match result {
        Err(Error::AxiomFails(what) | Error::UniversalPropertyFails(what)) => what,
        other => panic!("expected a failed check, got {other:?}"),
    }
}

/// The checks of e852848, copied, to compare answers.
mod old {
    use super::*;

    pub type Universal<'a, C> = dyn Fn(
            &<C as Category>::Object,
            &[<C as Category>::Morphism],
        ) -> Result<<C as Category>::Morphism>
        + 'a;

    pub fn category_axioms<C: FiniteHomSets>(
        c: &C,
        objects: &[C::Object],
        limit: usize,
    ) -> Result<()> {
        let hom: Vec<Vec<Vec<C::Morphism>>> = objects
            .iter()
            .map(|a| {
                objects
                    .iter()
                    .map(|b| c.morphisms(a, b, limit))
                    .collect::<Result<_>>()
            })
            .collect::<Result<_>>()?;
        for (row, a) in hom.iter().zip(objects) {
            for (fs, b) in row.iter().zip(objects) {
                if fs.iter().any(|f| {
                    !c.is_well_defined_morphism(f) || c.source(f) != *a || c.range(f) != *b
                }) {
                    return Err(Error::AxiomFails("a listed morphism"));
                }
            }
        }
        let identities: Vec<C::Morphism> = objects.iter().map(|a| c.identity_morphism(a)).collect();
        for (id, a) in identities.iter().zip(objects) {
            if !c.is_well_defined_morphism(id) || c.source(id) != *a || c.range(id) != *a {
                return Err(Error::AxiomFails("an identity"));
            }
        }
        for (row, id) in hom.iter().zip(&identities) {
            for (fs, id_b) in row.iter().zip(&identities) {
                for f in fs {
                    if !c.is_equal_for_morphisms(&c.pre_compose(id, f)?, f) {
                        return Err(Error::AxiomFails("left identity law"));
                    }
                    if !c.is_equal_for_morphisms(&c.pre_compose(f, id_b)?, f) {
                        return Err(Error::AxiomFails("right identity law"));
                    }
                }
            }
        }
        let n = objects.len();
        for j in 0..n {
            for k in 0..n {
                for g in &hom[j][k] {
                    let mut before = Vec::new();
                    for (i, a) in objects.iter().enumerate() {
                        for f in &hom[i][j] {
                            let fg = c.pre_compose(f, g)?;
                            if !c.is_well_defined_morphism(&fg)
                                || c.source(&fg) != *a
                                || c.range(&fg) != objects[k]
                            {
                                return Err(Error::AxiomFails("a composite"));
                            }
                            before.push((f, fg));
                        }
                    }
                    let after: Vec<(&C::Morphism, C::Morphism)> = hom[k]
                        .iter()
                        .flatten()
                        .map(|h| Ok((h, c.pre_compose(g, h)?)))
                        .collect::<Result<_>>()?;
                    for (f, fg) in &before {
                        for (h, gh) in &after {
                            let left = c.pre_compose(fg, h)?;
                            let right = c.pre_compose(f, gh)?;
                            if !c.is_equal_for_morphisms(&left, &right) {
                                return Err(Error::AxiomFails("associativity"));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn functor_axioms<F: Functor>(
        functor: &F,
        objects: &[<F::Source as Category>::Object],
        limit: usize,
    ) -> Result<()>
    where
        F::Source: FiniteHomSets,
    {
        let (c, d) = (functor.source_category(), functor.range_category());
        let images: Vec<<F::Range as Category>::Object> = objects
            .iter()
            .map(|a| functor.apply_object(a))
            .collect::<Result<_>>()?;
        if !images.iter().all(|x| d.is_well_defined_object(x)) {
            return Err(Error::AxiomFails("F a"));
        }
        for (a, fa) in objects.iter().zip(&images) {
            let id = functor.apply_morphism(&c.identity_morphism(a))?;
            if !d.is_equal_for_morphisms(&id, &d.identity_morphism(fa)) {
                return Err(Error::AxiomFails("F(id_a)"));
            }
        }
        let mut hom = Vec::with_capacity(objects.len());
        for (a, fa) in objects.iter().zip(&images) {
            let mut row = Vec::with_capacity(objects.len());
            for (b, fb) in objects.iter().zip(&images) {
                let mut pairs = Vec::new();
                for f in c.morphisms(a, b, limit)? {
                    let image = functor.apply_morphism(&f)?;
                    if !d.is_well_defined_morphism(&image)
                        || d.source(&image) != *fa
                        || d.range(&image) != *fb
                    {
                        return Err(Error::AxiomFails("F f"));
                    }
                    pairs.push((f, image));
                }
                row.push(pairs);
            }
            hom.push(row);
        }
        let n = objects.len();
        // The reference indexes the hom-sets as the code it reproduces did.
        #[allow(clippy::needless_range_loop)]
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    for (f, ff) in &hom[i][j] {
                        for (g, fg) in &hom[j][k] {
                            let left = functor.apply_morphism(&c.pre_compose(f, g)?)?;
                            if !d.is_equal_for_morphisms(&left, &d.pre_compose(ff, fg)?) {
                                return Err(Error::AxiomFails("F(f ; g)"));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn preadditive_axioms<C: FiniteHomSets + PreAdditive>(
        c: &C,
        objects: &[C::Object],
        limit: usize,
    ) -> Result<()> {
        let axiom = Error::AxiomFails;
        let mut hom = Vec::with_capacity(objects.len());
        for a in objects {
            let mut row = Vec::with_capacity(objects.len());
            for b in objects {
                let fs = c.morphisms(a, b, limit)?;
                let zero = c.zero_morphism(a, b)?;
                if !c.is_well_defined_morphism(&zero)
                    || c.source(&zero) != *a
                    || c.range(&zero) != *b
                {
                    return Err(axiom("0"));
                }
                for f in &fs {
                    let minus = c.additive_inverse_for_morphisms(f)?;
                    if !c.is_well_defined_morphism(&minus) || !c.is_parallel(&minus, f) {
                        return Err(axiom("−f"));
                    }
                    if !c.is_equal_for_morphisms(&c.addition_for_morphisms(f, &zero)?, f) {
                        return Err(axiom("f + 0"));
                    }
                    if !c.is_equal_for_morphisms(&c.addition_for_morphisms(f, &minus)?, &zero) {
                        return Err(axiom("f + (−f)"));
                    }
                    if c.is_zero_for_morphisms(f)? != c.is_equal_for_morphisms(f, &zero) {
                        return Err(axiom("is_zero"));
                    }
                    for g in &fs {
                        let sum = c.addition_for_morphisms(f, g)?;
                        if !c.is_well_defined_morphism(&sum) || !c.is_parallel(&sum, f) {
                            return Err(axiom("f + g"));
                        }
                        if !c.is_equal_for_morphisms(&sum, &c.addition_for_morphisms(g, f)?) {
                            return Err(axiom("commutativity"));
                        }
                        let minus_g = c.additive_inverse_for_morphisms(g)?;
                        if !c.is_equal_for_morphisms(
                            &c.subtraction_for_morphisms(f, g)?,
                            &c.addition_for_morphisms(f, &minus_g)?,
                        ) {
                            return Err(axiom("f − g"));
                        }
                        for h in &fs {
                            let left = c.addition_for_morphisms(&sum, h)?;
                            let right =
                                c.addition_for_morphisms(f, &c.addition_for_morphisms(g, h)?)?;
                            if !c.is_equal_for_morphisms(&left, &right) {
                                return Err(axiom("associativity"));
                            }
                        }
                    }
                }
                row.push(fs);
            }
            hom.push(row);
        }
        let n = objects.len();
        // The reference indexes the hom-sets as the code it reproduces did.
        #[allow(clippy::needless_range_loop)]
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let (fs, gs) = (&hom[i][j], &hom[j][k]);
                    for f in fs {
                        for g in gs {
                            let fg = c.pre_compose(f, g)?;
                            for f2 in fs {
                                let left = c.pre_compose(&c.addition_for_morphisms(f, f2)?, g)?;
                                let right =
                                    c.addition_for_morphisms(&fg, &c.pre_compose(f2, g)?)?;
                                if !c.is_equal_for_morphisms(&left, &right) {
                                    return Err(axiom("left bilinearity"));
                                }
                            }
                            for g2 in gs {
                                let left = c.pre_compose(f, &c.addition_for_morphisms(g, g2)?)?;
                                let right =
                                    c.addition_for_morphisms(&fg, &c.pre_compose(f, g2)?)?;
                                if !c.is_equal_for_morphisms(&left, &right) {
                                    return Err(axiom("right bilinearity"));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The families with one member from each list, in lexicographic order.
    fn families<M: Clone>(lists: &[Vec<M>]) -> Vec<Vec<M>> {
        let mut out = vec![Vec::new()];
        for list in lists {
            out = out
                .into_iter()
                .flat_map(|prefix| {
                    list.iter().map(move |m| {
                        let mut f = prefix.clone();
                        f.push(m.clone());
                        f
                    })
                })
                .collect();
        }
        out
    }

    fn same<C: Category>(c: &C, a: &[C::Morphism], b: &[C::Morphism]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| c.is_equal_for_morphisms(x, y))
    }

    fn pairwise_distinct<C: Category>(
        c: &C,
        images: &[Vec<C::Morphism>],
        homs: &[Vec<C::Morphism>],
    ) -> Result<bool> {
        let listed: usize = homs.iter().map(Vec::len).sum();
        if images.len() <= listed + 16 {
            return Ok(images
                .iter()
                .enumerate()
                .all(|(i, a)| images[..i].iter().all(|b| !same(c, a, b))));
        }
        let mut seen = std::collections::HashSet::new();
        for image in images {
            let positions = image
                .iter()
                .zip(homs)
                .map(|(x, hom)| {
                    hom.iter()
                        .position(|y| c.is_equal_for_morphisms(x, y))
                        .ok_or(Error::UniversalPropertyFails("missing"))
                })
                .collect::<Result<Vec<usize>>>()?;
            if !seen.insert(positions) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Ok(Ok(()))`: a limit; `Ok(Err(step))`: not one; `Err`: a failure.
    pub fn verify_cone<C: FiniteHomSets>(
        c: &C,
        cone: &ConeOf<C>,
        ends: &[C::Object],
        is_cone: &dyn Fn(&[C::Morphism]) -> bool,
        universal: Option<&Universal<'_, C>>,
        tests: &[C::Object],
        limit: usize,
    ) -> Result<std::result::Result<(), &'static str>> {
        let fails = Error::UniversalPropertyFails;
        if !c.is_well_defined_object(&cone.vertex)
            || !cone.legs.iter().all(|l| c.is_well_defined_morphism(l))
        {
            return Err(fails("well defined"));
        }
        if cone.legs.len() != ends.len()
            || cone
                .legs
                .iter()
                .zip(ends)
                .any(|(l, e)| c.source(l) != cone.vertex || c.range(l) != *e)
        {
            return Err(fails("ends"));
        }
        if !is_cone(&cone.legs) {
            return Err(fails("not a cone"));
        }
        for t in tests {
            let into_vertex = c.morphisms(t, &cone.vertex, limit)?;
            let homs: Vec<Vec<C::Morphism>> = ends
                .iter()
                .map(|e| c.morphisms(t, e, limit))
                .collect::<Result<_>>()?;
            let images: Vec<Vec<C::Morphism>> = into_vertex
                .iter()
                .map(|u| {
                    cone.legs
                        .iter()
                        .map(|l| c.pre_compose(u, l))
                        .collect::<Result<_>>()
                })
                .collect::<Result<_>>()?;
            if !images.iter().all(|image| is_cone(image)) {
                return Err(fails("step 1"));
            }
            if !pairwise_distinct(c, &images, &homs)? {
                return Ok(Err("uniqueness"));
            }
            let families = families(&homs);
            let flags: Vec<bool> = families.iter().map(|f| is_cone(f)).collect();
            if flags.iter().filter(|&&f| f).count() != into_vertex.len() {
                return Ok(Err("existence"));
            }
            let Some(universal) = universal else {
                continue;
            };
            for (family, cone_flag) in families.into_iter().zip(flags) {
                if !cone_flag {
                    if universal(t, &family).is_ok() {
                        return Err(fails("lenient"));
                    }
                    continue;
                }
                let u = match universal(t, &family) {
                    Ok(u) => u,
                    Err(e @ (Error::LimitExceeded { .. } | Error::FinCat(_))) => return Err(e),
                    Err(_) => return Err(fails("error")),
                };
                if c.source(&u) != *t || c.range(&u) != cone.vertex {
                    return Err(fails("ends of u"));
                }
                let image = cone
                    .legs
                    .iter()
                    .map(|l| c.pre_compose(&u, l))
                    .collect::<Result<Vec<_>>>()?;
                if !same(c, &image, &family) {
                    return Err(fails("u ; legs"));
                }
            }
        }
        Ok(Ok(()))
    }

    pub fn limit_cone<C: FiniteHomSets>(
        c: &C,
        cone: &ConeOf<C>,
        condition: &ConeCondition<C::Object, C::Morphism>,
        tests: &[C::Object],
        limit: usize,
    ) -> Result<bool> {
        let is_cone = |family: &[C::Morphism]| condition.is_cone(c, family);
        Ok(verify_cone(c, cone, condition.ends(), &is_cone, None, tests, limit)?.is_ok())
    }

    pub fn limit_for<C: FiniteHomSets>(
        c: &C,
        cone: &ConeOf<C>,
        condition: &ConeCondition<C::Object, C::Morphism>,
        universal: &Universal<'_, C>,
        tests: &[C::Object],
        limit: usize,
    ) -> Result<()> {
        let is_cone = |family: &[C::Morphism]| condition.is_cone(c, family);
        verify_cone(
            c,
            cone,
            condition.ends(),
            &is_cone,
            Some(universal),
            tests,
            limit,
        )?
        .map_err(Error::UniversalPropertyFails)
    }
}

// ---------------------------------------------------------------------
// Fake preadditive structures on matrices.

/// The code of a matrix: its entries as a number in base `p`, the first
/// most significant (its position in the listed hom-set).
fn code(m: &Matrix, p: u32) -> usize {
    m.entries()
        .iter()
        .fold(0, |c, &x| c * p as usize + x as usize)
}

fn decode(c: &MatrixCategory, rows: usize, cols: usize, mut code: usize) -> Matrix {
    let p = c.field().characteristic() as usize;
    let mut entries = vec![0u32; rows * cols];
    for x in entries.iter_mut().rev() {
        *x = (code % p) as u32;
        code /= p;
    }
    c.matrix(rows, cols, entries).unwrap()
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Addition {
    /// The addition of matrices.
    Plain,
    /// `0: 1 → 1` is a `1 × 2` matrix.
    ZeroWrongShape,
    /// `−f` of a `1 × 2` matrix is transposed.
    NegativeNotParallel,
    /// `f + 0 = f + 1` on `1 × 1` matrices.
    ZeroNotNeutral,
    /// `−f = f` (wrong over `F_3`).
    NegativeWrong,
    /// `is_zero` is always `false`.
    IsZeroWrong,
    /// `f + g` of distinct non-zero `1 × 2` matrices is transposed.
    SumNotParallel,
    /// The Heisenberg group times `Z/2` on `2 × 2` matrices over `F_2`: a
    /// group, not abelian.
    NonAbelian,
    /// XOR on `2 × 2` matrices over `F_2` with two intercalates swapped: a
    /// commutative loop, not associative.
    NonAssociative,
    /// `f − g = f + g` (wrong over `F_3`).
    SubtractionWrong,
    /// On `1 × 2` matrices over `F_3`, the addition transported by `σ = −1`
    /// on the line of `(1, 2)`: an abelian group, homogeneous, so the
    /// first failure is left bilinearity.
    TwistedRows,
    /// The same on `2 × 1` matrices: right bilinearity fails first.
    TwistedColumns,
    /// `Hom(1, 1)` over `F_3` is listed without `2`.
    Unlisted,
    /// `x + y = z` for these codes on matrices of this shape.
    Cell((usize, usize), usize, usize, usize),
    /// `−x = z` for these codes.
    Negative((usize, usize), usize, usize),
}

#[derive(Clone, Copy, Debug)]
struct FakeMatrices {
    m: MatrixCategory,
    addition: Addition,
}

impl FakeMatrices {
    fn new(p: u32, addition: Addition) -> Self {
        Self {
            m: mat(p),
            addition,
        }
    }
    fn p(&self) -> u32 {
        self.m.field().characteristic()
    }
    /// The shape whose addition is transported by `σ`.
    fn twisted(&self) -> Option<(usize, usize)> {
        match self.addition {
            Addition::TwistedRows => Some((1, 2)),
            Addition::TwistedColumns => Some((2, 1)),
            _ => None,
        }
    }
    /// `σ` on codes of `F_3^2`: swaps `(1, 2) = 5` and `(2, 1) = 7`.
    fn sigma(x: usize) -> usize {
        match x {
            5 => 7,
            7 => 5,
            x => x,
        }
    }
}

impl Category for FakeMatrices {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.m.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.m.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.m.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.m.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        self.m.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        self.m.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.m.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for FakeMatrices {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        let mut listed = self.m.morphisms(a, b, limit)?;
        if self.addition == Addition::Unlisted && (*a, *b) == (1, 1) {
            listed.pop();
        }
        Ok(listed)
    }
}

impl PreAdditive for FakeMatrices {
    fn zero_morphism(&self, a: &usize, b: &usize) -> Result<Matrix> {
        if self.addition == Addition::ZeroWrongShape && (*a, *b) == (1, 1) {
            return self.m.zero_morphism(&1, &2);
        }
        self.m.zero_morphism(a, b)
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        let m = &self.m;
        let plain = m.addition_for_morphisms(f, g)?;
        let p = self.p();
        let shape = (f.rows(), f.cols());
        let (x, y) = (code(f, p), code(g, p));
        Ok(match self.addition {
            Addition::ZeroNotNeutral if shape == (1, 1) && y == 0 => {
                m.addition_for_morphisms(&plain, &m.identity_morphism(&1))?
            }
            Addition::SumNotParallel if shape == (1, 2) && x != y && x != 0 && y != 0 => {
                plain.transpose()
            }
            Addition::NonAbelian if shape == (2, 2) => {
                let (a, b, c, d) = (f.entry(0, 0), f.entry(0, 1), f.entry(1, 0), f.entry(1, 1));
                let (a2, b2, c2, d2) = (g.entry(0, 0), g.entry(0, 1), g.entry(1, 0), g.entry(1, 1));
                m.matrix(
                    2,
                    2,
                    vec![
                        (a + a2) % 2,
                        (b + b2) % 2,
                        (c + c2 + a * b2) % 2,
                        (d + d2) % 2,
                    ],
                )?
            }
            Addition::NonAssociative if shape == (2, 2) => {
                let swapped = match (x.min(y), x.max(y)) {
                    (1, 4) | (2, 7) => Some(6),
                    (1, 7) | (2, 4) => Some(5),
                    _ => None,
                };
                swapped.map_or(plain, |z| decode(m, 2, 2, z))
            }
            Addition::TwistedRows | Addition::TwistedColumns if self.twisted() == Some(shape) => {
                let (sx, sy) = (
                    decode(m, shape.0, shape.1, Self::sigma(x)),
                    decode(m, shape.0, shape.1, Self::sigma(y)),
                );
                let sum = code(&m.addition_for_morphisms(&sx, &sy)?, p);
                decode(m, shape.0, shape.1, Self::sigma(sum))
            }
            Addition::Cell(at, a, b, z) if at == shape && x == a && y == b => {
                decode(m, shape.0, shape.1, z)
            }
            _ => plain,
        })
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        let m = &self.m;
        let shape = (f.rows(), f.cols());
        match self.addition {
            Addition::NegativeNotParallel if shape == (1, 2) => {
                Ok(m.additive_inverse_for_morphisms(f)?.transpose())
            }
            Addition::NegativeWrong => Ok(f.clone()),
            Addition::NonAbelian if shape == (2, 2) => {
                // `(a, b, c, d)^{-1} = (a, b, c + ab, d)` over `F_2`.
                let (a, b) = (f.entry(0, 0), f.entry(0, 1));
                let (c, d) = (f.entry(1, 0), f.entry(1, 1));
                m.matrix(2, 2, vec![a, b, (c + a * b) % 2, d])
            }
            Addition::Negative(at, x, z) if at == shape && code(f, self.p()) == x => {
                Ok(decode(m, shape.0, shape.1, z))
            }
            _ => m.additive_inverse_for_morphisms(f),
        }
    }
    fn subtraction_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        if self.addition == Addition::SubtractionWrong {
            return self.m.addition_for_morphisms(f, g);
        }
        let minus_g = self.additive_inverse_for_morphisms(g)?;
        self.addition_for_morphisms(f, &minus_g)
    }
    fn is_zero_for_morphisms(&self, f: &Matrix) -> Result<bool> {
        if self.addition == Addition::IsZeroWrong {
            return Ok(false);
        }
        let zero = self.zero_morphism(&f.rows(), &f.cols())?;
        Ok(self.is_equal_for_morphisms(f, &zero))
    }
}

#[test]
fn preadditive_axioms_reject_each_broken_law() {
    let objects = [0, 1, 2];
    for p in [2, 3] {
        check::preadditive_axioms(&FakeMatrices::new(p, Addition::Plain), &objects, LIMIT).unwrap();
    }
    let cases = [
        (
            2,
            Addition::ZeroWrongShape,
            "0 is not a well-defined morphism a → b",
        ),
        (
            2,
            Addition::NegativeNotParallel,
            "−f is not a well-defined morphism parallel to f",
        ),
        (2, Addition::ZeroNotNeutral, "f + 0 ≠ f"),
        (3, Addition::NegativeWrong, "f + (−f) ≠ 0"),
        (2, Addition::IsZeroWrong, "is_zero does not tell 0"),
        (
            2,
            Addition::SumNotParallel,
            "f + g is not a well-defined morphism parallel to f",
        ),
        (2, Addition::NonAbelian, "f + g ≠ g + f"),
        (2, Addition::NonAssociative, "(f + g) + h ≠ f + (g + h)"),
        (3, Addition::SubtractionWrong, "f − g ≠ f + (−g)"),
        (3, Addition::TwistedRows, "(f + f') ; g ≠ f ; g + f' ; g"),
        (3, Addition::TwistedColumns, "f ; (g + g') ≠ f ; g + f ; g'"),
    ];
    for (p, addition, expected) in cases {
        let fake = FakeMatrices::new(p, addition);
        assert_eq!(
            failure(check::preadditive_axioms(&fake, &objects, LIMIT)),
            expected,
            "{addition:?}"
        );
        // The category is unchanged, and the opposite fails as well.
        check::category_axioms(&fake, &[0, 1], LIMIT).unwrap();
        assert!(check::preadditive_axioms(&Opposite(fake), &objects, LIMIT).is_err());
    }
    // The old version rejects them too (checked over `F_2`, where it is
    // cheap; over `F_3` it adds `81³` triples in `Hom(2, 2)`).
    for (p, addition, _) in cases.iter().filter(|case| case.0 == 2) {
        let fake = FakeMatrices::new(*p, *addition);
        assert!(old::preadditive_axioms(&fake, &objects, LIMIT).is_err());
    }
    // A listing that misses `−1 = 2`: the old version, which never looks
    // a sum up, accepted it; the tables report it.
    let unlisted = FakeMatrices::new(3, Addition::Unlisted);
    old::preadditive_axioms(&unlisted, &[0, 1], LIMIT).unwrap();
    assert_eq!(
        failure(check::preadditive_axioms(&unlisted, &[0, 1], LIMIT)),
        "−f is not among the listed morphisms a → b"
    );
}

/// The tables decide the same as computing both sides, on random changes
/// of one sum or one negative (over `F_2`, objects `0, 1, 2`, and over
/// `F_3`, objects `0, 1`).
#[test]
fn preadditive_axioms_agree_with_the_old_version() {
    let mut rng = Rng(23);
    let mut failures = 0;
    for round in 0..160 {
        let (p, objects) = if round % 2 == 0 {
            (2, vec![0, 1, 2])
        } else {
            (3, vec![0, 1])
        };
        let shapes: &[(usize, usize)] = if p == 2 {
            &[(1, 1), (1, 2), (2, 1), (2, 2)]
        } else {
            &[(1, 1)]
        };
        let shape = shapes[rng.below(shapes.len())];
        let size = (p as usize).pow((shape.0 * shape.1) as u32);
        let addition = if rng.below(4) == 0 {
            Addition::Negative(shape, rng.below(size), rng.below(size))
        } else {
            Addition::Cell(shape, rng.below(size), rng.below(size), rng.below(size))
        };
        let fake = FakeMatrices::new(p, addition);
        let new = check::preadditive_axioms(&fake, &objects, LIMIT);
        let old = old::preadditive_axioms(&fake, &objects, LIMIT);
        assert_eq!(new.is_ok(), old.is_ok(), "{addition:?}: {new:?} vs {old:?}");
        failures += usize::from(new.is_err());
    }
    // Most changes break a law; some change nothing.
    assert!(failures > 100 && failures < 160, "{failures}");
}

// ---------------------------------------------------------------------
// Fake categories (finite sets with a changed composite, identity or
// listing) for the category axioms.

#[derive(Clone, Debug, Default)]
struct Perturbed {
    /// `f ; g = h`.
    composite: Option<(FinMap, FinMap, FinMap)>,
    /// `id_a = f`.
    identity: Option<(usize, FinMap)>,
    /// `Hom(a, b)` lists its morphism at this position twice.
    duplicate: Option<(usize, usize, usize)>,
    /// `Hom(a, b)` lists this morphism too.
    extra: Option<(usize, usize, FinMap)>,
}

impl Category for Perturbed {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source()
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range()
    }
    fn identity_morphism(&self, a: &usize) -> FinMap {
        match &self.identity {
            Some((b, f)) if b == a => f.clone(),
            _ => FinSets.identity_morphism(a),
        }
    }
    fn pre_compose(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        match &self.composite {
            Some((f2, g2, h)) if f == f2 && g == g2 => Ok(h.clone()),
            _ => FinSets.pre_compose(f, g),
        }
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

impl FiniteHomSets for Perturbed {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        let mut listed = FinSets.morphisms(a, b, limit)?;
        if let Some((a2, b2, at)) = self.duplicate
            && (a2, b2) == (*a, *b)
            && at < listed.len()
        {
            let copy = listed[at].clone();
            listed.push(copy);
        }
        if let Some((a2, b2, f)) = &self.extra
            && (*a2, *b2) == (*a, *b)
        {
            listed.push(f.clone());
        }
        Ok(listed)
    }
}

#[test]
fn category_axioms_agree_with_the_old_version() {
    let objects = [0, 1, 2, 3];
    let mut rng = Rng(5);
    let mut failures = 0;
    for round in 0..120 {
        let mut c = Perturbed::default();
        let (a, b, d) = (1 + rng.below(3), 1 + rng.below(3), 1 + rng.below(3));
        match round % 4 {
            0 => {
                let (f, g) = (rng.map(a, b), rng.map(b, d));
                // Mostly a wrong composite with the right ends.
                let range = if rng.below(8) == 0 { d + 1 } else { d };
                c.composite = Some((f, g, rng.map(a, range)));
            }
            1 => c.identity = Some((a, rng.map(a, a))),
            2 => {
                c.duplicate = Some((a, b, rng.below(b.pow(a as u32))));
                if rng.below(2) == 0 {
                    c.composite = Some((rng.map(a, b), rng.map(b, d), rng.map(a, d)));
                }
            }
            _ => {
                let range = b + rng.below(2);
                c.extra = Some((a, b, rng.map(a, range)));
            }
        }
        let new = check::category_axioms(&c, &objects, LIMIT);
        let old = old::category_axioms(&c, &objects, LIMIT);
        assert_eq!(new.is_ok(), old.is_ok(), "{c:?}: {new:?} vs {old:?}");
        failures += usize::from(new.is_err());
    }
    assert!(failures > 40 && failures < 120, "{failures}");
}

/// A composite that is not listed: the old version, which never looks a
/// composite up, accepted it; the tables report it.
#[test]
fn category_axioms_report_unlisted_composites() {
    /// Finite sets where `Hom(1, 2)` misses the map `0 ↦ 1`, reached as
    /// `(0 ↦ 0) ; swap`.
    struct Missing;
    impl Category for Missing {
        type Object = usize;
        type Morphism = FinMap;
        fn source(&self, f: &FinMap) -> usize {
            f.source()
        }
        fn range(&self, f: &FinMap) -> usize {
            f.range()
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
    impl FiniteHomSets for Missing {
        fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
            let mut listed = FinSets.morphisms(a, b, limit)?;
            if (*a, *b) == (1, 2) {
                listed.retain(|f| f.images() != [1]);
            }
            Ok(listed)
        }
    }
    old::category_axioms(&Missing, &[1, 2], LIMIT).unwrap();
    assert_eq!(
        failure(check::category_axioms(&Missing, &[1, 2], LIMIT)),
        "a composite f ; g is not among the listed morphisms from the source of f to the range of g"
    );
}

// ---------------------------------------------------------------------
// Non-functors and non-natural transformations.

/// Finite sets with at most 4 elements as the well-defined objects.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Small;
impl Category for Small {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source()
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range()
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
        *a <= 4
    }
    fn is_well_defined_morphism(&self, f: &FinMap) -> bool {
        f.source() <= 4 && f.range() <= 4 && FinSets.is_well_defined_morphism(f)
    }
}
impl FiniteHomSets for Small {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        FinSets.morphisms(a, b, limit)
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Fault {
    /// The identity functor.
    None,
    /// `n ↦ n + 2`, into [`Small`].
    Object,
    /// `F(id_2) = swap`.
    Identity,
    /// Bijections as themselves, every other map as the constant `0`.
    Composite,
    /// Maps into `2`, but the identity, go into `3`.
    Ends,
    /// Maps out of `3`, but the identity, go out of `4` (`3 ↦ 0`).
    Source,
    /// `F(0 ↦ 0, 1 ↦ 1: 2 → 3) = (0 ↦ 0, 1 ↦ 2)`.
    Twist,
    /// `F(f) = images` of this map for the listed map `f` (by code).
    Image(usize, usize, usize, FinMap),
}

#[derive(Clone, Debug)]
struct Faulty(Fault);

impl Functor for Faulty {
    type Source = FinSets;
    type Range = Small;
    fn source_category(&self) -> &FinSets {
        &FinSets
    }
    fn range_category(&self) -> &Small {
        &Small
    }
    fn apply_object(&self, &n: &usize) -> Result<usize> {
        Ok(if self.0 == Fault::Object { n + 2 } else { n })
    }
    fn apply_morphism(&self, f: &FinMap) -> Result<FinMap> {
        let (n, m) = (f.source(), f.range());
        Ok(match &self.0 {
            Fault::Object => {
                let mut images = f.images().to_vec();
                images.extend([m as u32, m as u32 + 1]);
                map(n + 2, m + 2, &images)
            }
            Fault::Identity if *f == FinSets.identity_morphism(&2) => map(2, 2, &[1, 0]),
            Fault::Composite => {
                let mut seen = vec![false; m];
                let bijective = n == m
                    && f.images()
                        .iter()
                        .all(|&y| !std::mem::replace(&mut seen[y as usize], true));
                if bijective {
                    f.clone()
                } else {
                    map(n, m, &vec![0; n])
                }
            }
            Fault::Ends if m == 2 && *f != FinSets.identity_morphism(&2) => map(n, 3, f.images()),
            Fault::Source if n == 3 && *f != FinSets.identity_morphism(&3) => {
                let mut images = f.images().to_vec();
                images.push(0);
                map(4, m, &images)
            }
            Fault::Twist if f.images() == [0, 1] && m == 3 => map(2, 3, &[0, 2]),
            Fault::Image(a, b, at, image)
                if (n, m) == (*a, *b)
                    && f.images().iter().fold(0, |c, &x| c * m + x as usize) == *at =>
            {
                image.clone()
            }
            _ => f.clone(),
        })
    }
}

#[test]
fn functor_axioms_reject_non_functors() {
    let objects = [0, 1, 2, 3];
    check::functor_axioms(&Faulty(Fault::None), &objects, LIMIT).unwrap();
    for (fault, expected) in [
        (Fault::Object, "F a is not a well-defined object"),
        (Fault::Identity, "F(id_a) ≠ id_{F a}"),
        (Fault::Composite, "F(f ; g) ≠ F f ; F g"),
        (
            Fault::Ends,
            "F f is not a well-defined morphism from F a to F b",
        ),
        (
            Fault::Source,
            "F f is not a well-defined morphism from F a to F b",
        ),
        (Fault::Twist, "F(f ; g) ≠ F f ; F g"),
    ] {
        let functor = Faulty(fault.clone());
        assert_eq!(
            failure(check::functor_axioms(&functor, &objects, LIMIT)),
            expected,
            "{fault:?}"
        );
        assert!(old::functor_axioms(&functor, &objects, LIMIT).is_err());
    }
}

/// The new and old functor checks agree on random changes of the image of
/// one morphism, and on the functors of this crate.
#[test]
fn functor_axioms_agree_with_the_old_version() {
    let objects = [0, 1, 2, 3];
    let mut rng = Rng(31);
    let mut failures = 0;
    for _ in 0..100 {
        let (a, b) = (rng.below(4), 1 + rng.below(3));
        let at = rng.below(b.pow(a as u32));
        // Mostly the right ends, sometimes not.
        let (n, m) = if rng.below(6) == 0 {
            (a, b + 1)
        } else {
            (a, b)
        };
        let image = rng.map(n, m);
        let functor = Faulty(Fault::Image(a, b, at, image));
        let new = check::functor_axioms(&functor, &objects, LIMIT);
        let old = old::functor_axioms(&functor, &objects, LIMIT);
        assert_eq!(new.is_ok(), old.is_ok(), "{functor:?}: {new:?} vs {old:?}");
        failures += usize::from(new.is_err());
    }
    assert!(failures > 30 && failures < 100, "{failures}");
    for p in [2, 3] {
        let l = Linearization::new(mat(p));
        check::functor_axioms(&l, &objects, LIMIT).unwrap();
        old::functor_axioms(&l, &objects, LIMIT).unwrap();
    }
    let hom = Representable::new(FinSets, 2, LIMIT);
    check::functor_axioms(&hom, &objects, LIMIT).unwrap();
    old::functor_axioms(&hom, &objects, LIMIT).unwrap();
}

/// `η_n: n → n + 1`, `x ↦ x` (wrong ends), or `x ↦ 0` (not natural).
struct Components {
    identity: IdentityFunctor<FinSets>,
    wrong_ends: bool,
}

impl NaturalTransformation for Components {
    type SourceFunctor = IdentityFunctor<FinSets>;
    type RangeFunctor = IdentityFunctor<FinSets>;
    fn source_functor(&self) -> &Self::SourceFunctor {
        &self.identity
    }
    fn range_functor(&self) -> &Self::RangeFunctor {
        &self.identity
    }
    fn component(&self, &n: &usize) -> Result<FinMap> {
        Ok(if self.wrong_ends {
            map(n, n + 1, &(0..n as u32).collect::<Vec<_>>())
        } else {
            map(n, n, &vec![0; n])
        })
    }
}

#[test]
fn naturality_rejects_non_natural_transformations() {
    let objects = [0, 1, 2];
    for (wrong_ends, expected) in [
        (
            true,
            "a component η_a is not a well-defined morphism from F a to G a",
        ),
        (false, "naturality: F f ; η_b ≠ η_a ; G f"),
    ] {
        let eta = Components {
            identity: IdentityFunctor(FinSets),
            wrong_ends,
        };
        assert_eq!(failure(check::naturality(&eta, &objects, LIMIT)), expected);
    }
}

// ---------------------------------------------------------------------
// Preservation: images that are not cones, and inputs that are not cones.

#[test]
fn images_that_are_not_cones_are_axiom_failures() {
    let not_a_cone = "a functor takes a cone to a family that is not a cone";
    // The equalizer `0, 1: 2 → 3` of `(0, 1, 1)` and `(0, 1, 0)` goes to a
    // map that does not equalize them.
    let pair = [map(3, 2, &[0, 1, 1]), map(3, 2, &[0, 1, 0])];
    assert_eq!(FinSets.equalizer(&pair).unwrap().legs[0].images(), &[0, 1]);
    assert_eq!(
        check::preserves_equalizer(&Faulty(Fault::Twist), &pair, &[0, 1, 2], LIMIT),
        Err(Error::AxiomFails(not_a_cone))
    );
    assert!(check::preserves_equalizer(&Faulty(Fault::None), &pair, &[0, 1, 2], LIMIT).unwrap());
    // The projections of `2 × 2` go into `3`, not into `F 2 = 2`.
    assert_eq!(
        check::preserves_direct_product(&Faulty(Fault::Ends), &[2, 2], &[0, 1], LIMIT),
        Err(Error::AxiomFails(not_a_cone))
    );
    // The equations' morphisms `F f` do not go out of `F A = 3`.
    assert_eq!(
        check::preserves_equalizer(&Faulty(Fault::Source), &pair, &[0, 1], LIMIT),
        Err(Error::AxiomFails(not_a_cone))
    );
    // `F(2 × 2) = 6` is not an object of `Small`.
    assert_eq!(
        check::preserves_direct_product(&Faulty(Fault::Object), &[2, 2], &[0, 1], LIMIT),
        Err(Error::AxiomFails(not_a_cone))
    );
    // A cone whose legs do not go out of its vertex is not a cone.
    let product = FinSets.direct_product(&[2, 2]).unwrap();
    let elsewhere = Cone {
        vertex: 5usize,
        legs: product.legs.clone(),
    };
    let condition = ConeCondition::product(&[2, 2]);
    let identity = IdentityFunctor(FinSets);
    assert_eq!(
        check::preserves_limit(&identity, &elsewhere, &condition, &[0, 1], LIMIT),
        Err(Error::NotACone)
    );
    assert!(check::preserves_limit(&identity, &product, &condition, &[0, 1], LIMIT).unwrap());
}

// ---------------------------------------------------------------------
// limit_cone: random cones, against the old version.

/// A random cone of `c` (finite sets or their opposite, whose morphisms
/// `a → b` `arrow` draws, `None` if there is none), of a random shape:
/// legs `u ; λ` through a limit `λ` for a random `u`, so a limit iff `u` is
/// invertible, or random legs (mostly not cones under equations).
type Arrow<'a> = &'a dyn Fn(&mut Rng, usize, usize) -> Option<FinMap>;
fn random_cone<C>(
    c: &C,
    rng: &mut Rng,
    arrow: Arrow<'_>,
) -> Option<(ConeOf<C>, ConeCondition<usize, FinMap>)>
where
    C: Category<Object = usize, Morphism = FinMap>
        + HasDirectProducts
        + HasEqualizers
        + HasFiberProducts,
{
    let small = |rng: &mut Rng| 1 + rng.below(3);
    let (condition, limit) = match rng.below(3) {
        0 => {
            let factors = vec![small(rng), small(rng)];
            let product = c.direct_product(&factors).ok()?;
            (ConeCondition::product(&factors), product)
        }
        1 => {
            let (a, b) = (small(rng), small(rng));
            let pair = [arrow(rng, a, b)?, arrow(rng, a, b)?];
            let equalizer = c.equalizer(&pair).ok()?;
            (ConeCondition::equalizer(c, &pair).ok()?, equalizer)
        }
        _ => {
            let b = small(rng);
            let (a1, a2) = (small(rng), small(rng));
            let cospan = [arrow(rng, a1, b)?, arrow(rng, a2, b)?];
            let fiber_product = c.fiber_product(&cospan).ok()?;
            (
                ConeCondition::fiber_product(c, &cospan).ok()?,
                fiber_product,
            )
        }
    };
    if rng.below(4) == 0 {
        let vertex = rng.below(5);
        let legs = condition
            .ends()
            .iter()
            .map(|&e| arrow(rng, vertex, e))
            .collect::<Option<Vec<_>>>()?;
        return Some((Cone { vertex, legs }, condition));
    }
    let vertex = if rng.below(2) == 0 {
        limit.vertex
    } else {
        rng.below(5)
    };
    let u = arrow(rng, vertex, limit.vertex)?;
    let legs = limit
        .legs
        .iter()
        .map(|l| c.pre_compose(&u, l))
        .collect::<Result<Vec<_>>>()
        .ok()?;
    Some((Cone { vertex, legs }, condition))
}

#[test]
fn limit_cone_agrees_with_the_old_version() {
    let mut rng = Rng(41);
    let tests = [0, 1, 2];
    let (mut limits, mut not_limits, mut errors) = (0, 0, 0);
    let into = |rng: &mut Rng, a: usize, b: usize| (a == 0 || b > 0).then(|| rng.map(a, b));
    let out_of = |rng: &mut Rng, a: usize, b: usize| (b == 0 || a > 0).then(|| rng.map(b, a));
    for round in 0..400 {
        let answers = if round % 2 == 0 {
            random_cone(&FinSets, &mut rng, &into).map(|(cone, condition)| {
                (
                    check::limit_cone(&FinSets, &cone, &condition, &tests, LIMIT),
                    old::limit_cone(&FinSets, &cone, &condition, &tests, LIMIT),
                )
            })
        } else {
            // Colimits of finite sets: limits of the opposite category.
            let op = Opposite(FinSets);
            random_cone(&op, &mut rng, &out_of).map(|(cone, condition)| {
                (
                    check::limit_cone(&op, &cone, &condition, &tests, LIMIT),
                    old::limit_cone(&op, &cone, &condition, &tests, LIMIT),
                )
            })
        };
        let Some((new, old)) = answers else {
            continue;
        };
        assert_eq!(new.is_ok(), old.is_ok(), "{new:?} vs {old:?}");
        if let (Ok(new), Ok(old)) = (&new, &old) {
            assert_eq!(new, old);
        }
        match new {
            Ok(true) => limits += 1,
            Ok(false) => not_limits += 1,
            Err(_) => errors += 1,
        }
    }
    assert!(
        limits > 50 && not_limits > 100 && errors > 10,
        "{limits} {not_limits} {errors}"
    );
}

/// `limit_cone` says `false` for a cone that is not a limit, and refuses a
/// family that is not a cone.
#[test]
fn limit_cone_answers() {
    let product = FinSets.direct_product(&[2, 2]).unwrap();
    let condition = ConeCondition::product(&[2, 2]);
    assert!(check::limit_cone(&FinSets, &product, &condition, &[0, 1, 2], LIMIT).unwrap());
    // Three points with jointly injective legs: too few morphisms from 1.
    let three = Cone {
        vertex: 3usize,
        legs: vec![map(3, 2, &[0, 1, 1]), map(3, 2, &[0, 0, 1])],
    };
    assert!(!check::limit_cone(&FinSets, &three, &condition, &[1], LIMIT).unwrap());
    // `true` against the test objects `{0}` only, which do not detect
    // isomorphisms: a necessary condition, not an answer.
    assert!(check::limit_cone(&FinSets, &three, &condition, &[0], LIMIT).unwrap());
    let pair = [map(2, 2, &[0, 1]), map(2, 2, &[1, 0])];
    let equalizer = ConeCondition::equalizer(&FinSets, &pair).unwrap();
    let identity = Cone {
        vertex: 2usize,
        legs: vec![FinSets.identity_morphism(&2)],
    };
    assert!(matches!(
        check::limit_cone(&FinSets, &identity, &equalizer, &[1], LIMIT),
        Err(Error::UniversalPropertyFails(_))
    ));
}

// ---------------------------------------------------------------------
// Universal morphisms with faults, against the old version (steps 4 and 5
// with the cone flags from classes).

#[derive(Clone, Copy, Debug)]
enum Universal {
    Right,
    /// An error for the cones whose first leg has this image at `0`.
    Refuses(u32),
    /// Some morphism for the non-cones too.
    Lenient,
    /// The constant `0` for the cones whose first leg has this image at
    /// `0`.
    Wrong(u32),
}

#[derive(Clone, Copy, Debug)]
struct FaultyLimits(Universal);

impl FaultyLimits {
    fn fault(
        &self,
        test: usize,
        tau: &[FinMap],
        vertex: usize,
        right: Result<FinMap>,
    ) -> Result<FinMap> {
        let first = tau.first().and_then(|t| t.images().first().copied());
        match (self.0, right) {
            (Universal::Refuses(x), Ok(_)) if first == Some(x) => Err(Error::NotACone),
            (Universal::Wrong(x), Ok(_)) if first == Some(x) && (vertex > 0 || test == 0) => {
                Ok(map(test, vertex, &vec![0; test]))
            }
            (Universal::Lenient, Err(_)) if vertex > 0 || test == 0 => {
                Ok(map(test, vertex, &vec![0; test]))
            }
            (_, right) => right,
        }
    }
}

impl Category for FaultyLimits {
    type Object = usize;
    type Morphism = FinMap;
    fn source(&self, f: &FinMap) -> usize {
        f.source()
    }
    fn range(&self, f: &FinMap) -> usize {
        f.range()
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

impl FiniteHomSets for FaultyLimits {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<FinMap>> {
        FinSets.morphisms(a, b, limit)
    }
}

impl HasEqualizers for FaultyLimits {
    fn equalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        FinSets.equalizer(morphisms)
    }
    fn universal_morphism_into_equalizer(
        &self,
        morphisms: &[FinMap],
        equalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        let right = FinSets.universal_morphism_into_equalizer(morphisms, equalizer, tau);
        self.fault(
            tau.source(),
            std::slice::from_ref(tau),
            equalizer.vertex,
            right,
        )
    }
}

impl HasFiberProducts for FaultyLimits {
    fn fiber_product(&self, diagram: &[FinMap]) -> Result<ConeOf<Self>> {
        FinSets.fiber_product(diagram)
    }
    fn universal_morphism_into_fiber_product(
        &self,
        diagram: &[FinMap],
        fiber_product: &ConeOf<Self>,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        let right = FinSets.universal_morphism_into_fiber_product(diagram, fiber_product, tau);
        let test = tau.first().map_or(0, FinMap::source);
        self.fault(test, tau, fiber_product.vertex, right)
    }
}

#[test]
fn universal_checks_agree_with_the_old_version() {
    let mut rng = Rng(59);
    let tests = [0, 1, 2];
    let mut failures = 0;
    for round in 0..120 {
        let universal = match round % 4 {
            0 => Universal::Right,
            1 => Universal::Refuses(rng.below(3) as u32),
            2 => Universal::Lenient,
            _ => Universal::Wrong(rng.below(3) as u32),
        };
        let c = FaultyLimits(universal);
        let (a, b) = (1 + rng.below(3), 1 + rng.below(3));
        let (new, old) = if round % 2 == 0 {
            let pair = [rng.map(a, b), rng.map(a, b)];
            let cone = c.equalizer(&pair).unwrap();
            let condition = ConeCondition::equalizer(&c, &pair).unwrap();
            let into = |_: &usize, tau: &[FinMap]| {
                c.universal_morphism_into_equalizer(&pair, &cone, &tau[0])
            };
            (
                check::equalizer(&c, &pair, &tests, LIMIT),
                old::limit_for(&c, &cone, &condition, &into, &tests, LIMIT),
            )
        } else {
            let a2 = 1 + rng.below(3);
            let cospan = [rng.map(a, b), rng.map(a2, b)];
            let cone = c.fiber_product(&cospan).unwrap();
            let condition = ConeCondition::fiber_product(&c, &cospan).unwrap();
            let into = |_: &usize, tau: &[FinMap]| {
                c.universal_morphism_into_fiber_product(&cospan, &cone, tau)
            };
            (
                check::fiber_product(&c, &cospan, &tests, LIMIT),
                old::limit_for(&c, &cone, &condition, &into, &tests, LIMIT),
            )
        };
        assert_eq!(
            new.is_ok(),
            old.is_ok(),
            "{universal:?}: {new:?} vs {old:?}"
        );
        if let (Err(Error::UniversalPropertyFails(_)), Err(e)) = (&new, &old) {
            assert!(matches!(e, Error::UniversalPropertyFails(_)));
        }
        failures += usize::from(new.is_err());
    }
    assert!(failures > 20 && failures < 100, "{failures}");
}

// ---------------------------------------------------------------------
// Wrong biproducts, kernels and cokernels, on matrices over F_2 and F_3.

#[derive(Clone, Copy, Debug, PartialEq)]
enum Wrong {
    None,
    /// One projection too few.
    Count,
    /// The projections exchanged.
    Swapped,
    /// `F_2 ⊕ … = F_2^2` for one summand: `ι ; π = id` but `π ; ι ≠ id`.
    NotSplit,
    /// The universal morphism into the sum is `0`.
    Into,
    /// The universal morphism out of the sum is `0`.
    From,
    /// The kernel embedding (cokernel projection) twice, stacked.
    Doubled,
    /// The kernel (cokernel) is the zero object.
    Zero,
    /// The kernel embedding is the identity (the cokernel projection too).
    Identity,
    /// The lift (colift) is `0`.
    Lift,
    /// The lift (colift) exists for every morphism.
    Lenient,
}

#[derive(Clone, Copy, Debug)]
struct WrongMatrices {
    m: MatrixCategory,
    wrong: Wrong,
}

impl Category for WrongMatrices {
    type Object = usize;
    type Morphism = Matrix;
    fn source(&self, f: &Matrix) -> usize {
        self.m.source(f)
    }
    fn range(&self, f: &Matrix) -> usize {
        self.m.range(f)
    }
    fn identity_morphism(&self, a: &usize) -> Matrix {
        self.m.identity_morphism(a)
    }
    fn pre_compose(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.m.pre_compose(f, g)
    }
    fn is_equal_for_morphisms(&self, f: &Matrix, g: &Matrix) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &usize) -> bool {
        self.m.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &Matrix) -> bool {
        self.m.is_well_defined_morphism(f)
    }
}

impl FiniteHomSets for WrongMatrices {
    fn morphisms(&self, a: &usize, b: &usize, limit: usize) -> Result<Vec<Matrix>> {
        self.m.morphisms(a, b, limit)
    }
}

impl PreAdditive for WrongMatrices {
    fn zero_morphism(&self, a: &usize, b: &usize) -> Result<Matrix> {
        self.m.zero_morphism(a, b)
    }
    fn addition_for_morphisms(&self, f: &Matrix, g: &Matrix) -> Result<Matrix> {
        self.m.addition_for_morphisms(f, g)
    }
    fn additive_inverse_for_morphisms(&self, f: &Matrix) -> Result<Matrix> {
        self.m.additive_inverse_for_morphisms(f)
    }
}

impl HasDirectSums for WrongMatrices {
    fn direct_sum(&self, summands: &[usize]) -> Result<BiproductOf<Self>> {
        let mut sum = self.m.direct_sum(summands)?;
        match self.wrong {
            Wrong::Count => {
                sum.projections.pop();
            }
            Wrong::Swapped => sum.projections.reverse(),
            Wrong::NotSplit => {
                let n: usize = summands.iter().sum();
                let pi = self.m.matrix(n + 1, n, {
                    let mut e = vec![0; (n + 1) * n];
                    for i in 0..n {
                        e[i * n + i] = 1;
                    }
                    e
                })?;
                return Ok(Biproduct {
                    vertex: n + 1,
                    injections: vec![pi.transpose()],
                    projections: vec![pi],
                });
            }
            _ => {}
        }
        Ok(sum)
    }
    fn universal_morphism_into_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let u = self.m.universal_morphism_into_direct_sum(sum, test, tau)?;
        if self.wrong == Wrong::Into {
            return self.m.zero_morphism(test, &sum.vertex);
        }
        Ok(u)
    }
    fn universal_morphism_from_direct_sum(
        &self,
        sum: &BiproductOf<Self>,
        test: &usize,
        tau: &[Matrix],
    ) -> Result<Matrix> {
        let u = self.m.universal_morphism_from_direct_sum(sum, test, tau)?;
        if self.wrong == Wrong::From {
            return self.m.zero_morphism(&sum.vertex, test);
        }
        Ok(u)
    }
}

impl HasKernels for WrongMatrices {
    fn kernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let k = self.m.kernel(f)?;
        let a = f.rows();
        Ok(match self.wrong {
            Wrong::Doubled => {
                let iota = &k.legs[0];
                let mut entries = iota.entries().to_vec();
                entries.extend_from_slice(iota.entries());
                Cone {
                    vertex: 2 * k.vertex,
                    legs: vec![self.m.matrix(2 * k.vertex, a, entries)?],
                }
            }
            Wrong::Zero => Cone {
                vertex: 0,
                legs: vec![self.m.zero_morphism(&0, &a)?],
            },
            Wrong::Identity => Cone {
                vertex: a,
                legs: vec![self.m.identity_morphism(&a)],
            },
            _ => k,
        })
    }
    fn kernel_lift(&self, f: &Matrix, kernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        match self.wrong {
            Wrong::Lift => {
                self.m.kernel_lift(f, kernel, tau)?;
                self.m.zero_morphism(&tau.rows(), &kernel.vertex)
            }
            Wrong::Lenient => self
                .m
                .kernel_lift(f, kernel, tau)
                .or_else(|_| self.m.zero_morphism(&tau.rows(), &kernel.vertex)),
            Wrong::Doubled | Wrong::Zero | Wrong::Identity => {
                // Some preimage, or an error for a non-cone.
                if !self.m.is_zero_for_morphisms(&self.m.pre_compose(tau, f)?)? {
                    return Err(Error::NotACone);
                }
                use caylex_cap::HasLifts;
                self.m.lift(tau, &kernel.legs[0])?.ok_or(Error::NoLift)
            }
            _ => self.m.kernel_lift(f, kernel, tau),
        }
    }
}

impl HasCokernels for WrongMatrices {
    fn cokernel(&self, f: &Matrix) -> Result<ConeOf<Self>> {
        let q = self.m.cokernel(f)?;
        let b = f.cols();
        Ok(match self.wrong {
            Wrong::Doubled => {
                let pi = q.legs[0].transpose();
                let mut entries = pi.entries().to_vec();
                entries.extend_from_slice(pi.entries());
                Cone {
                    vertex: 2 * q.vertex,
                    legs: vec![self.m.matrix(2 * q.vertex, b, entries)?.transpose()],
                }
            }
            Wrong::Zero => Cone {
                vertex: 0,
                legs: vec![self.m.zero_morphism(&b, &0)?],
            },
            Wrong::Identity => Cone {
                vertex: b,
                legs: vec![self.m.identity_morphism(&b)],
            },
            _ => q,
        })
    }
    fn cokernel_colift(&self, f: &Matrix, cokernel: &ConeOf<Self>, tau: &Matrix) -> Result<Matrix> {
        match self.wrong {
            Wrong::Lift => {
                self.m.cokernel_colift(f, cokernel, tau)?;
                self.m.zero_morphism(&cokernel.vertex, &tau.cols())
            }
            Wrong::Lenient => self
                .m
                .cokernel_colift(f, cokernel, tau)
                .or_else(|_| self.m.zero_morphism(&cokernel.vertex, &tau.cols())),
            Wrong::Doubled | Wrong::Zero | Wrong::Identity => {
                if !self.m.is_zero_for_morphisms(&self.m.pre_compose(f, tau)?)? {
                    return Err(Error::NotACone);
                }
                use caylex_cap::HasLifts;
                self.m.colift(tau, &cokernel.legs[0])?.ok_or(Error::NoLift)
            }
            _ => self.m.cokernel_colift(f, cokernel, tau),
        }
    }
}

#[test]
fn direct_sum_check_rejects_wrong_biproducts() {
    let tests = [0, 1];
    for p in [2, 3] {
        let c = |wrong| WrongMatrices { m: mat(p), wrong };
        check::direct_sum(&c(Wrong::None), &[1, 1], &tests, LIMIT).unwrap();
        for (wrong, summands, expected) in [
            (
                Wrong::Count,
                vec![1, 1],
                "a direct sum has not one projection and one injection per summand",
            ),
            (Wrong::Swapped, vec![1, 1], "biproduct: ι_i ; π_j ≠ δ_ij"),
            (Wrong::NotSplit, vec![1], "biproduct: Σ π_i ; ι_i ≠ id"),
            (
                Wrong::Into,
                vec![1, 1],
                "the universal morphism u of a cone τ has u ; legs ≠ τ",
            ),
            (
                Wrong::From,
                vec![1, 1],
                "the universal morphism u of a cone τ has u ; legs ≠ τ",
            ),
        ] {
            assert_eq!(
                failure(check::direct_sum(&c(wrong), &summands, &tests, LIMIT)),
                expected,
                "{wrong:?}"
            );
        }
        // The universal morphism into the sum fails as a product, the one
        // out of it as a coproduct only.
        let into = c(Wrong::Into);
        assert!(check::direct_sum(&into, &[1, 1], &[0], LIMIT).is_ok());
        let from = c(Wrong::From);
        assert!(check::direct_sum(&from, &[2, 1], &tests, LIMIT).is_err());
    }
}

#[test]
fn kernel_and_cokernel_checks_reject_wrong_ones() {
    let tests = [0, 1];
    let mut rng = Rng(67);
    for p in [2, 3] {
        let c = |wrong| WrongMatrices { m: mat(p), wrong };
        // Rank 1 on `F_p^2 → F_p^2`: kernel and cokernel of dimension 1.
        let f = c(Wrong::None).m.matrix(2, 2, vec![1, 1, 1, 1]).unwrap();
        check::kernel(&c(Wrong::None), &f, &tests, LIMIT).unwrap();
        check::cokernel(&c(Wrong::None), &f, &tests, LIMIT).unwrap();
        for (wrong, expected) in [
            (Wrong::Doubled, "uniqueness"),
            (Wrong::Zero, "existence"),
            (Wrong::Identity, "the legs do not form a cone"),
            (
                Wrong::Lift,
                "the universal morphism u of a cone τ has u ; legs ≠ τ",
            ),
            (
                Wrong::Lenient,
                "a family that is not a cone has a universal morphism",
            ),
        ] {
            let kernel = failure(check::kernel(&c(wrong), &f, &tests, LIMIT));
            assert!(kernel.contains(expected), "kernel {wrong:?}: {kernel}");
            let cokernel = failure(check::cokernel(&c(wrong), &f, &tests, LIMIT));
            assert!(
                cokernel.contains(expected),
                "cokernel {wrong:?}: {cokernel}"
            );
        }
        // Random morphisms: the true kernels and cokernels pass.
        for _ in 0..6 {
            let (n, m) = (rng.below(3), rng.below(3));
            let entries = (0..n * m).map(|_| rng.below(p as usize) as u32).collect();
            let f = mat(p).matrix(n, m, entries).unwrap();
            check::kernel(&c(Wrong::None), &f, &tests, LIMIT).unwrap();
            check::cokernel(&c(Wrong::None), &f, &tests, LIMIT).unwrap();
        }
    }
}
