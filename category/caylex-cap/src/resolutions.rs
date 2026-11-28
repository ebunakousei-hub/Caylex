//! Projective and injective resolutions, the comparison maps between them,
//! derived functors and `Ext` (CAP's `EpimorphismFromSomeProjectiveObject`,
//! `ProjectiveLift`, `MonomorphismIntoSomeInjectiveObject`,
//! `InjectiveColift`, and the derived functors of the complexes packages,
//! from my knowledge of them).
//!
//! **Projective resolutions** ([`projective_resolution`]). With `ε: P_0 → A`
//! an epimorphism from a projective, `κ_0: K_0 → P_0` its kernel, and for
//! `k ≥ 1` an epimorphism `e_{k−1}: P_k → K_{k−1}` from a projective, `d_k =
//! e_{k−1} ; κ_{k−1}` and `κ_k` the kernel of `d_k` (which is that of
//! `e_{k−1}`, as `κ_{k−1}` is monic): `… → P_1 → P_0 → A → 0` is exact, as
//! the image of `d_k` is `K_{k−1}`, the kernel of `d_{k−1}` (of `ε` for `k
//! = 1`). A resolution of length `n` keeps `P_0, …, P_{n−1}` as a complex of
//! the window `[0, n)`; for `n ≥ 2` its homology is `A` at `0` (through
//! `ε`), zero in degrees `1, …, n − 2`, and the cycles `K_{n−1}` at the top,
//! where the resolution is cut (for `n = 1` it is `P_0`, the cycles of the
//! only degree).
//!
//! **Comparison** ([`ProjectiveResolution::lift`]). For `α: A → B` and
//! resolutions `P → A`, `Q → B`: `α_0` is the projective lift of `ε_A ; α`
//! along `ε_B`; for `k ≥ 1`, `t = d_k ; α_{k−1}` is killed by `d_{k−1}^Q`
//! (by `ε_B` for `k = 1`: `d_1 ; α_0 ; ε_B = d_1 ; ε_A ; α = 0`), so it lifts
//! to `s: P_k → K_{k−1}(Q)`, and `α_k` is the projective lift of `s` along
//! `e_{k−1}`, so `α_k ; d_k^Q = s ; κ = t`. This is a chain map over `α`.
//! Any two chain maps `f, g: P → Q` over `α` are chain homotopic in the
//! window below its top (the comparison theorem, which needs no more of `Q`
//! than the window holds): `f_0 − g_0` is killed by `ε_B`, so it lifts
//! through the epimorphism `Q_1 → K_0(Q)` to `h_0: P_0 → Q_1` with `h_0 ;
//! d_1 = f_0 − g_0`; and for `1 ≤ k ≤ n − 2`, `r = f_k − g_k − d_k ;
//! h_{k−1}` is killed by `d_k^Q` (followed by it, `r` is `d_k ; (f_{k−1} −
//! g_{k−1} − h_{k−1} ; d_k^Q) = d_k ; d_{k−1} ; h_{k−2} = 0`), so it lifts
//! through `Q_{k+1} → K_k(Q)` to `h_k: P_k → Q_{k+1}` with `h_k ; d_{k+1}^Q
//! = r` (`h_{−1} = 0`). Then `f_k − g_k = d_k ; h_{k−1} + h_k ; d_{k+1}^Q`
//! for `k ≤ n − 2`, every term in the window. An additive functor keeps
//! this identity, so `F f_k` and `F g_k` induce the same map `H_k(F P) →
//! H_k(F Q)` for `k ≤ n − 2`: with `ι` the cycles of `F P` at `k`, `ι ; F
//! d_k = 0`, and `ι ; F h_k ; F d_{k+1}^Q` factors through the boundaries.
//!
//! **Left derived functors** ([`LeftDerived`]). `L_i F(A) = H_i(F(P))` for a
//! projective resolution of length `i + 2` (enough for `H_i`: it uses `P_{i+1},
//! P_i, P_{i−1}`), and `L_i F(α) = H_i(F(α_•))`. `F` must be additive: else
//! `F(P)` need not be a complex ([`crate::complexes::ChainComplexes::complex`]
//! checks that), and even when it is, the laws below need `F(f − g) = F f −
//! F g`, which nothing checks. The resolutions are fixed functions of the
//! objects (the choices of [`HasEnoughProjectives`] are deterministic, so
//! the resolutions of `A` computed for `α` and for `β` are equal), and
//! homology is a functor on chain maps (its maps are the unique ones
//! through the cycles and the homology projection), so by the comparison
//! theorem in the window (`i = n − 2` is below its top) `L_i F(id) = id`
//! and `L_i F(α ; β) = L_i F(α) ; L_i F(β)` exactly, as maps between the
//! computed homology objects: `id` and `α_• ; β_•` are chain maps over `id`
//! and `α ; β`, homotopic to the comparison maps computed for them.
//!
//! **Injective resolutions and right derived functors** are dual:
//! `η: A → I^0` a monomorphism into an injective, `q_0: I^0 → Q^0` its
//! cokernel, `m_k: Q^k → I^{k+1}` monomorphisms into injectives, `d^k = q_k ;
//! m_k`, `q_{k+1}` the cokernel of `d^k`. As a complex (homological grading)
//! `I^k` sits in degree `−k`: the window `[−(n − 1), 0]`. `R^i F(A) =
//! H_{−i}(F(I))`; comparison maps by injective colifts.
//!
//! **Degrees.** A degree whose resolution length `degree + 2` is past
//! `usize::MAX` or `i64::MAX` is [`Error::OutOfRange`] (for the derived
//! functors and for [`ext_dimensions`]).
//!
//! **`Ext`** ([`ext_dimensions`]). For a category with a linear
//! homomorphism structure in matrices, `Ext^n(A, B) = H^n(Hom(P, B))`, the
//! cohomology of `H(P_0, B) → H(P_1, B) → …` (the maps `H(d_k, id_B)`), as a
//! complex of [`MatrixCategory`] in degrees `−n`; its dimensions.
use crate::additive::{HasCokernels, HasKernels, HasZeroObject};
use crate::category::Category;
use crate::complexes::{ChainComplex, ChainComplexes, ChainMap};
use crate::error::{Error, Result};
use crate::functor::{Functor, MorphismOf, ObjectOf};
use crate::hom_structure::HasHomomorphismStructure;
use crate::limits::{ConeOf, single_leg};
use crate::matrices::MatrixCategory;
use crate::structure::HasLifts;

/// A category with enough projectives (CAP's
/// `EpimorphismFromSomeProjectiveObject` and `ProjectiveLift`).
pub trait HasEnoughProjectives: Category {
    /// An epimorphism `P → a` from a projective object.
    fn epimorphism_from_projective(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// For `alpha: P → B` with `P` projective and an epimorphism `epi: A →
    /// B`, a morphism `l: P → A` with `l ; epi = alpha` ([`Error::NoLift`]
    /// if there is none, as when `P` is not projective).
    fn projective_lift(
        &self,
        alpha: &Self::Morphism,
        epi: &Self::Morphism,
    ) -> Result<Self::Morphism>;
}

/// A category with enough injectives (CAP's
/// `MonomorphismIntoSomeInjectiveObject` and `InjectiveColift`).
pub trait HasEnoughInjectives: Category {
    /// A monomorphism `a → I` into an injective object.
    fn monomorphism_into_injective(&self, a: &Self::Object) -> Result<Self::Morphism>;
    /// For `alpha: A → I` with `I` injective and a monomorphism `mono: A →
    /// B`, a morphism `l: B → I` with `mono ; l = alpha` ([`Error::NoLift`]
    /// if there is none).
    fn injective_colift(
        &self,
        alpha: &Self::Morphism,
        mono: &Self::Morphism,
    ) -> Result<Self::Morphism>;
}

/// Every vector space is projective and injective: the identities, and
/// lifts and colifts of matrices.
impl HasEnoughProjectives for MatrixCategory {
    fn epimorphism_from_projective(&self, a: &usize) -> Result<crate::Matrix> {
        Ok(self.identity_morphism(a))
    }
    fn projective_lift(&self, alpha: &crate::Matrix, epi: &crate::Matrix) -> Result<crate::Matrix> {
        self.lift(alpha, epi)?.ok_or(Error::NoLift)
    }
}

impl HasEnoughInjectives for MatrixCategory {
    fn monomorphism_into_injective(&self, a: &usize) -> Result<crate::Matrix> {
        Ok(self.identity_morphism(a))
    }
    fn injective_colift(
        &self,
        alpha: &crate::Matrix,
        mono: &crate::Matrix,
    ) -> Result<crate::Matrix> {
        self.colift(alpha, mono)?.ok_or(Error::NoLift)
    }
}

/// A projective resolution cut at length `n` (see the module
/// documentation).
#[derive(Clone, Debug)]
pub struct ProjectiveResolution<C: Category> {
    complexes: ChainComplexes<C>,
    complex: ChainComplex<C>,
    augmentation: C::Morphism,
    /// `kernels[k]`: the kernel `K_k ↪ P_k` of `killed[k]` (`ε` for `k =
    /// 0`, `d_k` after), for `k = 0, …, n − 2`.
    kernels: Vec<ConeOf<C>>,
    killed: Vec<C::Morphism>,
    /// `epis[k]: P_{k+1} → K_k`.
    epis: Vec<C::Morphism>,
}

impl<C: Category> ProjectiveResolution<C> {
    /// The complexes of the window `[0, n)`.
    pub fn complexes(&self) -> &ChainComplexes<C> {
        &self.complexes
    }
    /// `P_0 ← P_1 ← … ← P_{n−1}`.
    pub fn complex(&self) -> &ChainComplex<C> {
        &self.complex
    }
    /// `ε: P_0 → A`.
    pub fn augmentation(&self) -> &C::Morphism {
        &self.augmentation
    }
}

/// The projective resolution of `a` of length `length ≥ 1` (see the module
/// documentation; [`Error::OutOfRange`] for length `0`).
pub fn projective_resolution<C>(
    c: &C,
    a: &C::Object,
    length: usize,
) -> Result<ProjectiveResolution<C>>
where
    C: HasEnoughProjectives + HasKernels + HasZeroObject + Clone + PartialEq,
{
    let complexes = ChainComplexes::new(c.clone(), 0, length)?;
    let augmentation = c.epimorphism_from_projective(a)?;
    let mut objects = vec![c.source(&augmentation)];
    let mut differentials = Vec::new();
    let mut kernels = Vec::new();
    let mut killed = vec![augmentation.clone()];
    let mut epis = Vec::new();
    for k in 1..length {
        let kernel = c.kernel(&killed[k - 1])?;
        let kappa = single_leg(&kernel)?.clone();
        let e = c.epimorphism_from_projective(&kernel.vertex)?;
        let d = c.pre_compose(&e, &kappa)?;
        objects.push(c.source(&e));
        differentials.push(d.clone());
        kernels.push(kernel);
        epis.push(e);
        killed.push(d);
    }
    // `d_{k+1} ; d_k = e_k ; κ_k ; d_k = 0`, as `κ_k` is the kernel of
    // `d_k`: a complex (checked in debug builds).
    let complex = complexes.complex(objects, differentials)?;
    killed.truncate(length - 1);
    Ok(ProjectiveResolution {
        complexes,
        complex,
        augmentation,
        kernels,
        killed,
        epis,
    })
}

impl<C> ProjectiveResolution<C>
where
    C: HasEnoughProjectives + HasKernels + HasZeroObject + Clone + PartialEq,
{
    /// The comparison chain map `P → Q` over `alpha: A → B`, for this
    /// resolution `P` of `A` and `to`, one of `B` of the same length (see
    /// the module documentation; [`Error::NotADiagram`] unless `alpha`
    /// goes from `A` to `B`, [`Error::WrongLength`] for another length).
    pub fn lift(&self, alpha: &C::Morphism, to: &Self) -> Result<ChainMap<C>> {
        let c = self.complexes.category();
        if c.source(alpha) != c.range(&self.augmentation)
            || c.range(alpha) != c.range(&to.augmentation)
        {
            return Err(Error::NotADiagram);
        }
        let n = self.complexes.length();
        if to.complexes.length() != n {
            return Err(Error::WrongLength {
                what: "resolutions to compare",
                expected: n,
                actual: to.complexes.length(),
            });
        }
        let first = c.pre_compose(&self.augmentation, alpha)?;
        let mut components = vec![c.projective_lift(&first, &to.augmentation)?];
        for k in 1..n {
            let t = c.pre_compose(&self.complex.differentials()[k - 1], &components[k - 1])?;
            let s = c.kernel_lift(&to.killed[k - 1], &to.kernels[k - 1], &t)?;
            components.push(c.projective_lift(&s, &to.epis[k - 1])?);
        }
        self.complexes
            .chain_map(&self.complex, &to.complex, components)
    }
}

/// An injective resolution cut at length `n` (see the module
/// documentation): `I^0 → … → I^{n−1}` as a complex of the window `[−(n −
/// 1), 0]`.
#[derive(Clone, Debug)]
pub struct InjectiveResolution<C: Category> {
    complexes: ChainComplexes<C>,
    complex: ChainComplex<C>,
    coaugmentation: C::Morphism,
    /// `cokernels[k]`: the cokernel `I^k → Q^k` of `killed[k]` (`η` for `k
    /// = 0`, `d^{k−1}` after).
    cokernels: Vec<ConeOf<C>>,
    killed: Vec<C::Morphism>,
    /// `monos[k]: Q^k → I^{k+1}`.
    monos: Vec<C::Morphism>,
    /// `d^k: I^k → I^{k+1}`, `k = 0, …, n − 2`.
    cochain_differentials: Vec<C::Morphism>,
}

impl<C: Category> InjectiveResolution<C> {
    pub fn complexes(&self) -> &ChainComplexes<C> {
        &self.complexes
    }
    /// The complex with `I^k` in degree `−k`.
    pub fn complex(&self) -> &ChainComplex<C> {
        &self.complex
    }
    /// `η: A → I^0`.
    pub fn coaugmentation(&self) -> &C::Morphism {
        &self.coaugmentation
    }
}

/// The injective resolution of `a` of length `length ≥ 1`.
pub fn injective_resolution<C>(
    c: &C,
    a: &C::Object,
    length: usize,
) -> Result<InjectiveResolution<C>>
where
    C: HasEnoughInjectives + HasCokernels + HasZeroObject + Clone + PartialEq,
{
    let lowest = 1 - i64::try_from(length).map_err(|_| Error::OutOfRange {
        what: "length of an injective resolution",
        index: length,
    })?;
    let complexes = ChainComplexes::new(c.clone(), lowest, length)?;
    let coaugmentation = c.monomorphism_into_injective(a)?;
    let mut objects = vec![c.range(&coaugmentation)];
    let mut differentials = Vec::new();
    let mut cokernels = Vec::new();
    let mut killed = vec![coaugmentation.clone()];
    let mut monos = Vec::new();
    for k in 1..length {
        let cokernel = c.cokernel(&killed[k - 1])?;
        let q = single_leg(&cokernel)?.clone();
        let m = c.monomorphism_into_injective(&cokernel.vertex)?;
        let d = c.pre_compose(&q, &m)?;
        objects.push(c.range(&m));
        differentials.push(d.clone());
        cokernels.push(cokernel);
        monos.push(m);
        killed.push(d);
    }
    killed.truncate(length - 1);
    // Degree `−k` holds `I^k`: the window lists `I^{n−1}, …, I^0`, and the
    // differential out of position `j + 1` is `d^{n−2−j}`.
    let window_objects: Vec<C::Object> = objects.iter().rev().cloned().collect();
    let window_differentials: Vec<C::Morphism> = differentials.iter().rev().cloned().collect();
    let complex = complexes.complex(window_objects, window_differentials)?;
    Ok(InjectiveResolution {
        complexes,
        complex,
        coaugmentation,
        cokernels,
        killed,
        monos,
        cochain_differentials: differentials,
    })
}

impl<C> InjectiveResolution<C>
where
    C: HasEnoughInjectives + HasCokernels + HasZeroObject + Clone + PartialEq,
{
    /// The comparison chain map `I(A) → I(B)` over `alpha: A → B`, for this
    /// resolution of `A` and `to`, one of `B` of the same length.
    pub fn lift(&self, alpha: &C::Morphism, to: &Self) -> Result<ChainMap<C>> {
        let c = self.complexes.category();
        if c.source(alpha) != c.source(&self.coaugmentation)
            || c.range(alpha) != c.source(&to.coaugmentation)
        {
            return Err(Error::NotADiagram);
        }
        let n = self.complexes.length();
        if to.complexes.length() != n {
            return Err(Error::WrongLength {
                what: "resolutions to compare",
                expected: n,
                actual: to.complexes.length(),
            });
        }
        // `η_A ; α^0 = α ; η_B`.
        let first = c.pre_compose(alpha, &to.coaugmentation)?;
        let mut cochain = vec![c.injective_colift(&first, &self.coaugmentation)?];
        for k in 1..n {
            // `t = α^{k−1} ; d^{k−1}_B` is killed by `killed[k − 1]` of `A`.
            let t = c.pre_compose(&cochain[k - 1], &to.cochain_differentials[k - 1])?;
            let s = c.cokernel_colift(&self.killed[k - 1], &self.cokernels[k - 1], &t)?;
            cochain.push(c.injective_colift(&s, &self.monos[k - 1])?);
        }
        let components = cochain.into_iter().rev().collect();
        self.complexes
            .chain_map(&self.complex, &to.complex, components)
    }
}

/// The left derived functor `L_i F` (see the module documentation).
#[derive(Clone, Debug)]
pub struct LeftDerived<F> {
    functor: F,
    degree: usize,
}

impl<F> LeftDerived<F> {
    pub fn new(functor: F, degree: usize) -> Self {
        Self { functor, degree }
    }
}

/// The complexes of a window and one complex of it.
type Applied<C> = (ChainComplexes<C>, ChainComplex<C>);

/// The length `degree + 2` of the resolution for a derived functor of this
/// degree, and the degree as an `i64` ([`Error::OutOfRange`] past either).
fn window_for(degree: usize) -> Result<(usize, i64)> {
    let out = || Error::OutOfRange {
        what: "degree of a derived functor or of Ext",
        index: degree,
    };
    let n = degree.checked_add(2).ok_or_else(out)?;
    let n_i64 = i64::try_from(n).map_err(|_| out())?;
    Ok((n, n_i64 - 2))
}

/// `F` applied degreewise to a complex of the window `[lowest, lowest + n)`.
fn apply_to_complex<F>(
    functor: &F,
    complex: &ChainComplex<F::Source>,
    lowest: i64,
) -> Result<Applied<F::Range>>
where
    F: Functor,
    F::Source: Category,
    F::Range: crate::additive::PreAdditive + Clone + PartialEq,
{
    let objects = complex
        .objects()
        .iter()
        .map(|a| functor.apply_object(a))
        .collect::<Result<Vec<_>>>()?;
    let differentials = complex
        .differentials()
        .iter()
        .map(|d| functor.apply_morphism(d))
        .collect::<Result<Vec<_>>>()?;
    let complexes = ChainComplexes::new(functor.range_category().clone(), lowest, objects.len())?;
    let image = complexes.complex(objects, differentials)?;
    Ok((complexes, image))
}

/// `F` applied degreewise to a chain map, between the images of its source
/// and range in `complexes`.
fn apply_to_map<F>(
    functor: &F,
    complexes: &ChainComplexes<F::Range>,
    source: &ChainComplex<F::Range>,
    range: &ChainComplex<F::Range>,
    map: &ChainMap<F::Source>,
) -> Result<ChainMap<F::Range>>
where
    F: Functor,
    F::Source: Category,
    F::Range: crate::additive::PreAdditive + Clone + PartialEq,
{
    let components = map
        .components()
        .iter()
        .map(|f| functor.apply_morphism(f))
        .collect::<Result<Vec<_>>>()?;
    complexes.chain_map(source, range, components)
}

impl<F> Functor for LeftDerived<F>
where
    F: Functor,
    F::Source: HasEnoughProjectives + HasKernels + HasZeroObject + Clone + PartialEq,
    F::Range: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq,
{
    type Source = F::Source;
    type Range = F::Range;
    fn source_category(&self) -> &F::Source {
        self.functor.source_category()
    }
    fn range_category(&self) -> &F::Range {
        self.functor.range_category()
    }
    fn apply_object(&self, a: &ObjectOf<F::Source>) -> Result<ObjectOf<F::Range>> {
        let c = self.functor.source_category();
        let (n, degree) = window_for(self.degree)?;
        let p = projective_resolution(c, a, n)?;
        let (complexes, image) = apply_to_complex(&self.functor, &p.complex, 0)?;
        complexes.homology_object(&image, degree)
    }
    fn apply_morphism(&self, alpha: &MorphismOf<F::Source>) -> Result<MorphismOf<F::Range>> {
        let c = self.functor.source_category();
        let (n, degree) = window_for(self.degree)?;
        let p = projective_resolution(c, &c.source(alpha), n)?;
        let q = projective_resolution(c, &c.range(alpha), n)?;
        let lifted = p.lift(alpha, &q)?;
        let (complexes, from) = apply_to_complex(&self.functor, &p.complex, 0)?;
        let (_, to) = apply_to_complex(&self.functor, &q.complex, 0)?;
        let image = apply_to_map(&self.functor, &complexes, &from, &to, &lifted)?;
        complexes.homology_morphism(&image, degree)
    }
}

/// The right derived functor `R^i F` (see the module documentation).
#[derive(Clone, Debug)]
pub struct RightDerived<F> {
    functor: F,
    degree: usize,
}

impl<F> RightDerived<F> {
    pub fn new(functor: F, degree: usize) -> Self {
        Self { functor, degree }
    }
}

impl<F> Functor for RightDerived<F>
where
    F: Functor,
    F::Source: HasEnoughInjectives + HasCokernels + HasZeroObject + Clone + PartialEq,
    F::Range: HasKernels + HasCokernels + HasZeroObject + Clone + PartialEq,
{
    type Source = F::Source;
    type Range = F::Range;
    fn source_category(&self) -> &F::Source {
        self.functor.source_category()
    }
    fn range_category(&self) -> &F::Range {
        self.functor.range_category()
    }
    fn apply_object(&self, a: &ObjectOf<F::Source>) -> Result<ObjectOf<F::Range>> {
        let c = self.functor.source_category();
        let (n, degree) = window_for(self.degree)?;
        let i = injective_resolution(c, a, n)?;
        let lowest = i.complexes.lowest_degree();
        let (complexes, image) = apply_to_complex(&self.functor, &i.complex, lowest)?;
        complexes.homology_object(&image, -degree)
    }
    fn apply_morphism(&self, alpha: &MorphismOf<F::Source>) -> Result<MorphismOf<F::Range>> {
        let c = self.functor.source_category();
        let (n, degree) = window_for(self.degree)?;
        let from = injective_resolution(c, &c.source(alpha), n)?;
        let to = injective_resolution(c, &c.range(alpha), n)?;
        let lifted = from.lift(alpha, &to)?;
        let lowest = from.complexes.lowest_degree();
        let (complexes, a) = apply_to_complex(&self.functor, &from.complex, lowest)?;
        let (_, b) = apply_to_complex(&self.functor, &to.complex, lowest)?;
        let image = apply_to_map(&self.functor, &complexes, &a, &b, &lifted)?;
        complexes.homology_morphism(&image, -degree)
    }
}

/// `dim Ext^n(a, b)` for `n = 0, …, up_to` (see the module documentation),
/// from one projective resolution of `a` ([`Error::OutOfRange`] for an
/// `up_to` past `usize::MAX − 2` or `i64::MAX − 2`).
pub fn ext_dimensions<C>(c: &C, a: &C::Object, b: &C::Object, up_to: usize) -> Result<Vec<usize>>
where
    C: HasEnoughProjectives
        + HasKernels
        + HasZeroObject
        + HasHomomorphismStructure<Values = MatrixCategory>
        + Clone
        + PartialEq,
{
    let (n, _) = window_for(up_to)?;
    let p = projective_resolution(c, a, n)?;
    let v = c.hom_structure_category();
    let id_b = c.identity_morphism(b);
    // `H(P_k, b)` in degree `−k`: the window `[−(n − 1), 0]` lists `k = n − 1,
    // …, 0`; the differential out of position `j + 1` (`H(P_{n−2−j}, b)`) is
    // `H(d_{n−1−j}, id_b)` into `H(P_{n−1−j}, b)`.
    let objects = (0..n)
        .rev()
        .map(|k| c.hom_structure_on_objects(&p.complex.objects()[k], b))
        .collect::<Result<Vec<_>>>()?;
    let differentials = (0..n - 1)
        .map(|j| {
            let d = &p.complex.differentials()[n - 2 - j];
            c.hom_structure_on_morphisms(d, &id_b)
        })
        .collect::<Result<Vec<_>>>()?;
    // `n ≤ i64::MAX` (`window_for`), so `1 − n` does not overflow.
    let lowest = 1 - n as i64;
    let complexes = ChainComplexes::new(*v, lowest, n)?;
    let cochains = complexes.complex(objects, differentials)?;
    (0..=up_to)
        .map(|k| complexes.homology_object(&cochains, -(k as i64)))
        .collect()
}
