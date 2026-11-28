//! Fusion categories over a field, skeletal and multiplicity-free, given by
//! their fusion rules and F-symbols (6j symbols), with optional braidings
//! (R-symbols) and pivotal structures; as computable categories, so that
//! the generic structure of this crate (monoidal, rigid, braided, pivotal,
//! dagger, preadditive) and its checks apply to them, and with the modular
//! data of [`modular`] (dimensions, twists, the `S` and `T` matrices, Gauss
//! sums, the central charge). [`examples`] builds the Fibonacci, Ising,
//! semion and toric code categories and the cyclic anyon theories.
//!
//! **Objects and morphisms.** The simple objects are `0, …, r − 1`, with `0`
//! the unit. An object is a vector of multiplicities `X = Σ_a x_a a` (a
//! `Vec<usize>` of length `r`), and a morphism `X → Y` is a matrix `f_a` of
//! size `x_a × y_a` for each simple `a` (Schur's lemma: `Hom(a, b) = δ_{ab}
//! k`), acting on the multiplicity spaces `Hom(a, X) = k^{x_a}` by
//! postcomposition; with rows as vectors as in [`crate::Matrix`], `f ; g` is
//! the product of blocks.
//!
//! **Fusion rules.** `a ⊗ b = Σ_c N_{ab}^c c` with `N_{ab}^c ∈ {0, 1}`
//! (multiplicity-free), checked by [`FusionRules::new`]: `0` is a unit,
//! the rules are associative, every simple `a` has a unique dual `a*` with
//! `N_{a a*}^0 = N_{a* a}^0 = 1`, and Frobenius reciprocity `N_{ab}^c =
//! N_{a* c}^b = N_{c b*}^a` holds.
//!
//! **Tensor products.** `Hom(c, X ⊗ Y)` has the basis of the triples `(a ⊗
//! b → c, i, j)` with `N_{ab}^c = 1`, `i < x_a`, `j < y_b`, the triple
//! numbered `o_{ab} + i y_b + j` with the pairs `(a, b)` in lexicographic
//! order (`Layout`);
//! `f ⊗ g` acts on it by `f_a ⊗ g_b` (Kronecker products). The unit
//! object is `0`, and `1 ⊗ X` and `X ⊗ 1` have the bases of `X`, so the
//! unitors are identities.
//!
//! **Associator.** For simples `a, b, c` and `d`, the basis of `Hom(d, (a
//! ⊗ b) ⊗ c)` is indexed by `e` (`a ⊗ b → e`, `e ⊗ c → d`) and that of
//! `Hom(d, a ⊗ (b ⊗ c))` by `f` (`b ⊗ c → f`, `a ⊗ f → d`), and
//! `α_{a,b,c}` takes `e` to `Σ_f F^{abc}_{d; e, f} f`: the F-matrix `F^{abc}_d`
//! has rows `e` and columns `f`. On general objects it acts by these
//! matrices on the simple components and by the identity on the
//! multiplicity indices. The pentagon becomes, for simples `a, b, c, d, x`
//! and indices `e ∈ a ⊗ b`, `g ∈ e ⊗ c`, `l ∈ c ⊗ d`, `k ∈ b ⊗ l`,
//!
//! ```text
//! F^{ecd}_{x; g, l} F^{abl}_{x; e, k} = Σ_f F^{abc}_{g; e, f} F^{afd}_{x; g, k} F^{bcd}_{k; f, l}
//! ```
//!
//! (the left side is `α_{a⊗b,c,d} ; α_{a,b,c⊗d}`, the right `(α_{a,b,c} ⊗
//! id) ; α_{a,b⊗c,d} ; (id ⊗ α_{b,c,d})`, both read on these bases; a symbol
//! whose indices are not admissible is `0`). The F-symbols are normalized:
//! `F^{abc}_d = [1]` when `a`, `b` or `c` is `0`, which the identity
//! unitors force (the triangle, and `α_{1,b,c} ; λ_{b⊗c} = λ_b ⊗ id_c`).
//!
//! **Why the axioms on simples suffice.** Every structure morphism on
//! general objects is, by construction, the direct sum over the simple
//! components of the structure morphism on simples, tensored with the
//! identity of the multiplicity indices; morphisms act on the
//! multiplicity indices alone. So naturality of `α`, `λ`, `ρ` and of the
//! braiding, and the bifunctor laws of `⊗`, hold by construction (they
//! act on different tensor factors), and the pentagon, triangle and
//! hexagons on general objects are direct sums of those on simples. The
//! constructors check the equations on simples; the tests also run the
//! generic checks of [`crate::check`] over `F_p` on non-simple objects,
//! listing every morphism, as an independent verification by definition.
//!
//! **Duals.** `X* = Σ_a x_a a*`. With `coev_a: 1 → a ⊗ a*` the basis vector
//! and `ev_a: a* ⊗ a → 1` the basis vector times `e_a`, the first snake
//! reads `F^{a a* a}_{a; 0, 0} e_a = 1`, so `e_a = 1 / F^{a a* a}_{a; 0, 0}`
//! (an error if that symbol is `0`), and the second reads
//! `[(F^{a* a a*}_{a*})^{-1}]_{0, 0} e_a = 1`, which [`FusionCategory::new`]
//! checks. On a general object the duality data are those of the simple
//! components, the `i`-th copy of `a*` dual to the `i`-th copy of `a`.
//!
//! **Braiding.** `σ_{a,b}: a ⊗ b → b ⊗ a` takes the basis vector of `c` to
//! `R^{ab}_c` times that of `c`. The hexagons of
//! [`crate::check::braided_coherence`] read, on these bases,
//!
//! ```text
//! Σ_f F^{abc}_{x; e, f} R^{af}_x F^{bca}_{x; f, g} = R^{ab}_e F^{bac}_{x; e, g} R^{ac}_g
//! Σ_e (F^{abc}_x)⁻¹_{f, e} R^{ec}_x (F^{cab}_x)⁻¹_{e, g} = R^{bc}_f (F^{acb}_x)⁻¹_{f, g} R^{ac}_g
//! ```
//!
//! ([`FusionCategory::with_braiding`] checks both).
//!
//! **Pivotal structures.** A pivotal structure is given by scalars `t_a ≠ 0`
//! (`δ_a = t_a id_a`, `a** = a` skeletally): `ev'_a = (δ_a ⊗ id) ; ev_{a*}
//! = t_a e_{a*}` times the basis vector and `coev'_a = coev_{a*} ; (id ⊗
//! δ_a⁻¹) = t_a⁻¹` times it. The right snakes then follow from the left ones
//! of `a*`, and `δ` is natural by Schur's lemma, so the condition is that
//! `δ` be monoidal; [`FusionCategory::with_pivotal`] checks it on every pair
//! of simples with [`crate::check::pivotal_coherence`]. The dimensions are
//! `d^L_a = t_a e_{a*}` and `d^R_a = e_a / t_a`; the structure is spherical
//! iff `d^L_a = d^R_a` for every simple `a` (traces being additive), which
//! [`FusionCategory::is_spherical`] tells.
use crate::additive::{HasZeroObject, PreAdditive};
use crate::category::{Category, FiniteHomSets};
use crate::check;
use crate::duality::{DaggerCategory, PivotalCategory, RigidMonoidalCategory};
use crate::error::{Error, Result};
use crate::field::{DenseMatrix, Field, FiniteField, try_map};
use crate::monoidal::{BraidedMonoidalCategory, MonoidalCategory};
use std::sync::Arc;

pub mod examples;
pub mod modular;

/// The fusion rules of a multiplicity-free fusion ring (see the module
/// documentation), checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FusionRules {
    rank: usize,
    /// `products[a r + b]`: the `c` with `N_{ab}^c = 1`, increasing.
    products: Vec<Vec<usize>>,
    /// `N_{ab}^c` at `(a r + b) r + c`.
    table: Vec<bool>,
    duals: Vec<usize>,
}

fn rules_fail(what: &'static str) -> Error {
    Error::NotWellDefined(what)
}

impl FusionRules {
    /// The rules of rank `r` with `a ⊗ b = Σ_{c ∈ products[a r + b]} c`,
    /// checked ([`Error::NotWellDefined`] naming the failure).
    pub fn new(rank: usize, products: Vec<Vec<usize>>) -> Result<Self> {
        if rank == 0 {
            return Err(rules_fail("fusion rules (rank 0: no unit)"));
        }
        let len = rank.checked_mul(rank).ok_or(Error::TooLarge)?;
        if products.len() != len {
            return Err(Error::WrongLength {
                what: "products of pairs of simples",
                expected: len,
                actual: products.len(),
            });
        }
        let mut table = vec![false; len.checked_mul(rank).ok_or(Error::TooLarge)?];
        for (ab, list) in products.iter().enumerate() {
            if list.windows(2).any(|w| w[0] >= w[1]) {
                return Err(rules_fail(
                    "fusion rules (a product lists a simple twice or out of order: \
                     only multiplicity-free rules are supported)",
                ));
            }
            for &c in list {
                if c >= rank {
                    return Err(Error::OutOfRange {
                        what: "simple object in a product",
                        index: c,
                    });
                }
                table[ab * rank + c] = true;
            }
        }
        let n = |a: usize, b: usize, c: usize| usize::from(table[(a * rank + b) * rank + c]);
        for a in 0..rank {
            if products[a] != [a] || products[a * rank] != [a] {
                return Err(rules_fail("fusion rules (0 is not a unit)"));
            }
        }
        for (a, b, c, d) in quadruples(rank) {
            let left: usize = (0..rank).map(|e| n(a, b, e) * n(e, c, d)).sum();
            let right: usize = (0..rank).map(|f| n(b, c, f) * n(a, f, d)).sum();
            if left != right {
                return Err(rules_fail("fusion rules (not associative)"));
            }
        }
        let mut duals = Vec::with_capacity(rank);
        for a in 0..rank {
            let found: Vec<usize> = (0..rank).filter(|&b| n(a, b, 0) == 1).collect();
            match found[..] {
                [b] if n(b, a, 0) == 1 => duals.push(b),
                _ => {
                    return Err(rules_fail(
                        "fusion rules (a simple has no unique two-sided dual)",
                    ));
                }
            }
        }
        for (a, b, c) in
            (0..rank).flat_map(|a| (0..rank).flat_map(move |b| (0..rank).map(move |c| (a, b, c))))
        {
            if n(a, b, c) != n(duals[a], c, b) || n(a, b, c) != n(c, duals[b], a) {
                return Err(rules_fail("fusion rules (Frobenius reciprocity fails)"));
            }
        }
        Ok(Self {
            rank,
            products,
            table,
            duals,
        })
    }
    /// [`FusionRules::new`] with `products(a, b)` the simples in `a ⊗ b` (in
    /// any order, each once).
    pub fn from_fn(rank: usize, products: impl Fn(usize, usize) -> Vec<usize>) -> Result<Self> {
        let mut lists = Vec::with_capacity(rank * rank);
        for a in 0..rank {
            for b in 0..rank {
                let mut list = products(a, b);
                list.sort_unstable();
                lists.push(list);
            }
        }
        Self::new(rank, lists)
    }
    pub fn rank(&self) -> usize {
        self.rank
    }
    /// `N_{ab}^c ∈ {0, 1}`.
    pub fn multiplicity(&self, a: usize, b: usize, c: usize) -> usize {
        usize::from(self.table[(a * self.rank + b) * self.rank + c])
    }
    fn has(&self, a: usize, b: usize, c: usize) -> bool {
        self.table[(a * self.rank + b) * self.rank + c]
    }
    /// The simples in `a ⊗ b`, increasing.
    pub fn products(&self, a: usize, b: usize) -> &[usize] {
        &self.products[a * self.rank + b]
    }
    /// `a*`.
    pub fn dual(&self, a: usize) -> usize {
        self.duals[a]
    }
    /// The rules of the Deligne product: the simple `(a, b)` is `a r' + b`,
    /// and `N_{(a,b)(a',b')}^{(c,c')} = N_{aa'}^c N_{bb'}^{c'}`.
    pub fn deligne_product(&self, other: &Self) -> Result<Self> {
        let (r, s) = (self.rank, other.rank);
        Self::from_fn(r.checked_mul(s).ok_or(Error::TooLarge)?, |x, y| {
            let ((a, b), (a2, b2)) = ((x / s, x % s), (y / s, y % s));
            let mut out = Vec::new();
            for &c in self.products(a, a2) {
                for &c2 in other.products(b, b2) {
                    out.push(c * s + c2);
                }
            }
            out
        })
    }
}

fn quadruples(n: usize) -> impl Iterator<Item = (usize, usize, usize, usize)> {
    (0..n).flat_map(move |a| {
        (0..n).flat_map(move |b| (0..n).flat_map(move |c| (0..n).map(move |d| (a, b, c, d))))
    })
}

/// The F-matrix `F^{abc}_d` with its inverse: rows the `e` with `N_{ab}^e
/// N_{ec}^d = 1`, columns the `f` with `N_{bc}^f N_{af}^d = 1`.
#[derive(Clone, Debug, PartialEq)]
struct FMatrix<E> {
    rows: Vec<usize>,
    cols: Vec<usize>,
    matrix: DenseMatrix<E>,
    inverse: DenseMatrix<E>,
}

impl<E: Clone + PartialEq> FMatrix<E> {
    fn row(&self, e: usize) -> Option<usize> {
        self.rows.iter().position(|&x| x == e)
    }
    fn col(&self, f: usize) -> Option<usize> {
        self.cols.iter().position(|&x| x == f)
    }
    /// `F_{e, f}`, or `None` for indices that are not admissible.
    fn get(&self, e: usize, f: usize) -> Option<&E> {
        Some(self.matrix.entry(self.row(e)?, self.col(f)?))
    }
    /// `(F⁻¹)_{f, e}`.
    fn get_inverse(&self, f: usize, e: usize) -> Option<&E> {
        Some(self.inverse.entry(self.col(f)?, self.row(e)?))
    }
}

/// The R-symbols `R^{ab}_c` and their inverses, at `(a r + b) r + c` (zero
/// where `N_{ab}^c = 0`).
#[derive(Clone, Debug, PartialEq)]
struct Braiding<E> {
    r: Vec<E>,
    inverse: Vec<E>,
}

/// The pivotal coefficients `t_a` and their inverses.
#[derive(Clone, Debug, PartialEq)]
struct Pivotal<E> {
    t: Vec<E>,
    inverse: Vec<E>,
}

/// A skeletal multiplicity-free fusion category over a field (see the
/// module documentation), with an optional braiding and an optional
/// pivotal structure. The structure traits for these return
/// [`Error::DoesNotExist`] when the category has none.
#[derive(Clone, Debug, PartialEq)]
pub struct FusionCategory<K: Field> {
    field: K,
    rules: Arc<FusionRules>,
    /// `F^{abc}_d` at `((a r + b) r + c) r + d`.
    f: Arc<Vec<FMatrix<K::Element>>>,
    /// The scalars `e_a` of the evaluations.
    ev: Arc<Vec<K::Element>>,
    braiding: Option<Arc<Braiding<K::Element>>>,
    pivotal: Option<Arc<Pivotal<K::Element>>>,
}

/// A morphism `X → Y` of a fusion category: a block `x_a × y_a` per simple
/// `a`.
#[derive(Clone, Debug, PartialEq)]
pub struct FusionMorphism<E> {
    source: Vec<usize>,
    range: Vec<usize>,
    blocks: Vec<DenseMatrix<E>>,
}

impl<E> FusionMorphism<E> {
    pub fn source(&self) -> &[usize] {
        &self.source
    }
    pub fn range(&self) -> &[usize] {
        &self.range
    }
    /// The block of the simple `a`, `x_a × y_a`.
    pub fn block(&self, a: usize) -> &DenseMatrix<E> {
        &self.blocks[a]
    }
    pub fn blocks(&self) -> &[DenseMatrix<E>] {
        &self.blocks
    }
}

/// The basis of `Hom(c, X ⊗ Y)` for each simple `c`: the offset `o_{ab}` of
/// each pair with `N_{ab}^c = 1` and `x_a y_b > 0`, and the sizes. The
/// offsets of a present pair `(a, b)` are stored once per `c ∈ a ⊗ b`, in
/// the order of [`FusionRules::products`], from `pairs[a r + b]`
/// (`usize::MAX` for an absent pair).
struct Layout<'a> {
    rules: &'a FusionRules,
    pairs: Vec<usize>,
    offsets: Vec<usize>,
    sizes: Vec<usize>,
}

impl Layout<'_> {
    /// The offset of `(a, b)` in the basis of `c`, if the pair is present
    /// and `c ∈ a ⊗ b`.
    fn offset(&self, c: usize, a: usize, b: usize) -> Option<usize> {
        let start = self.pairs[a * self.rules.rank + b];
        if start == usize::MAX {
            return None;
        }
        let at = self.rules.products(a, b).iter().position(|&x| x == c)?;
        Some(self.offsets[start + at])
    }
    /// The offsets of a present pair `(a, b)`, one per `c ∈ a ⊗ b` in
    /// increasing order (empty for an absent pair).
    fn offsets_of(&self, a: usize, b: usize) -> &[usize] {
        let start = self.pairs[a * self.rules.rank + b];
        if start == usize::MAX {
            return &[];
        }
        &self.offsets[start..start + self.rules.products(a, b).len()]
    }
}

/// `F^{abc}_d` read at the admissible indices, `0` elsewhere.
fn f_or_zero<'a, E>(m: Option<&'a E>, zero: &'a E) -> &'a E {
    m.unwrap_or(zero)
}

impl<K: Field> FusionCategory<K> {
    /// The fusion category of these rules and F-symbols, `f([a, b, c, d,
    /// e, f]) = F^{abc}_{d; e, f}`, called on the admissible indices only
    /// (see the module documentation for the convention). Checked:
    /// [`Error::AxiomFails`] if an F-matrix is not invertible, the symbols
    /// are not normalized, the pentagon fails, or a simple has no dual
    /// (`F^{a a* a}_{a; 0, 0} = 0`, or the second snake fails).
    pub fn new(
        field: K,
        rules: FusionRules,
        f: impl Fn([usize; 6]) -> Result<K::Element>,
    ) -> Result<Self> {
        let r = rules.rank;
        let mut symbols = Vec::with_capacity(r * r * r * r);
        for (a, b, c, d) in quadruples(r) {
            let rows: Vec<usize> = (0..r)
                .filter(|&e| rules.has(a, b, e) && rules.has(e, c, d))
                .collect();
            let cols: Vec<usize> = (0..r)
                .filter(|&x| rules.has(b, c, x) && rules.has(a, x, d))
                .collect();
            if rows.len() != cols.len() {
                return Err(Error::AxiomFails("an F-matrix is not square"));
            }
            let mut entries = Vec::with_capacity(rows.len() * cols.len());
            for &e in &rows {
                for &x in &cols {
                    let value = f([a, b, c, d, e, x])?;
                    if !field.is_well_defined_element(&value) {
                        return Err(Error::NotWellDefined(
                            "F-symbol (not an element of the field)",
                        ));
                    }
                    entries.push(value);
                }
            }
            let matrix = DenseMatrix::new(rows.len(), cols.len(), entries)?;
            if (a == 0 || b == 0 || c == 0) && !rows.is_empty() {
                let one = DenseMatrix::identity(&field, 1)?;
                if matrix != one {
                    return Err(Error::AxiomFails(
                        "the F-symbols are not normalized: F^{abc}_d ≠ 1 with a, b or c the unit",
                    ));
                }
            }
            let inverse = matrix.inverse(&field).map_err(|e| match e {
                Error::NotInvertible => Error::AxiomFails("an F-matrix is not invertible"),
                e => e,
            })?;
            symbols.push(FMatrix {
                rows,
                cols,
                matrix,
                inverse,
            });
        }
        let mut category = Self {
            field,
            rules: Arc::new(rules),
            f: Arc::new(symbols),
            ev: Arc::new(Vec::new()),
            braiding: None,
            pivotal: None,
        };
        category.check_pentagon()?;
        category.ev = Arc::new(category.evaluation_scalars()?);
        Ok(category)
    }

    fn symbol(&self, a: usize, b: usize, c: usize, d: usize) -> &FMatrix<K::Element> {
        let r = self.rules.rank;
        &self.f[((a * r + b) * r + c) * r + d]
    }
    /// `F^{abc}_{d; e, f}` if the indices are admissible.
    pub fn f_symbol(&self, [a, b, c, d, e, f]: [usize; 6]) -> Option<&K::Element> {
        self.symbol(a, b, c, d).get(e, f)
    }
    /// `R^{ab}_c` if the category is braided and `N_{ab}^c = 1`.
    pub fn r_symbol(&self, [a, b, c]: [usize; 3]) -> Option<&K::Element> {
        let r = self.rules.rank;
        let braiding = self.braiding.as_ref()?;
        self.rules
            .has(a, b, c)
            .then(|| &braiding.r[(a * r + b) * r + c])
    }
    /// The pivotal coefficient `t_a`, if the category has a pivotal
    /// structure.
    pub fn pivotal_coefficient(&self, a: usize) -> Option<&K::Element> {
        Some(&self.pivotal.as_ref()?.t[a])
    }
    /// The scalar `e_a` of `ev_a = e_a` times the basis vector.
    pub fn evaluation_scalar(&self, a: usize) -> &K::Element {
        &self.ev[a]
    }
    pub fn field(&self) -> &K {
        &self.field
    }
    pub fn rules(&self) -> &FusionRules {
        &self.rules
    }
    pub fn rank(&self) -> usize {
        self.rules.rank
    }
    pub fn is_braided(&self) -> bool {
        self.braiding.is_some()
    }
    pub fn is_pivotal(&self) -> bool {
        self.pivotal.is_some()
    }
    /// The simple object `a`.
    pub fn simple(&self, a: usize) -> Vec<usize> {
        let mut x = vec![0; self.rules.rank];
        x[a] = 1;
        x
    }
    /// The simple objects `0, …, r − 1`.
    pub fn simples(&self) -> Vec<Vec<usize>> {
        (0..self.rules.rank).map(|a| self.simple(a)).collect()
    }
    /// The object `Σ_a x_a a` ([`Error::WrongLength`] unless of length `r`).
    pub fn object(&self, multiplicities: &[usize]) -> Result<Vec<usize>> {
        if multiplicities.len() != self.rules.rank {
            return Err(Error::WrongLength {
                what: "multiplicities of an object",
                expected: self.rules.rank,
                actual: multiplicities.len(),
            });
        }
        Ok(multiplicities.to_vec())
    }
    /// The morphism `X → Y` with these blocks, checked.
    pub fn morphism(
        &self,
        source: &[usize],
        range: &[usize],
        blocks: Vec<DenseMatrix<K::Element>>,
    ) -> Result<FusionMorphism<K::Element>> {
        let f = FusionMorphism {
            source: self.object(source)?,
            range: self.object(range)?,
            blocks,
        };
        if !self.is_well_defined_morphism(&f) {
            return Err(Error::NotWellDefined(
                "morphism of a fusion category (blocks of the wrong shape or entries)",
            ));
        }
        Ok(f)
    }
    /// `c · id_1`, an endomorphism of the unit.
    pub fn scalar_morphism(&self, c: K::Element) -> Result<FusionMorphism<K::Element>> {
        let unit = self.simple(0);
        let mut f = self.identity_morphism(&unit);
        f.blocks[0] = DenseMatrix::new(1, 1, vec![c])?;
        Ok(f)
    }
    /// The scalar `c` of an endomorphism `c · id_1` of the unit
    /// ([`Error::NotWellDefined`] for another morphism).
    pub fn scalar(&self, f: &FusionMorphism<K::Element>) -> Result<K::Element> {
        let unit = self.simple(0);
        if f.source != unit || f.range != unit {
            return Err(Error::NotWellDefined(
                "scalar (not an endomorphism of the unit)",
            ));
        }
        Ok(f.blocks[0].entry(0, 0).clone())
    }
    /// The scalar `c` of an endomorphism `c · id_a` of a simple `a`.
    pub fn scalar_of_endomorphism(
        &self,
        a: usize,
        f: &FusionMorphism<K::Element>,
    ) -> Result<K::Element> {
        let x = self.simple(a);
        if f.source != x || f.range != x {
            return Err(Error::NotWellDefined(
                "scalar (not an endomorphism of the simple object)",
            ));
        }
        Ok(f.blocks[a].entry(0, 0).clone())
    }

    /// The pentagon on simples (see the module documentation).
    ///
    /// **The equations with a unit index hold by normalization**, which
    /// [`FusionCategory::new`] checks first (`F^{abc}_d = [1]` when `a`, `b`
    /// or `c` is `0`), so release builds skip the quadruples with `0` among
    /// `a, b, c, d` (debug builds check them too); the set of accepted
    /// symbols is the same. Each normalized matrix is `1 × 1`, and on its
    /// one admissible index pair: for `a = 0`, `e = b` and `k = x`, and both
    /// sides are `F^{bcd}_{x; g, l}` (on the right only `f = g` is
    /// admissible in `F^{0bc}_g`); for `b = 0`, `e = a`, `k = l`, and both
    /// are `F^{acd}_{x; g, l}` (`f = c`); for `c = 0`, `g = e`, `l = d`, and
    /// both are `F^{abd}_{x; e, k}` (`f = b`); for `d = 0`, `l = c`, `x =
    /// g`, and both are `F^{abc}_{g; e, k}` (`F^{af0}_g` and `F^{bc0}_k` are
    /// admissible only for `f = k`).
    fn check_pentagon(&self) -> Result<()> {
        let k = &self.field;
        let rules = &*self.rules;
        let r = rules.rank;
        let zero = k.zero();
        for (a, b, c, d) in quadruples(r) {
            if !cfg!(debug_assertions) && (a == 0 || b == 0 || c == 0 || d == 0) {
                continue;
            }
            for x in 0..r {
                for &e in rules.products(a, b) {
                    for &g in rules.products(e, c) {
                        if !rules.has(g, d, x) {
                            continue;
                        }
                        for &l in rules.products(c, d) {
                            for &kk in rules.products(b, l) {
                                if !rules.has(a, kk, x) {
                                    continue;
                                }
                                let left = k.times(
                                    f_or_zero(self.symbol(e, c, d, x).get(g, l), &zero),
                                    f_or_zero(self.symbol(a, b, l, x).get(e, kk), &zero),
                                )?;
                                let mut right = k.zero();
                                for &f in rules.products(b, c) {
                                    let (Some(p), Some(q), Some(s)) = (
                                        self.symbol(a, b, c, g).get(e, f),
                                        self.symbol(a, f, d, x).get(g, kk),
                                        self.symbol(b, c, d, kk).get(f, l),
                                    ) else {
                                        continue;
                                    };
                                    right = k.plus(&right, &k.times(&k.times(p, q)?, s)?)?;
                                }
                                if left != right {
                                    return Err(Error::AxiomFails("pentagon (on simple objects)"));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// `e_a = 1 / F^{a a* a}_{a; 0, 0}`, after checking the second snake.
    fn evaluation_scalars(&self) -> Result<Vec<K::Element>> {
        let k = &self.field;
        (0..self.rules.rank)
            .map(|a| {
                let d = self.rules.dual(a);
                let first = self.symbol(a, d, a, a).get(0, 0).ok_or(Error::AxiomFails(
                    "rigidity: F^{a a* a}_a has no entry (0, 0)",
                ))?;
                let e = k.invert(first).map_err(|_| {
                    Error::AxiomFails("rigidity: F^{a a* a}_{a; 0, 0} = 0, so a has no dual")
                })?;
                let second = self
                    .symbol(d, a, d, d)
                    .get_inverse(0, 0)
                    .ok_or(Error::AxiomFails(
                        "rigidity: F^{a* a a*}_{a*} has no entry (0, 0)",
                    ))?;
                if !k.is_one(&k.times(second, &e)?) {
                    return Err(Error::AxiomFails(
                        "rigidity: the second snake fails ((F^{a* a a*}_{a*})⁻¹_{00} e_a ≠ 1)",
                    ));
                }
                Ok(e)
            })
            .collect()
    }

    /// The braided fusion category with these R-symbols, `r([a, b, c]) =
    /// R^{ab}_c`, called for `N_{ab}^c = 1`. Checked: each is invertible,
    /// `R^{0a}_a = R^{a0}_a = 1`, and both hexagons hold on simples
    /// ([`Error::AxiomFails`]).
    pub fn with_braiding(self, r: impl Fn([usize; 3]) -> Result<K::Element>) -> Result<Self> {
        let k = &self.field;
        let n = self.rules.rank;
        if (0..n).any(|a| (0..n).any(|b| self.rules.products(a, b) != self.rules.products(b, a))) {
            return Err(Error::AxiomFails(
                "the fusion rules are not commutative, so there is no braiding",
            ));
        }
        let mut values = vec![k.zero(); n * n * n];
        let mut inverse = values.clone();
        for a in 0..n {
            for b in 0..n {
                for &c in self.rules.products(a, b) {
                    let value = r([a, b, c])?;
                    if !k.is_well_defined_element(&value) {
                        return Err(Error::NotWellDefined(
                            "R-symbol (not an element of the field)",
                        ));
                    }
                    if (a == 0 || b == 0) && !k.is_one(&value) {
                        return Err(Error::AxiomFails(
                            "the R-symbols are not normalized: R^{0a} or R^{a0} ≠ 1",
                        ));
                    }
                    let at = (a * n + b) * n + c;
                    inverse[at] = k
                        .invert(&value)
                        .map_err(|_| Error::AxiomFails("an R-symbol is zero"))?;
                    values[at] = value;
                }
            }
        }
        let category = Self {
            braiding: Some(Arc::new(Braiding { r: values, inverse })),
            ..self
        };
        category.check_hexagons()?;
        Ok(category)
    }

    /// The two hexagons on simples (see the module documentation).
    ///
    /// **The equations with a unit among `a, b, c` hold by normalization**
    /// of the F-symbols (checked by [`FusionCategory::new`]) and of the
    /// R-symbols (`R^{0a}_a = R^{a0}_a = 1`, checked by
    /// [`FusionCategory::with_braiding`] before this), so release builds
    /// skip them (debug builds check them too); the set of accepted symbols
    /// is the same. Every F-matrix with a unit among its first three
    /// indices is `[1]`, and so is its inverse; on the one admissible
    /// choice of the summation index, both sides of the first hexagon are
    /// `1` for `a = 0`, `R^{ac}_x` for `b = 0` and `R^{ab}_x` for `c = 0`,
    /// and both sides of the second are `R^{bc}_x`, `R^{ac}_x` and `1`.
    fn check_hexagons(&self) -> Result<()> {
        let k = &self.field;
        let rules = &*self.rules;
        let n = rules.rank;
        let braiding = self
            .braiding
            .as_ref()
            .ok_or(Error::DoesNotExist("braiding"))?;
        let rr = |a: usize, b: usize, c: usize| &braiding.r[(a * n + b) * n + c];
        let zero = k.zero();
        for a in 0..n {
            for b in 0..n {
                for c in 0..n {
                    if !cfg!(debug_assertions) && (a == 0 || b == 0 || c == 0) {
                        continue;
                    }
                    for x in 0..n {
                        // First hexagon: rows e ∈ a ⊗ b with x ∈ e ⊗ c,
                        // columns g ∈ c ⊗ a with x ∈ b ⊗ g.
                        let first = self.symbol(a, b, c, x);
                        for &e in &first.rows {
                            for &g in &self.symbol(b, c, a, x).cols {
                                let mut left = k.zero();
                                for &f in &first.cols {
                                    let (Some(p), Some(q)) =
                                        (first.get(e, f), self.symbol(b, c, a, x).get(f, g))
                                    else {
                                        continue;
                                    };
                                    left =
                                        k.plus(&left, &k.times(&k.times(p, rr(a, f, x))?, q)?)?;
                                }
                                let right = match self.symbol(b, a, c, x).get(e, g) {
                                    Some(m) => k.times(&k.times(rr(a, b, e), m)?, rr(a, c, g))?,
                                    None => zero.clone(),
                                };
                                if left != right {
                                    return Err(Error::AxiomFails(
                                        "first hexagon (on simple objects)",
                                    ));
                                }
                            }
                        }
                        // Second hexagon: rows f ∈ b ⊗ c with x ∈ a ⊗ f,
                        // columns g ∈ c ⊗ a with x ∈ g ⊗ b.
                        for &f in &first.cols {
                            for &g in &self.symbol(c, a, b, x).rows {
                                let mut left = k.zero();
                                for &e in &first.rows {
                                    let (Some(p), Some(q)) = (
                                        first.get_inverse(f, e),
                                        self.symbol(c, a, b, x).get_inverse(e, g),
                                    ) else {
                                        continue;
                                    };
                                    left =
                                        k.plus(&left, &k.times(&k.times(p, rr(e, c, x))?, q)?)?;
                                }
                                let right = match self.symbol(a, c, b, x).get_inverse(f, g) {
                                    Some(m) => k.times(&k.times(rr(b, c, f), m)?, rr(a, c, g))?,
                                    None => zero.clone(),
                                };
                                if left != right {
                                    return Err(Error::AxiomFails(
                                        "second hexagon (on simple objects)",
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The pivotal fusion category with the coefficients `t_a` (see the
    /// module documentation). Checked: `t_0 = 1`, each `t_a ≠ 0`, and the
    /// pivotal structure is monoidal on every pair of simples
    /// ([`crate::check::pivotal_coherence`]; [`Error::AxiomFails`]).
    pub fn with_pivotal(self, t: Vec<K::Element>) -> Result<Self> {
        let k = &self.field;
        if t.len() != self.rules.rank {
            return Err(Error::WrongLength {
                what: "pivotal coefficients",
                expected: self.rules.rank,
                actual: t.len(),
            });
        }
        if !k.is_one(&t[0]) {
            return Err(Error::AxiomFails(
                "the pivotal coefficient of the unit is not 1",
            ));
        }
        let inverse = t
            .iter()
            .map(|x| {
                if !k.is_well_defined_element(x) {
                    return Err(Error::NotWellDefined(
                        "pivotal coefficient (not an element of the field)",
                    ));
                }
                k.invert(x)
                    .map_err(|_| Error::AxiomFails("a pivotal coefficient is zero"))
            })
            .collect::<Result<Vec<_>>>()?;
        let category = Self {
            pivotal: Some(Arc::new(Pivotal { t, inverse })),
            ..self
        };
        check::pivotal_coherence(&category, &category.simples())?;
        Ok(category)
    }

    /// The same category without its braiding (to compare structures, or
    /// to give it another braiding).
    pub fn without_braiding(&self) -> Self {
        Self {
            braiding: None,
            ..self.clone()
        }
    }
    /// The same category without its pivotal structure.
    pub fn without_pivotal(&self) -> Self {
        Self {
            pivotal: None,
            ..self.clone()
        }
    }

    /// Whether the pivotal structure is spherical: `d^L_a = d^R_a` for
    /// every simple `a` (see the module documentation;
    /// [`Error::DoesNotExist`] without a pivotal structure).
    pub fn is_spherical(&self) -> Result<bool> {
        Ok(check::spherical_coherence(self, &self.simples()).is_ok())
    }

    /// The same structure over another field, through a ring homomorphism
    /// `map` on the symbols (a [`crate::CyclotomicReduction`], an embedding
    /// of cyclotomic fields), rebuilt and checked by the constructors: a
    /// homomorphism preserves the pentagon and hexagons, but an F-matrix or
    /// a symbol may become singular.
    pub fn map_field<L: Field>(
        &self,
        field: L,
        map: impl Fn(&K::Element) -> Result<L::Element>,
    ) -> Result<FusionCategory<L>> {
        let mapped = FusionCategory::new(field, (*self.rules).clone(), |[a, b, c, d, e, f]| {
            map(self.symbol(a, b, c, d).get(e, f).ok_or(Error::AxiomFails(
                "an F-symbol is missing at admissible indices",
            ))?)
        })?;
        let mapped = match &self.braiding {
            None => mapped,
            Some(_) => mapped.with_braiding(|[a, b, c]| {
                map(self
                    .r_symbol([a, b, c])
                    .ok_or(Error::AxiomFails("an R-symbol is missing"))?)
            })?,
        };
        match &self.pivotal {
            None => Ok(mapped),
            Some(p) => {
                let t = p.t.iter().map(&map).collect::<Result<Vec<_>>>()?;
                mapped.with_pivotal(t)
            }
        }
    }

    /// The Deligne product `C ⊠ D` over the same field: simples `(a, b) =
    /// a r' + b`, F-, R-symbols and pivotal coefficients the products of
    /// those of the factors (the braiding and pivotal structure present iff
    /// both factors have them); [`Error::CategoryMismatch`] for different
    /// fields.
    ///
    /// **Assembled from the factors.** The product is an internal
    /// construction from two checked categories, whose axioms follow from
    /// theirs, so release builds do not re-check the pentagon, the
    /// hexagons and the pivotal structure, and take the inverses of the
    /// F-matrices from the factors; debug builds check everything the
    /// constructors check. The rigidity scalars are computed (and the
    /// second snake checked) as by [`FusionCategory::new`], and the R-symbols
    /// and pivotal coefficients are inverted as by the constructors, so the
    /// category is the one the checked constructors build from the same
    /// symbols. Proof:
    ///
    /// - The admissible indices of the product are the pairs of admissible
    ///   indices of the factors (`N^{(c,c')}_{(a,a')(b,b')} = N_{ab}^c
    ///   N_{a'b'}^{c'}`), in lexicographic order, so `F^{(a,a')(b,b')(c,c')}_{(d,d')}`
    ///   is the Kronecker product `F^{abc}_d ⊗ F^{a'b'c'}_{d'}`, whose
    ///   inverse is `(F^{abc}_d)⁻¹ ⊗ (F^{a'b'c'}_{d'})⁻¹`, the unique inverse,
    ///   which elimination also finds.
    /// - Each side of the pentagon and of the hexagons of the product is the
    ///   product of the same side for `C` and for `D`: each term is a
    ///   product of symbols, and a sum over the admissible pairs `(f, f')`
    ///   is the product of the two sums. The symbols with a unit index are
    ///   `1 · 1`, as the unit `(0, 0)` has unit components.
    /// - Pivotal structure (a sketch): identify `Hom((c, c'), (X ⊠ X') ⊗ (Y
    ///   ⊠ Y'))` with `Hom(c, X ⊗ Y) ⊗ Hom(c', X' ⊗ Y')`, the pieces `((a,
    ///   a'), (b, b'))` with the pairs of pieces and the multiplicity index
    ///   `i_1 x'_{a'} + i_2` with `(i_1, i_2)`. On the objects `X ⊠ X'`
    ///   (multiplicities `x_a x'_{a'}`), which include the simples and are
    ///   closed under `⊗` and duals, the associators, unitors, evaluations
    ///   and coevaluations (left and right), and the tensor products and
    ///   composites of morphisms, are the Kronecker products of those of
    ///   `C` and `D` under these identifications, as each acts on the
    ///   simple components by a product of symbols (`F`, `e`, `t`) and on
    ///   the multiplicity indices by the identity. The checks of
    ///   [`crate::check::pivotal_coherence`] on the simples are equalities
    ///   between such composites with the same bracketings at both ends, so
    ///   each is the Kronecker product of the same equality in `C` and in
    ///   `D`, both of which passed it in [`FusionCategory::with_pivotal`].
    pub fn deligne_product(&self, other: &Self) -> Result<Self> {
        if self.field != other.field {
            return Err(Error::CategoryMismatch);
        }
        let k = &self.field;
        let s = other.rank();
        let rules = self.rules.deligne_product(&other.rules)?;
        let r = rules.rank;
        let pairs = |x: &[usize], y: &[usize]| -> Vec<usize> {
            x.iter()
                .flat_map(|&u| y.iter().map(move |&v| u * s + v))
                .collect()
        };
        let mut symbols = Vec::with_capacity(r * r * r * r);
        for (a, b, c, d) in quadruples(r) {
            let x = self.symbol(a / s, b / s, c / s, d / s);
            let y = other.symbol(a % s, b % s, c % s, d % s);
            symbols.push(FMatrix {
                rows: pairs(&x.rows, &y.rows),
                cols: pairs(&x.cols, &y.cols),
                matrix: x.matrix.kronecker(k, &y.matrix)?,
                inverse: x.inverse.kronecker(k, &y.inverse)?,
            });
        }
        let mut product = Self {
            field: k.clone(),
            rules: Arc::new(rules),
            f: Arc::new(symbols),
            ev: Arc::new(Vec::new()),
            braiding: None,
            pivotal: None,
        };
        product.ev = Arc::new(product.evaluation_scalars()?);
        let (r1, r2) = (self.rank(), s);
        if let (Some(p), Some(q)) = (&self.braiding, &other.braiding) {
            let mut values = vec![k.zero(); r * r * r];
            let mut inverse = values.clone();
            for a in 0..r {
                for b in 0..r {
                    for &c in product.rules.products(a, b) {
                        let at = (a * r + b) * r + c;
                        let x = &p.r[(a / s * r1 + b / s) * r1 + c / s];
                        let y = &q.r[(a % s * r2 + b % s) * r2 + c % s];
                        let value = k.times(x, y)?;
                        inverse[at] = k
                            .invert(&value)
                            .map_err(|_| Error::AxiomFails("an R-symbol is zero"))?;
                        values[at] = value;
                    }
                }
            }
            product.braiding = Some(Arc::new(Braiding { r: values, inverse }));
        }
        if let (Some(p), Some(q)) = (&self.pivotal, &other.pivotal) {
            let t = try_map(0..r, |x| k.times(&p.t[x / s], &q.t[x % s]))?;
            let inverse = try_map(t.iter(), |x| {
                k.invert(x)
                    .map_err(|_| Error::AxiomFails("a pivotal coefficient is zero"))
            })?;
            product.pivotal = Some(Arc::new(Pivotal { t, inverse }));
        }
        if cfg!(debug_assertions) {
            product.check_assembled()?;
        }
        Ok(product)
    }

    /// The checks of the constructors on an assembled category (debug
    /// builds; see [`FusionCategory::deligne_product`]): the symbols are
    /// elements, normalized, the stored inverses are inverses, and the
    /// pentagon, the hexagons and the pivotal coherence hold.
    fn check_assembled(&self) -> Result<()> {
        let k = &self.field;
        let r = self.rules.rank;
        for ((a, b, c, _), fm) in quadruples(r).zip(self.f.iter()) {
            if fm
                .matrix
                .entries()
                .iter()
                .any(|x| !k.is_well_defined_element(x))
            {
                return Err(Error::NotWellDefined(
                    "F-symbol (not an element of the field)",
                ));
            }
            if (a == 0 || b == 0 || c == 0)
                && !fm.rows.is_empty()
                && fm.matrix != DenseMatrix::identity(k, 1)?
            {
                return Err(Error::AxiomFails(
                    "the F-symbols are not normalized: F^{abc}_d ≠ 1 with a, b or c the unit",
                ));
            }
            if fm.matrix.product(k, &fm.inverse)? != DenseMatrix::identity(k, fm.rows.len())? {
                return Err(Error::AxiomFails("an F-matrix is not invertible"));
            }
        }
        self.check_pentagon()?;
        if let Some(braiding) = &self.braiding {
            // `R^{0a}_a` at `(0 r + a) r + a`, `R^{a0}_a` at `(a r + 0) r + a`.
            if (0..r)
                .any(|a| !k.is_one(&braiding.r[a * r + a]) || !k.is_one(&braiding.r[a * r * r + a]))
            {
                return Err(Error::AxiomFails(
                    "the R-symbols are not normalized: R^{0a} or R^{a0} ≠ 1",
                ));
            }
            self.check_hexagons()?;
        }
        if self.pivotal.is_some() {
            check::pivotal_coherence(self, &self.simples())?;
        }
        Ok(())
    }

    // ----- the structure on general objects -----

    fn check_object(&self, x: &[usize]) -> Result<()> {
        if x.len() != self.rules.rank {
            return Err(Error::NotWellDefined(
                "object of a fusion category (wrong length)",
            ));
        }
        Ok(())
    }

    /// The bases of `Hom(c, X ⊗ Y)` (see [`Layout`]).
    // The simples index several parallel arrays (multiplicities, layouts).
    #[allow(clippy::needless_range_loop)]
    fn layout(&self, x: &[usize], y: &[usize]) -> Result<Layout<'_>> {
        let rules = &*self.rules;
        let r = rules.rank;
        let mut pairs = vec![usize::MAX; r * r];
        let mut offsets = Vec::new();
        let mut sizes = vec![0usize; r];
        for a in 0..r {
            if x[a] == 0 {
                continue;
            }
            for b in 0..r {
                if y[b] == 0 {
                    continue;
                }
                let size = x[a].checked_mul(y[b]).ok_or(Error::TooLarge)?;
                pairs[a * r + b] = offsets.len();
                for &c in rules.products(a, b) {
                    offsets.push(sizes[c]);
                    sizes[c] = sizes[c].checked_add(size).ok_or(Error::TooLarge)?;
                }
            }
        }
        // The pairs are visited in lexicographic order, so the offsets are
        // increasing in `(a, b)` for each `c`.
        Ok(Layout {
            rules,
            pairs,
            offsets,
            sizes,
        })
    }

    /// The sizes of [`FusionCategory::layout`] alone, `X ⊗ Y`.
    // The simples index several parallel arrays (multiplicities).
    #[allow(clippy::needless_range_loop)]
    fn tensor_sizes(&self, x: &[usize], y: &[usize]) -> Result<Vec<usize>> {
        let r = self.rules.rank;
        let mut sizes = vec![0usize; r];
        for a in 0..r {
            if x[a] == 0 {
                continue;
            }
            for b in 0..r {
                if y[b] == 0 {
                    continue;
                }
                let size = x[a].checked_mul(y[b]).ok_or(Error::TooLarge)?;
                for &c in self.rules.products(a, b) {
                    sizes[c] = sizes[c].checked_add(size).ok_or(Error::TooLarge)?;
                }
            }
        }
        Ok(sizes)
    }

    fn zero_blocks(&self, x: &[usize], y: &[usize]) -> Result<Vec<DenseMatrix<K::Element>>> {
        try_map(x.iter().zip(y), |(&m, &n)| {
            DenseMatrix::zero(&self.field, m, n)
        })
    }

    /// `X*`.
    fn dual_object(&self, x: &[usize]) -> Vec<usize> {
        let mut out = vec![0; x.len()];
        for (a, &m) in x.iter().enumerate() {
            out[self.rules.dual(a)] = m;
        }
        out
    }

    /// The associator `α_{X,Y,Z}` or its inverse (see the module
    /// documentation).
    // The simples index several parallel arrays (multiplicities, layouts).
    #[allow(clippy::needless_range_loop)]
    fn associator(
        &self,
        x: &[usize],
        y: &[usize],
        z: &[usize],
        inverse: bool,
    ) -> Result<FusionMorphism<K::Element>> {
        for o in [x, y, z] {
            self.check_object(o)?;
        }
        let r = self.rules.rank;
        let k = &self.field;
        let xy = self.layout(x, y)?;
        let w = &xy.sizes;
        let wz = self.layout(w, z)?;
        let yz = self.layout(y, z)?;
        let u = &yz.sizes;
        let xu = self.layout(x, u)?;
        let left = wz.sizes.clone();
        let right = xu.sizes.clone();
        let (source, range) = if inverse {
            (&right, &left)
        } else {
            (&left, &right)
        };
        let mut blocks = self.zero_blocks(source, range)?;
        // Every admissible `(a, b, e, c, d, f)` once: `e ∈ a ⊗ b`, `d ∈ e
        // ⊗ c` and `f` a column of `F^{abc}_d`, with `x_a y_b z_c > 0` (the
        // tuples at which the layouts have offsets).
        let rules = &*self.rules;
        for a in (0..r).filter(|&a| x[a] > 0) {
            for b in (0..r).filter(|&b| y[b] > 0) {
                for (&e, &o1) in rules.products(a, b).iter().zip(xy.offsets_of(a, b)) {
                    for c in (0..r).filter(|&c| z[c] > 0) {
                        for (&d, &o2) in rules.products(e, c).iter().zip(wz.offsets_of(e, c)) {
                            let fm = self.symbol(a, b, c, d);
                            let block = &mut blocks[d];
                            for &f in &fm.cols {
                                let Some(o3) = yz.offset(f, b, c) else {
                                    continue;
                                };
                                let Some(o4) = xu.offset(d, a, f) else {
                                    continue;
                                };
                                let value = if inverse {
                                    fm.get_inverse(f, e)
                                } else {
                                    fm.get(e, f)
                                };
                                let Some(value) = value else { continue };
                                if k.is_zero(value) {
                                    continue;
                                }
                                for i in 0..x[a] {
                                    for j in 0..y[b] {
                                        let kk = o1 + i * y[b] + j;
                                        for l in 0..z[c] {
                                            let row = o2 + kk * z[c] + l;
                                            let m = o3 + j * z[c] + l;
                                            let col = o4 + i * u[f] + m;
                                            let (p, q) =
                                                if inverse { (col, row) } else { (row, col) };
                                            *block.entry_mut(p, q) = value.clone();
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(FusionMorphism {
            source: source.clone(),
            range: range.clone(),
            blocks,
        })
    }

    /// `σ_{X,Y}` or its inverse `σ⁻¹_{X,Y}: Y ⊗ X → X ⊗ Y`.
    // The simples index several parallel arrays (multiplicities, layouts).
    #[allow(clippy::needless_range_loop)]
    fn braiding_morphism(
        &self,
        x: &[usize],
        y: &[usize],
        inverse: bool,
    ) -> Result<FusionMorphism<K::Element>> {
        self.check_object(x)?;
        self.check_object(y)?;
        let braiding = self
            .braiding
            .as_ref()
            .ok_or(Error::DoesNotExist("braiding"))?;
        let r = self.rules.rank;
        let (xy, yx) = (self.layout(x, y)?, self.layout(y, x)?);
        let (source, range) = if inverse {
            (&yx.sizes, &xy.sizes)
        } else {
            (&xy.sizes, &yx.sizes)
        };
        let mut blocks = self.zero_blocks(source, range)?;
        for a in (0..r).filter(|&a| x[a] > 0) {
            for b in (0..r).filter(|&b| y[b] > 0) {
                for (&c, &o) in self.rules.products(a, b).iter().zip(xy.offsets_of(a, b)) {
                    let Some(o2) = yx.offset(c, b, a) else {
                        continue;
                    };
                    let block = &mut blocks[c];
                    let at = (a * r + b) * r + c;
                    let value = if inverse {
                        &braiding.inverse[at]
                    } else {
                        &braiding.r[at]
                    };
                    for i in 0..x[a] {
                        for j in 0..y[b] {
                            let (row, col) = (o + i * y[b] + j, o2 + j * x[a] + i);
                            let (p, q) = if inverse { (col, row) } else { (row, col) };
                            *block.entry_mut(p, q) = value.clone();
                        }
                    }
                }
            }
        }
        Ok(FusionMorphism {
            source: source.clone(),
            range: range.clone(),
            blocks,
        })
    }

    /// A morphism between `1` and `X ⊗ X*` or `X* ⊗ X` that pairs the
    /// `i`-th copy of each `a` with the `i`-th copy of its dual, with
    /// coefficient `scalar(a)`: into the unit (an evaluation) or out of it
    /// (a coevaluation); `dual_first` puts `X*` first.
    // The simples index several parallel arrays (multiplicities, layouts).
    #[allow(clippy::needless_range_loop)]
    fn pairing(
        &self,
        x: &[usize],
        dual_first: bool,
        into_unit: bool,
        scalar: impl Fn(usize) -> K::Element,
    ) -> Result<FusionMorphism<K::Element>> {
        self.check_object(x)?;
        let dx = self.dual_object(x);
        let layout = if dual_first {
            self.layout(&dx, x)?
        } else {
            self.layout(x, &dx)?
        };
        let unit = self.simple(0);
        let (source, range) = if into_unit {
            (layout.sizes.clone(), unit)
        } else {
            (unit, layout.sizes.clone())
        };
        let mut blocks = self.zero_blocks(&source, &range)?;
        for a in 0..self.rules.rank {
            let d = self.rules.dual(a);
            let pair = if dual_first { (d, a) } else { (a, d) };
            let Some(o) = layout.offset(0, pair.0, pair.1) else {
                continue;
            };
            let value = scalar(a);
            for i in 0..x[a] {
                let at = o + i * x[a] + i;
                let (p, q) = if into_unit { (at, 0) } else { (0, at) };
                *blocks[0].entry_mut(p, q) = value.clone();
            }
        }
        Ok(FusionMorphism {
            source,
            range,
            blocks,
        })
    }

    fn pivotal_data(&self) -> Result<&Pivotal<K::Element>> {
        self.pivotal
            .as_deref()
            .ok_or(Error::DoesNotExist("pivotal structure"))
    }
}

impl<K: Field> Category for FusionCategory<K> {
    type Object = Vec<usize>;
    type Morphism = FusionMorphism<K::Element>;
    fn source(&self, f: &Self::Morphism) -> Vec<usize> {
        f.source.clone()
    }
    fn range(&self, f: &Self::Morphism) -> Vec<usize> {
        f.range.clone()
    }
    fn identity_morphism(&self, a: &Vec<usize>) -> Self::Morphism {
        // An identity matrix that cannot be indexed cannot be allocated.
        let blocks = a
            .iter()
            .map(|&n| DenseMatrix::identity(&self.field, n).expect("identity block too large"))
            .collect();
        FusionMorphism {
            source: a.clone(),
            range: a.clone(),
            blocks,
        }
    }
    fn pre_compose(&self, f: &Self::Morphism, g: &Self::Morphism) -> Result<Self::Morphism> {
        if f.range != g.source || f.blocks.len() != g.blocks.len() {
            return Err(Error::NotComposable);
        }
        let blocks = try_map(f.blocks.iter().zip(&g.blocks), |(x, y)| {
            x.product(&self.field, y)
        })?;
        Ok(FusionMorphism {
            source: f.source.clone(),
            range: g.range.clone(),
            blocks,
        })
    }
    /// `((f_1 ; f_2) ; f_3) ; …`, as the default, without first cloning
    /// `f_1`.
    fn pre_compose_list(&self, morphisms: &[Self::Morphism]) -> Result<Self::Morphism> {
        match morphisms {
            [] => Err(Error::WrongLength {
                what: "morphisms to compose",
                expected: 1,
                actual: 0,
            }),
            [f] => Ok(f.clone()),
            [f, g, rest @ ..] => rest
                .iter()
                .try_fold(self.pre_compose(f, g)?, |acc, h| self.pre_compose(&acc, h)),
        }
    }
    fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &Vec<usize>) -> bool {
        a.len() == self.rules.rank
    }
    fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool {
        let r = self.rules.rank;
        f.source.len() == r
            && f.range.len() == r
            && f.blocks.len() == r
            && f.blocks.iter().enumerate().all(|(a, m)| {
                m.rows() == f.source[a]
                    && m.cols() == f.range[a]
                    && m.entries()
                        .iter()
                        .all(|x| self.field.is_well_defined_element(x))
            })
    }
}

impl<K: FiniteField> FiniteHomSets for FusionCategory<K> {
    /// Every family of blocks, as the words over the listed field elements
    /// of length `Σ_a x_a y_a` (blocks in order, each row after row), the
    /// last entry fastest.
    fn morphisms(
        &self,
        x: &Vec<usize>,
        y: &Vec<usize>,
        limit: usize,
    ) -> Result<Vec<Self::Morphism>> {
        self.check_object(x)?;
        self.check_object(y)?;
        let elements = self.field.elements();
        let q = elements.len();
        let mut len = 0usize;
        for (&m, &n) in x.iter().zip(y) {
            len = m
                .checked_mul(n)
                .and_then(|s| len.checked_add(s))
                .ok_or(Error::LimitExceeded { limit })?;
        }
        let count = u32::try_from(len)
            .ok()
            .and_then(|e| q.checked_pow(e))
            .filter(|&c| c <= limit)
            .ok_or(Error::LimitExceeded { limit })?;
        let mut digits = vec![0usize; len];
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            let mut at = 0;
            let mut blocks = Vec::with_capacity(x.len());
            for (&m, &n) in x.iter().zip(y) {
                let entries = digits[at..at + m * n]
                    .iter()
                    .map(|&d| elements[d].clone())
                    .collect();
                blocks.push(DenseMatrix::new(m, n, entries)?);
                at += m * n;
            }
            out.push(FusionMorphism {
                source: x.clone(),
                range: y.clone(),
                blocks,
            });
            for d in digits.iter_mut().rev() {
                *d += 1;
                if *d < q {
                    break;
                }
                *d = 0;
            }
        }
        Ok(out)
    }
}

impl<K: Field> PreAdditive for FusionCategory<K> {
    fn zero_morphism(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Self::Morphism> {
        self.check_object(a)?;
        self.check_object(b)?;
        Ok(FusionMorphism {
            source: a.clone(),
            range: b.clone(),
            blocks: self.zero_blocks(a, b)?,
        })
    }
    fn addition_for_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        if f.source != g.source || f.range != g.range {
            return Err(Error::NotParallel);
        }
        let blocks = try_map(f.blocks.iter().zip(&g.blocks), |(x, y)| {
            x.sum(&self.field, y)
        })?;
        Ok(FusionMorphism {
            blocks,
            ..f.clone()
        })
    }
    fn additive_inverse_for_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        let minus_one = self.field.integer(-1);
        let blocks = try_map(f.blocks.iter(), |x| x.scale(&self.field, &minus_one))?;
        Ok(FusionMorphism {
            blocks,
            ..f.clone()
        })
    }
}

impl<K: Field> HasZeroObject for FusionCategory<K> {
    fn zero_object(&self) -> Result<Vec<usize>> {
        Ok(vec![0; self.rules.rank])
    }
    fn universal_morphism_into_zero_object(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.zero_morphism(a, &vec![0; self.rules.rank])
    }
    fn universal_morphism_from_zero_object(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.zero_morphism(&vec![0; self.rules.rank], a)
    }
}

impl<K: Field> MonoidalCategory for FusionCategory<K> {
    fn tensor_unit(&self) -> Result<Vec<usize>> {
        Ok(self.simple(0))
    }
    fn tensor_product_on_objects(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Vec<usize>> {
        self.check_object(a)?;
        self.check_object(b)?;
        self.tensor_sizes(a, b)
    }
    /// The Kronecker products `f_a ⊗ g_b` on the pieces `(a, b)` of each
    /// simple `c`: entry `(o_{ab} + i y_b + k, o'_{ab} + j y'_b + l)` of
    /// the block of `c` is `(f_a)_{ij} (g_b)_{kl}` (`y_b`, `y'_b` the
    /// multiplicities of `b` in the source and range of `g`). Each nonzero
    /// product is computed once and written into every `c ∈ a ⊗ b`; the
    /// other entries are the zeros of the blocks (`x · 0 = 0 · y = 0`).
    fn tensor_product_on_morphisms(
        &self,
        f: &Self::Morphism,
        g: &Self::Morphism,
    ) -> Result<Self::Morphism> {
        if !self.is_well_defined_morphism(f) || !self.is_well_defined_morphism(g) {
            return Err(Error::NotWellDefined("morphism of a fusion category"));
        }
        let r = self.rules.rank;
        let k = &self.field;
        let source = self.layout(&f.source, &g.source)?;
        let range = self.layout(&f.range, &g.range)?;
        let mut blocks = self.zero_blocks(&source.sizes, &range.sizes)?;
        // The nonzero entries `(k, l, y)` of the blocks of `g`, block `b`
        // at `support[starts[b]..starts[b + 1]]`.
        let mut starts = Vec::with_capacity(r + 1);
        let mut support = Vec::new();
        starts.push(0);
        for m in &g.blocks {
            for i in 0..m.rows() {
                for (j, y) in m.row(i).iter().enumerate() {
                    if !k.is_zero(y) {
                        support.push((i, j, y));
                    }
                }
            }
            starts.push(support.len());
        }
        let nonzero_g: Vec<usize> = (0..r).filter(|&b| starts[b + 1] > starts[b]).collect();
        let mut places = Vec::new();
        for (a, fa) in f.blocks.iter().enumerate() {
            if fa.rows() == 0 || fa.cols() == 0 {
                continue;
            }
            for &b in &nonzero_g {
                places.clear();
                places.extend(
                    self.rules.products(a, b).iter().filter_map(|&c| {
                        Some((c, source.offset(c, a, b)?, range.offset(c, a, b)?))
                    }),
                );
                let gb = &support[starts[b]..starts[b + 1]];
                if places.is_empty() {
                    continue;
                }
                let (rows_b, cols_b) = (g.source[b], g.range[b]);
                for i in 0..fa.rows() {
                    for (j, x) in fa.row(i).iter().enumerate() {
                        if k.is_zero(x) {
                            continue;
                        }
                        for &(kk, l, y) in gb {
                            let value = k.times(x, y)?;
                            let (row, col) = (i * rows_b + kk, j * cols_b + l);
                            for &(c, o, o2) in &places {
                                *blocks[c].entry_mut(o + row, o2 + col) = value.clone();
                            }
                        }
                    }
                }
            }
        }
        Ok(FusionMorphism {
            source: source.sizes,
            range: range.sizes,
            blocks,
        })
    }
    fn associator_left_to_right(
        &self,
        a: &Vec<usize>,
        b: &Vec<usize>,
        c: &Vec<usize>,
    ) -> Result<Self::Morphism> {
        self.associator(a, b, c, false)
    }
    fn associator_right_to_left(
        &self,
        a: &Vec<usize>,
        b: &Vec<usize>,
        c: &Vec<usize>,
    ) -> Result<Self::Morphism> {
        self.associator(a, b, c, true)
    }
    fn left_unitor(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.check_object(a)?;
        Ok(self.identity_morphism(a))
    }
    fn left_unitor_inverse(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.left_unitor(a)
    }
    fn right_unitor(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.left_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.left_unitor(a)
    }
}

impl<K: Field> BraidedMonoidalCategory for FusionCategory<K> {
    fn braiding(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Self::Morphism> {
        self.braiding_morphism(a, b, false)
    }
    fn braiding_inverse(&self, a: &Vec<usize>, b: &Vec<usize>) -> Result<Self::Morphism> {
        self.braiding_morphism(a, b, true)
    }
}

impl<K: Field> RigidMonoidalCategory for FusionCategory<K> {
    fn dual_on_objects(&self, a: &Vec<usize>) -> Result<Vec<usize>> {
        self.check_object(a)?;
        Ok(self.dual_object(a))
    }
    /// `e_a` on the pairs of the `i`-th copies of `a*` and `a`.
    fn evaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.pairing(a, true, true, |x| self.ev[x].clone())
    }
    fn coevaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        self.pairing(a, false, false, |_| self.field.one())
    }
    /// The left mate `f*: Y* → X*` directly: the block of `a*` is the
    /// transpose of the block of `a`. Proof: the mate is linear in `f`,
    /// reverses composites, and is the identity on identities (the second
    /// snake). Write `f = Σ (f_a)_{ij} π_{a,i} ; ι_{a,j}`, with `π_{a,i}: X
    /// → a` and `ι_{a,j}: a → Y` the projection onto the `i`-th copy of
    /// `a` and the inclusion of the `j`-th. Every structure morphism here
    /// is the direct sum of those of the simple components, with the `i`-th
    /// copy of `a` paired with the `i`-th copy of `a*`, so the mate of
    /// `ι_{a,j}` is the projection of `Y*` onto the `j`-th copy of `a*`, and
    /// that of `π_{a,i}` the inclusion of the `i`-th copy of `a*` into
    /// `X*`; hence `f* = Σ (f_a)_{ij} π_{a*,j} ; ι_{a*,i}`. The same as
    /// [`crate::duality::left_dual_on_morphisms`] entry by entry
    /// (`tests/speed_round4.rs`), with the same errors for objects of the
    /// wrong length and ill-formed blocks.
    fn dual_on_morphisms(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        self.check_object(&f.source)?;
        self.check_object(&f.range)?;
        if !self.is_well_defined_morphism(f) {
            return Err(Error::NotWellDefined("morphism of a fusion category"));
        }
        // The block of `b = a*` is that of `a = b*` transposed.
        let blocks = (0..self.rules.rank)
            .map(|b| f.blocks[self.rules.dual(b)].transpose())
            .collect();
        Ok(FusionMorphism {
            source: self.dual_object(&f.range),
            range: self.dual_object(&f.source),
            blocks,
        })
    }
}

impl<K: Field> PivotalCategory for FusionCategory<K> {
    /// `t_a e_{a*}` on the pairs of the `i`-th copies of `a` and `a*`.
    fn right_evaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        let p = self.pivotal_data()?;
        let k = &self.field;
        let scalars = (0..self.rules.rank)
            .map(|x| k.times(&p.t[x], &self.ev[self.rules.dual(x)]))
            .collect::<Result<Vec<_>>>()?;
        self.pairing(a, false, true, |x| scalars[x].clone())
    }
    /// `t_a⁻¹` on the pairs of the `i`-th copies of `a*` and `a`.
    fn right_coevaluation_for_dual(&self, a: &Vec<usize>) -> Result<Self::Morphism> {
        let p = self.pivotal_data()?;
        self.pairing(a, true, false, |x| p.inverse[x].clone())
    }
}

/// The conjugate transpose of the blocks ([`Field::conjugate`]): always a
/// dagger category; it is dagger monoidal (braided) iff the F-matrices (the
/// R-symbols) are unitary, which depends on the gauge of the symbols
/// ([`crate::check::dagger_monoidal_coherence`] tells on simples).
impl<K: Field> DaggerCategory for FusionCategory<K> {
    fn dagger(&self, f: &Self::Morphism) -> Result<Self::Morphism> {
        let blocks = try_map(f.blocks.iter(), |m| m.adjoint(&self.field))?;
        Ok(FusionMorphism {
            source: f.range.clone(),
            range: f.source.clone(),
            blocks,
        })
    }
}
