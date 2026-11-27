//! The checks of round 3 reject what they must: each test builds fake
//! structures, each breaking one law of the definition (as far as the
//! other laws allow), and asserts that the check reports that law; the
//! genuine structure the fakes are made from passes. Homomorphism
//! structures (`ν` not injective, not natural, `H` not a functor: not
//! identities, wrong ends, not compatible with composites), monoidal
//! structures (unitor, associator ends, triangle, pentagon, bifunctor law,
//! naturality of `α`, `λ`, `ρ`), braidings (each hexagon, naturality,
//! symmetry), closed structures (a wrong evaluation, transposes),
//! subobject classifiers (also one with two classifying morphisms for one
//! monomorphism), the lattice of subobjects (each law), and limits and
//! colimits of diagrams.
use caylex_cap::{
    BraidedMonoidalCategory, CartesianMonoidal, Category, ClosedMonoidalCategory, Cone, ConeOf,
    Diagram, DiagramOf, Error, FinMap, FinSets, FiniteHomSets, HasCoequalizers, HasCoproducts,
    HasDirectProducts, HasEqualizers, HasFiniteColimits, HasFiniteLimits, HasHomomorphismStructure,
    HasSubobjectClassifier, HasSubobjectLattice, HasTerminalObject, IsomorphismTests,
    MonoidalCategory, Result, check,
};

const LIMIT: usize = 1 << 12;

/// That `result` is a rejection by the law `law` (its message).
#[track_caller]
fn rejects(result: Result<()>, law: &str) {
    match result {
        Err(Error::AxiomFails(what) | Error::UniversalPropertyFails(what)) if what == law => {}
        other => panic!("expected the law {law:?} to fail, got {other:?}"),
    }
}

/// `Category` and `FiniteHomSets` of a wrapper, from the field `base`.
macro_rules! delegate {
    ($ty:ty, $object:ty, $morphism:ty) => {
        impl Category for $ty {
            type Object = $object;
            type Morphism = $morphism;
            fn source(&self, f: &$morphism) -> $object {
                self.base.source(f)
            }
            fn range(&self, f: &$morphism) -> $object {
                self.base.range(f)
            }
            fn identity_morphism(&self, a: &$object) -> $morphism {
                self.base.identity_morphism(a)
            }
            fn pre_compose(&self, f: &$morphism, g: &$morphism) -> Result<$morphism> {
                self.base.pre_compose(f, g)
            }
            fn is_equal_for_morphisms(&self, f: &$morphism, g: &$morphism) -> bool {
                self.base.is_equal_for_morphisms(f, g)
            }
            fn is_well_defined_object(&self, a: &$object) -> bool {
                self.base.is_well_defined_object(a)
            }
            fn is_well_defined_morphism(&self, f: &$morphism) -> bool {
                self.base.is_well_defined_morphism(f)
            }
        }
        impl FiniteHomSets for $ty {
            fn morphisms(&self, a: &$object, b: &$object, limit: usize) -> Result<Vec<$morphism>> {
                self.base.morphisms(a, b, limit)
            }
        }
    };
}

fn map(source: usize, range: usize, images: Vec<u32>) -> FinMap {
    FinMap::new(source, range, images).unwrap()
}

fn is_identity(f: &FinMap) -> bool {
    f.source() == f.range() && f.images().iter().enumerate().all(|(x, &y)| y as usize == x)
}

// ---------------------------------------------------------------------
// Homomorphism structures: finite sets over themselves, broken.

#[derive(Clone, Copy, Debug, PartialEq)]
enum HomFake {
    Genuine,
    /// `ν(f)` the first point of `H(a, b)`, for every `f`.
    NuConstant,
    /// On `Hom(2, 2)`, `ν` exchanges the numbers of `id` and of the swap
    /// (and `interpret_as_morphism` too, so `ν` stays a bijection).
    NuNotNatural,
    /// `H(id_a, id_b)` exchanges two points.
    HIdentity,
    /// `H(alpha, beta)` out of an empty `H(a, b)` goes one point too far,
    /// for `alpha` not an identity (so that `H(id, id)` is right).
    HEnds,
    /// `H(swap_2, id_2)` followed by a transposition of `H(2, 2)`: a
    /// 3-cycle, whose square is not `H(id, id)`.
    HComposite,
}

struct FakeHom {
    base: FinSets,
    fake: HomFake,
}
delegate!(FakeHom, usize, FinMap);

/// Exchanges the numbers of `id_2` and of the swap among the maps `2 → 2`.
fn exchange(p: u32) -> u32 {
    match p {
        1 => 2,
        2 => 1,
        p => p,
    }
}

impl HasHomomorphismStructure for FakeHom {
    type Values = FinSets;
    fn hom_structure_category(&self) -> &FinSets {
        &self.base
    }
    fn distinguished_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn hom_structure_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        FinSets.hom_structure_on_objects(a, b)
    }
    fn hom_structure_on_morphisms(&self, alpha: &FinMap, beta: &FinMap) -> Result<FinMap> {
        let h = FinSets.hom_structure_on_morphisms(alpha, beta)?;
        match self.fake {
            HomFake::HIdentity if is_identity(alpha) && is_identity(beta) && h.source() >= 2 => {
                let mut images = h.images().to_vec();
                images.swap(0, 1);
                FinMap::new(h.source(), h.range(), images)
            }
            HomFake::HEnds if h.source() == 0 && !is_identity(alpha) => {
                FinMap::new(0, h.range() + 1, Vec::new())
            }
            HomFake::HComposite
                if alpha.images() == [1, 0] && is_identity(beta) && beta.source() == 2 =>
            {
                FinSets.pre_compose(&h, &map(4, 4, vec![1, 0, 2, 3]))
            }
            _ => Ok(h),
        }
    }
    fn interpret_morphism(&self, f: &FinMap) -> Result<FinMap> {
        let x = FinSets.interpret_morphism(f)?;
        match self.fake {
            HomFake::NuConstant => FinMap::new(1, x.range(), vec![0]),
            HomFake::NuNotNatural if (f.source(), f.range()) == (2, 2) => {
                FinMap::new(1, 4, vec![exchange(x.images()[0])])
            }
            _ => Ok(x),
        }
    }
    fn interpret_as_morphism(&self, a: &usize, b: &usize, x: &FinMap) -> Result<FinMap> {
        match self.fake {
            HomFake::NuNotNatural if (*a, *b) == (2, 2) => {
                let back = FinMap::new(1, 4, vec![exchange(x.images()[0])])?;
                FinSets.interpret_as_morphism(a, b, &back)
            }
            _ => FinSets.interpret_as_morphism(a, b, x),
        }
    }
}

#[test]
fn fake_homomorphism_structures() {
    let check = |fake| {
        check::homomorphism_structure(
            &FakeHom {
                base: FinSets,
                fake,
            },
            &[0, 1, 2],
            LIMIT,
        )
    };
    check(HomFake::Genuine).unwrap();
    rejects(check(HomFake::NuConstant), "ν is not injective");
    rejects(
        check(HomFake::NuNotNatural),
        "naturality: ν(α ; h ; β) ≠ ν(h) ; H(α, β)",
    );
    rejects(check(HomFake::HIdentity), "H(id_a, id_b) ≠ id");
    rejects(
        check(HomFake::HEnds),
        "H(α, β) is not a morphism H(a, b) → H(a', b')",
    );
    rejects(
        check(HomFake::HComposite),
        "H(α' ; α, β ; β') ≠ H(α, β) ; H(α', β')",
    );
}

// ---------------------------------------------------------------------
// Monoidal structures and braidings on lines graded by `Z/3`: objects
// `0, 1, 2`, `Hom(a, a) = μ_3` (a morphism `(a, e)` is `ω^e`), no other
// morphisms; `a ⊗ b = a + b`, `ω^e ⊗ ω^f = ω^{e + f}`, unit `0`. Every
// structure morphism is an exponent; the genuine ones are `0`, and a
// braiding `ω^{χ(a, b)}` satisfies the hexagons iff `χ` is additive in
// each variable, and is symmetric iff `χ(a, b) + χ(b, a) = 0`.

fn add(e: u32, f: u32) -> u32 {
    (e + f) % 3
}
fn first(e: u32, _: u32) -> u32 {
    e
}
fn second(_: u32, f: u32) -> u32 {
    f
}
/// `e ∘ f = e + f + e f`: associative, with `0` neutral, but not additive.
fn twisted(e: u32, f: u32) -> u32 {
    (e + f + e * f) % 3
}
fn none(_: u32, _: u32, _: u32) -> u32 {
    0
}
/// Not a 3-cocycle: the pentagon at `(1, 1, 1, 1)` has `2` against `0`.
fn ones(a: u32, b: u32, c: u32) -> u32 {
    u32::from(a == 1 && b == 1 && c == 1)
}
fn trivial(_: u32, _: u32) -> u32 {
    0
}
/// `a · b`: bilinear, not symmetric (`χ(1, 1) + χ(1, 1) = 2`).
fn product(a: u32, b: u32) -> u32 {
    (a * b) % 3
}
/// Additive in `a`, not in `b`: breaks the first hexagon only.
fn left_additive(a: u32, b: u32) -> u32 {
    if b == 1 { a } else { 0 }
}
/// Additive in `b`, not in `a`: breaks the second hexagon only.
fn right_additive(a: u32, b: u32) -> u32 {
    if a == 1 { b } else { 0 }
}

#[derive(Clone, Copy)]
struct Lines {
    /// The exponent of `f ⊗ g` from those of `f` and `g`.
    tensor: fn(u32, u32) -> u32,
    /// The exponent of `α_{a,b,c}` (that of `α⁻¹` is the opposite).
    associator: fn(u32, u32, u32) -> u32,
    /// Added to the object of `α_{a,b,c}` and `α⁻¹`.
    associator_shift: u32,
    /// The exponent of `λ` (that of `λ⁻¹` is the opposite, plus
    /// `left_inverse_extra`).
    left: u32,
    left_inverse_extra: u32,
    braiding: fn(u32, u32) -> u32,
}

const GENUINE: Lines = Lines {
    tensor: add,
    associator: none,
    associator_shift: 0,
    left: 0,
    left_inverse_extra: 0,
    braiding: trivial,
};

impl Category for Lines {
    type Object = u32;
    type Morphism = (u32, u32);
    fn source(&self, f: &(u32, u32)) -> u32 {
        f.0
    }
    fn range(&self, f: &(u32, u32)) -> u32 {
        f.0
    }
    fn identity_morphism(&self, a: &u32) -> (u32, u32) {
        (*a, 0)
    }
    fn pre_compose(&self, f: &(u32, u32), g: &(u32, u32)) -> Result<(u32, u32)> {
        if f.0 != g.0 {
            return Err(Error::NotComposable);
        }
        Ok((f.0, (f.1 + g.1) % 3))
    }
    fn is_equal_for_morphisms(&self, f: &(u32, u32), g: &(u32, u32)) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &u32) -> bool {
        *a < 3
    }
    fn is_well_defined_morphism(&self, f: &(u32, u32)) -> bool {
        f.0 < 3 && f.1 < 3
    }
}

impl FiniteHomSets for Lines {
    fn morphisms(&self, a: &u32, b: &u32, _: usize) -> Result<Vec<(u32, u32)>> {
        Ok(if a == b {
            (0..3).map(|e| (*a, e)).collect()
        } else {
            Vec::new()
        })
    }
}

impl MonoidalCategory for Lines {
    fn tensor_unit(&self) -> Result<u32> {
        Ok(0)
    }
    fn tensor_product_on_objects(&self, a: &u32, b: &u32) -> Result<u32> {
        Ok((a + b) % 3)
    }
    fn tensor_product_on_morphisms(&self, f: &(u32, u32), g: &(u32, u32)) -> Result<(u32, u32)> {
        Ok(((f.0 + g.0) % 3, (self.tensor)(f.1, g.1)))
    }
    fn associator_left_to_right(&self, a: &u32, b: &u32, c: &u32) -> Result<(u32, u32)> {
        let object = (a + b + c + self.associator_shift) % 3;
        Ok((object, (self.associator)(*a, *b, *c)))
    }
    fn associator_right_to_left(&self, a: &u32, b: &u32, c: &u32) -> Result<(u32, u32)> {
        let (object, e) = self.associator_left_to_right(a, b, c)?;
        Ok((object, (3 - e) % 3))
    }
    fn left_unitor(&self, a: &u32) -> Result<(u32, u32)> {
        Ok((*a, self.left))
    }
    fn left_unitor_inverse(&self, a: &u32) -> Result<(u32, u32)> {
        Ok((*a, (3 - self.left + self.left_inverse_extra) % 3))
    }
    fn right_unitor(&self, a: &u32) -> Result<(u32, u32)> {
        Ok((*a, 0))
    }
    fn right_unitor_inverse(&self, a: &u32) -> Result<(u32, u32)> {
        Ok((*a, 0))
    }
}

impl BraidedMonoidalCategory for Lines {
    fn braiding(&self, a: &u32, b: &u32) -> Result<(u32, u32)> {
        Ok(((a + b) % 3, (self.braiding)(*a, *b)))
    }
    fn braiding_inverse(&self, a: &u32, b: &u32) -> Result<(u32, u32)> {
        let (object, e) = self.braiding(a, b)?;
        Ok((object, (3 - e) % 3))
    }
}

#[test]
fn fake_monoidal_structures() {
    let objects = [0, 1, 2];
    let check = |lines: Lines| check::monoidal_axioms(&lines, &objects, LIMIT);
    check(GENUINE).unwrap();
    rejects(
        check(Lines {
            left_inverse_extra: 1,
            ..GENUINE
        }),
        "the left unitor λ: 1 ⊗ a → a and its inverse are not inverse",
    );
    rejects(
        check(Lines {
            associator_shift: 1,
            ..GENUINE
        }),
        "the associator α: (a ⊗ b) ⊗ c → a ⊗ (b ⊗ c) and its inverse are not inverse",
    );
    // `λ = ω`: natural and invertible, but `α ; (id ⊗ λ) = ω ≠ ρ ⊗ id = 1`.
    rejects(
        check(Lines { left: 1, ..GENUINE }),
        "triangle: α ; (id ⊗ λ) ≠ ρ ⊗ id",
    );
    rejects(
        check(Lines {
            associator: ones,
            ..GENUINE
        }),
        "pentagon",
    );
    rejects(
        check(Lines {
            tensor: twisted,
            ..GENUINE
        }),
        "(f ⊗ g) ; (f' ⊗ g') ≠ (f ; f') ⊗ (g ; g')",
    );
    // `f ⊗ g = f` (on exponents) is a bifunctor with `α` natural, but `id_1
    // ⊗ f = id`; `f ⊗ g = g` dually.
    rejects(
        check(Lines {
            tensor: first,
            ..GENUINE
        }),
        "naturality of λ",
    );
    rejects(
        check(Lines {
            tensor: second,
            ..GENUINE
        }),
        "naturality of ρ",
    );
}

#[test]
fn fake_braidings() {
    let objects = [0, 1, 2];
    let check = |braiding, symmetric| {
        check::braided_axioms(
            &Lines {
                braiding,
                ..GENUINE
            },
            &objects,
            symmetric,
            LIMIT,
        )
    };
    check(trivial, true).unwrap();
    // A braiding that is not symmetric: accepted as a braiding only.
    check(product, false).unwrap();
    rejects(check(product, true), "symmetry: σ_{a,b} ; σ_{b,a} ≠ id");
    rejects(check(left_additive, false), "first hexagon");
    rejects(check(right_additive, false), "second hexagon");
    let inverse_broken = Twisted {
        base: CartesianMonoidal(FinSets),
        twist: Twist::BraidingInverse,
    };
    rejects(
        check::braided_axioms(&inverse_broken, &[2], false, LIMIT),
        "the braiding σ: a ⊗ b → b ⊗ a and its inverse are not inverse",
    );
}

// ---------------------------------------------------------------------
// Naturality of `α` and `σ` alone: the cartesian structure of finite sets
// on the object `2`, with a non-natural automorphism `D` (exchanging the
// first two elements) after `α_{2,2,2}` or `σ_{2,2}`. The pentagon at `(2,
// 2, 2, 2)` and the hexagons at `(2, 2, 2)` also use `α_{4,2,2}` and `σ_{2,
// 4}`, `σ_{4,2}`, which are redefined to make them hold; the triangle uses
// `α_{2,1,2}`, unchanged.

#[derive(Clone, Copy, PartialEq)]
enum Twist {
    None,
    Associator,
    Braiding,
    /// `σ⁻¹_{2,2}` is `σ_{2,2}` followed by `D`.
    BraidingInverse,
}

struct Twisted {
    base: CartesianMonoidal<FinSets>,
    twist: Twist,
}
delegate!(Twisted, usize, FinMap);

/// The automorphism of `0..n` exchanging `0` and `1`.
fn exchange_first(n: usize) -> FinMap {
    let mut images: Vec<u32> = (0..n as u32).collect();
    images.swap(0, 1);
    map(n, n, images)
}

impl Twisted {
    fn twisted_associator(&self) -> Result<FinMap> {
        FinSets.pre_compose(
            &self.base.associator_left_to_right(&2, &2, &2)?,
            &exchange_first(8),
        )
    }
    fn twisted_braiding(&self) -> Result<FinMap> {
        FinSets.pre_compose(&self.base.braiding(&2, &2)?, &exchange_first(4))
    }
}

impl MonoidalCategory for Twisted {
    fn tensor_unit(&self) -> Result<usize> {
        self.base.tensor_unit()
    }
    fn tensor_product_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.base.tensor_product_on_objects(a, b)
    }
    fn tensor_product_on_morphisms(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        self.base.tensor_product_on_morphisms(f, g)
    }
    fn associator_left_to_right(&self, a: &usize, b: &usize, c: &usize) -> Result<FinMap> {
        if self.twist != Twist::Associator {
            return self.base.associator_left_to_right(a, b, c);
        }
        let base = &self.base;
        let id2 = FinSets.identity_morphism(&2);
        match (a, b, c) {
            (2, 2, 2) => self.twisted_associator(),
            // `(α' ⊗ id) ; α_{2,4,2} ; (id ⊗ α') ; α_{2,2,4}⁻¹`.
            (4, 2, 2) => base.pre_compose_list(&[
                base.tensor_product_on_morphisms(&self.twisted_associator()?, &id2)?,
                base.associator_left_to_right(&2, &4, &2)?,
                base.tensor_product_on_morphisms(&id2, &self.twisted_associator()?)?,
                base.associator_right_to_left(&2, &2, &4)?,
            ]),
            _ => base.associator_left_to_right(a, b, c),
        }
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<FinMap> {
        match (self.twist, a, b, c) {
            (Twist::Associator, 2, 2, 2) | (Twist::Associator, 4, 2, 2) => {
                FinSets.inverse(&self.associator_left_to_right(a, b, c)?)
            }
            _ => self.base.associator_right_to_left(a, b, c),
        }
    }
    fn left_unitor(&self, a: &usize) -> Result<FinMap> {
        self.base.left_unitor(a)
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<FinMap> {
        self.base.left_unitor_inverse(a)
    }
    fn right_unitor(&self, a: &usize) -> Result<FinMap> {
        self.base.right_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<FinMap> {
        self.base.right_unitor_inverse(a)
    }
}

impl BraidedMonoidalCategory for Twisted {
    fn braiding(&self, a: &usize, b: &usize) -> Result<FinMap> {
        if self.twist != Twist::Braiding {
            return self.base.braiding(a, b);
        }
        let base = &self.base;
        let id2 = FinSets.identity_morphism(&2);
        let sigma = self.twisted_braiding()?;
        let (lr, rl) = (
            base.associator_left_to_right(&2, &2, &2)?,
            base.associator_right_to_left(&2, &2, &2)?,
        );
        match (a, b) {
            (2, 2) => Ok(sigma),
            // From the first hexagon: `α⁻¹ ; (σ ⊗ id) ; α ; (id ⊗ σ) ; α⁻¹`.
            (2, 4) => base.pre_compose_list(&[
                rl.clone(),
                base.tensor_product_on_morphisms(&sigma, &id2)?,
                lr,
                base.tensor_product_on_morphisms(&id2, &sigma)?,
                rl,
            ]),
            // From the second: `α ; (id ⊗ σ) ; α⁻¹ ; (σ ⊗ id) ; α`.
            (4, 2) => base.pre_compose_list(&[
                lr.clone(),
                base.tensor_product_on_morphisms(&id2, &sigma)?,
                rl,
                base.tensor_product_on_morphisms(&sigma, &id2)?,
                lr,
            ]),
            _ => base.braiding(a, b),
        }
    }
    fn braiding_inverse(&self, a: &usize, b: &usize) -> Result<FinMap> {
        match (self.twist, a, b) {
            (Twist::BraidingInverse, 2, 2) => self.twisted_braiding(),
            (Twist::Braiding, _, _) => FinSets.inverse(&self.braiding(a, b)?),
            _ => self.base.braiding_inverse(a, b),
        }
    }
}

#[test]
fn non_natural_associator_and_braiding() {
    let twisted = |twist| Twisted {
        base: CartesianMonoidal(FinSets),
        twist,
    };
    check::monoidal_axioms(&twisted(Twist::None), &[2], LIMIT).unwrap();
    check::braided_axioms(&twisted(Twist::None), &[2], true, LIMIT).unwrap();
    rejects(
        check::monoidal_axioms(&twisted(Twist::Associator), &[2], LIMIT),
        "naturality of α",
    );
    // The braiding twist leaves the monoidal structure as it is.
    check::monoidal_axioms(&twisted(Twist::Braiding), &[2], LIMIT).unwrap();
    rejects(
        check::braided_axioms(&twisted(Twist::Braiding), &[2], false, LIMIT),
        "naturality of σ",
    );
}

// ---------------------------------------------------------------------
// Closed structures: the cartesian closed structure of finite sets with a
// wrong evaluation or transposes.

#[derive(Clone, Copy, PartialEq)]
enum ClosedFake {
    Genuine,
    /// `ev` followed by the reversal of `b`, the transposes those of the
    /// genuine `ev`: the two adjunction maps are inverse bijections, but
    /// not the ones `ev` induces.
    Evaluation,
    /// `internal_hom_to_tensor_product_adjunction` followed by the
    /// reversal of `b`.
    Uncurry,
    /// The transpose followed by the reversal of `[a, b]`.
    Transpose,
}

struct FakeClosed {
    base: CartesianMonoidal<FinSets>,
    fake: ClosedFake,
}
delegate!(FakeClosed, usize, FinMap);

fn reversal(n: usize) -> FinMap {
    map(n, n, (0..n as u32).rev().collect())
}

impl MonoidalCategory for FakeClosed {
    fn tensor_unit(&self) -> Result<usize> {
        self.base.tensor_unit()
    }
    fn tensor_product_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.base.tensor_product_on_objects(a, b)
    }
    fn tensor_product_on_morphisms(&self, f: &FinMap, g: &FinMap) -> Result<FinMap> {
        self.base.tensor_product_on_morphisms(f, g)
    }
    fn associator_left_to_right(&self, a: &usize, b: &usize, c: &usize) -> Result<FinMap> {
        self.base.associator_left_to_right(a, b, c)
    }
    fn associator_right_to_left(&self, a: &usize, b: &usize, c: &usize) -> Result<FinMap> {
        self.base.associator_right_to_left(a, b, c)
    }
    fn left_unitor(&self, a: &usize) -> Result<FinMap> {
        self.base.left_unitor(a)
    }
    fn left_unitor_inverse(&self, a: &usize) -> Result<FinMap> {
        self.base.left_unitor_inverse(a)
    }
    fn right_unitor(&self, a: &usize) -> Result<FinMap> {
        self.base.right_unitor(a)
    }
    fn right_unitor_inverse(&self, a: &usize) -> Result<FinMap> {
        self.base.right_unitor_inverse(a)
    }
}

impl ClosedMonoidalCategory for FakeClosed {
    fn internal_hom_on_objects(&self, a: &usize, b: &usize) -> Result<usize> {
        self.base.internal_hom_on_objects(a, b)
    }
    fn closed_monoidal_evaluation(&self, a: &usize, b: &usize) -> Result<FinMap> {
        let ev = self.base.closed_monoidal_evaluation(a, b)?;
        match self.fake {
            ClosedFake::Evaluation => FinSets.pre_compose(&ev, &reversal(*b)),
            _ => Ok(ev),
        }
    }
    fn tensor_product_to_internal_hom_adjunction(
        &self,
        x: &usize,
        a: &usize,
        b: &usize,
        f: &FinMap,
    ) -> Result<FinMap> {
        let g = self
            .base
            .tensor_product_to_internal_hom_adjunction(x, a, b, f)?;
        match self.fake {
            ClosedFake::Transpose => FinSets.pre_compose(&g, &reversal(g.range())),
            _ => Ok(g),
        }
    }
    fn internal_hom_to_tensor_product_adjunction(
        &self,
        a: &usize,
        b: &usize,
        g: &FinMap,
    ) -> Result<FinMap> {
        let f = self
            .base
            .internal_hom_to_tensor_product_adjunction(a, b, g)?;
        match self.fake {
            ClosedFake::Uncurry => FinSets.pre_compose(&f, &reversal(*b)),
            _ => Ok(f),
        }
    }
}

#[test]
fn fake_closed_structures() {
    let check = |fake| {
        let closed = FakeClosed {
            base: CartesianMonoidal(FinSets),
            fake,
        };
        check::closed_monoidal_axioms(&closed, &[0, 1, 2], LIMIT)
    };
    check(ClosedFake::Genuine).unwrap();
    rejects(check(ClosedFake::Evaluation), "(λf ⊗ id) ; ev ≠ f");
    rejects(check(ClosedFake::Transpose), "(λf ⊗ id) ; ev ≠ f");
    rejects(
        check(ClosedFake::Uncurry),
        "internal_hom_to_tensor_product_adjunction(g) ≠ (g ⊗ id) ; ev",
    );
}

// ---------------------------------------------------------------------
// Subobject classifiers of finite sets, broken.

#[derive(Clone, Copy, PartialEq)]
enum OmegaFake {
    Genuine,
    /// `true = 0`, `χ_m` the indicator of the complement, the subobject of
    /// `χ` the elements sent to `0`: another subobject classifier.
    TrueIsZero,
    /// `true: 1 → 3`.
    TrueElsewhere,
    /// `Ω = 3`, `true = 1`, `χ_m` the indicator into `3`: the morphisms
    /// with the value `2` are not the classifying morphisms of their
    /// subobjects.
    ThreeValues,
    /// The subobject of `χ` is the complement of its pullback.
    Complement,
    /// `χ_m` is the indicator of the complement.
    WrongClassifying,
}

struct FakeOmega {
    base: FinSets,
    fake: OmegaFake,
}
delegate!(FakeOmega, usize, FinMap);

impl HasTerminalObject for FakeOmega {
    fn terminal_object(&self) -> Result<usize> {
        Ok(1)
    }
    fn universal_morphism_into_terminal_object(&self, t: &usize, a: &usize) -> Result<FinMap> {
        FinSets.universal_morphism_into_terminal_object(t, a)
    }
}

/// The elements of `0..chi.source()` sent to `value`, included.
fn preimage(chi: &FinMap, value: u32) -> FinMap {
    let kept: Vec<u32> = (0..chi.source() as u32)
        .filter(|&x| chi.apply(x) == value)
        .collect();
    map(kept.len(), chi.source(), kept)
}

impl HasSubobjectClassifier for FakeOmega {
    fn subobject_classifier(&self) -> Result<usize> {
        Ok(if self.fake == OmegaFake::ThreeValues {
            3
        } else {
            2
        })
    }
    fn truth_morphism(&self) -> Result<FinMap> {
        match self.fake {
            OmegaFake::TrueIsZero => FinMap::new(1, 2, vec![0]),
            OmegaFake::TrueElsewhere => FinMap::new(1, 3, vec![1]),
            OmegaFake::ThreeValues => FinMap::new(1, 3, vec![1]),
            _ => FinSets.truth_morphism(),
        }
    }
    fn classifying_morphism(&self, m: &FinMap) -> Result<FinMap> {
        let chi = FinSets.classifying_morphism(m)?;
        let flipped = || {
            map(
                chi.source(),
                2,
                chi.images().iter().map(|&v| 1 - v).collect(),
            )
        };
        Ok(match self.fake {
            OmegaFake::TrueIsZero | OmegaFake::WrongClassifying => flipped(),
            OmegaFake::ThreeValues => map(chi.source(), 3, chi.images().to_vec()),
            _ => chi,
        })
    }
    fn subobject(&self, chi: &FinMap) -> Result<FinMap> {
        Ok(match self.fake {
            OmegaFake::TrueIsZero | OmegaFake::Complement => preimage(chi, 0),
            OmegaFake::ThreeValues => preimage(chi, 1),
            _ => FinSets.subobject(chi)?,
        })
    }
}

#[test]
fn fake_subobject_classifiers() {
    let check = |fake| {
        let omega = FakeOmega {
            base: FinSets,
            fake,
        };
        check::subobject_classifier(&omega, &[0, 1, 2, 3], &[0, 1, 2], LIMIT)
    };
    check(OmegaFake::Genuine).unwrap();
    check(OmegaFake::TrueIsZero).unwrap();
    rejects(
        check(OmegaFake::TrueElsewhere),
        "true is not a well-defined morphism 1 → Ω",
    );
    rejects(
        check(OmegaFake::ThreeValues),
        "the subobject of χ is not classified by χ",
    );
    rejects(
        check(OmegaFake::Complement),
        "the subobject of χ is not the pullback of true along χ",
    );
    rejects(
        check(OmegaFake::WrongClassifying),
        "the subobject of χ is not classified by χ",
    );
}

// Two classifying morphisms for one monomorphism. In finite sets each set
// twice, tagged `0` and `1` (isomorphic copies, all maps between them), with
// `Ω = (3, 0)` and `true` the point `1`: the empty subobject of `(1, t)` is
// the pullback of `true` along both `[0]` and `[2]`, told apart by the tag of
// the empty set that `subobject` returns. Each `χ` classifies its own
// subobject again and every monomorphism is a pullback along its `χ_m`, so
// only the uniqueness of `χ` fails.

type Tagged = (usize, u8);

#[derive(Clone, Debug, PartialEq)]
struct TaggedMap {
    source: Tagged,
    range: Tagged,
    images: Vec<u32>,
}

struct TaggedSets;

impl Category for TaggedSets {
    type Object = Tagged;
    type Morphism = TaggedMap;
    fn source(&self, f: &TaggedMap) -> Tagged {
        f.source
    }
    fn range(&self, f: &TaggedMap) -> Tagged {
        f.range
    }
    fn identity_morphism(&self, a: &Tagged) -> TaggedMap {
        TaggedMap {
            source: *a,
            range: *a,
            images: (0..a.0 as u32).collect(),
        }
    }
    fn pre_compose(&self, f: &TaggedMap, g: &TaggedMap) -> Result<TaggedMap> {
        if f.range != g.source {
            return Err(Error::NotComposable);
        }
        Ok(TaggedMap {
            source: f.source,
            range: g.range,
            images: f.images.iter().map(|&x| g.images[x as usize]).collect(),
        })
    }
    fn is_equal_for_morphisms(&self, f: &TaggedMap, g: &TaggedMap) -> bool {
        f == g
    }
    fn is_well_defined_object(&self, a: &Tagged) -> bool {
        a.1 < 2
    }
    fn is_well_defined_morphism(&self, f: &TaggedMap) -> bool {
        f.images.len() == f.source.0 && f.images.iter().all(|&y| (y as usize) < f.range.0)
    }
}

impl FiniteHomSets for TaggedSets {
    fn morphisms(&self, a: &Tagged, b: &Tagged, limit: usize) -> Result<Vec<TaggedMap>> {
        Ok(FinSets
            .morphisms(&a.0, &b.0, limit)?
            .into_iter()
            .map(|f| TaggedMap {
                source: *a,
                range: *b,
                images: f.images().to_vec(),
            })
            .collect())
    }
}

impl HasTerminalObject for TaggedSets {
    fn terminal_object(&self) -> Result<Tagged> {
        Ok((1, 0))
    }
    fn universal_morphism_into_terminal_object(&self, t: &Tagged, a: &Tagged) -> Result<TaggedMap> {
        Ok(TaggedMap {
            source: *a,
            range: *t,
            images: vec![0; a.0],
        })
    }
}

impl HasSubobjectClassifier for TaggedSets {
    fn subobject_classifier(&self) -> Result<Tagged> {
        Ok((3, 0))
    }
    fn truth_morphism(&self) -> Result<TaggedMap> {
        Ok(TaggedMap {
            source: (1, 0),
            range: (3, 0),
            images: vec![1],
        })
    }
    /// The indicator of the image; for an empty source, `2` everywhere if
    /// it is tagged `1`.
    fn classifying_morphism(&self, m: &TaggedMap) -> Result<TaggedMap> {
        let elsewhere = if m.source == (0, 1) { 2 } else { 0 };
        let mut images = vec![elsewhere; m.range.0];
        for &y in &m.images {
            images[y as usize] = 1;
        }
        Ok(TaggedMap {
            source: m.range,
            range: (3, 0),
            images,
        })
    }
    /// The elements sent to `1`, from an empty set tagged `1` if `χ` takes
    /// the value `2` and no element is sent to `1`.
    fn subobject(&self, chi: &TaggedMap) -> Result<TaggedMap> {
        let kept: Vec<u32> = (0..chi.source.0 as u32)
            .filter(|&x| chi.images[x as usize] == 1)
            .collect();
        let tag = u8::from(kept.is_empty() && chi.images.contains(&2));
        Ok(TaggedMap {
            source: (kept.len(), tag),
            range: chi.source,
            images: kept,
        })
    }
}

#[test]
fn two_classifying_morphisms_for_one_monomorphism() {
    let objects = [(0, 0), (0, 1), (1, 0)];
    rejects(
        check::subobject_classifier(&TaggedSets, &objects, &objects, LIMIT),
        "two classifying morphisms have isomorphic subobjects",
    );
}

// ---------------------------------------------------------------------
// The lattice of subobjects of finite sets, each operation broken at one
// argument (or everywhere, for `⊤` and `⊥`).

#[derive(Clone, Copy, PartialEq)]
enum LatticeFake {
    Genuine,
    TopTooSmall,
    BottomTooLarge,
    MeetTooLarge,
    MeetTooSmall,
    JoinTooSmall,
    JoinTooLarge,
    Implication,
    Negation,
    Containment,
    Elsewhere,
}

struct FakeLattice {
    base: FinSets,
    fake: LatticeFake,
    /// The argument where the operation is broken.
    at: (FinMap, FinMap),
}
delegate!(FakeLattice, usize, FinMap);

impl FakeLattice {
    fn broken(&self, fake: LatticeFake, m: &FinMap, n: &FinMap) -> bool {
        self.fake == fake && (m, n) == (&self.at.0, &self.at.1)
    }
}

impl HasSubobjectLattice for FakeLattice {
    fn top_subobject(&self, a: &usize) -> Result<FinMap> {
        match self.fake {
            LatticeFake::TopTooSmall => FinSets.bottom_subobject(a),
            _ => FinSets.top_subobject(a),
        }
    }
    fn bottom_subobject(&self, a: &usize) -> Result<FinMap> {
        match self.fake {
            LatticeFake::BottomTooLarge => FinSets.top_subobject(a),
            _ => FinSets.bottom_subobject(a),
        }
    }
    fn intersection_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        if self.broken(LatticeFake::MeetTooLarge, m, n) {
            return FinSets.union_subobject(m, n);
        }
        if self.broken(LatticeFake::MeetTooSmall, m, n) {
            return FinSets.bottom_subobject(&m.range());
        }
        if self.broken(LatticeFake::Elsewhere, m, n) {
            return FinMap::new(0, m.range() + 1, Vec::new());
        }
        FinSets.intersection_subobject(m, n)
    }
    fn union_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        if self.broken(LatticeFake::JoinTooSmall, m, n) {
            return FinSets.intersection_subobject(m, n);
        }
        if self.broken(LatticeFake::JoinTooLarge, m, n) {
            return FinSets.top_subobject(&m.range());
        }
        FinSets.union_subobject(m, n)
    }
    fn implication_subobject(&self, m: &FinMap, n: &FinMap) -> Result<FinMap> {
        if self.broken(LatticeFake::Implication, m, n) {
            return Ok(n.clone());
        }
        FinSets.implication_subobject(m, n)
    }
    fn pseudo_complement_subobject(&self, m: &FinMap) -> Result<FinMap> {
        if self.broken(LatticeFake::Negation, m, &self.at.1) {
            return FinSets.bottom_subobject(&m.range());
        }
        FinSets.pseudo_complement_subobject(m)
    }
    fn is_subobject_contained(&self, m: &FinMap, n: &FinMap) -> Result<bool> {
        let genuine = FinSets.is_subobject_contained(m, n)?;
        Ok(genuine != self.broken(LatticeFake::Containment, m, n))
    }
}

#[test]
fn fake_lattices() {
    // The subsets of `{0, 1}`.
    let (empty, zero, one, both) = (
        map(0, 2, vec![]),
        map(1, 2, vec![0]),
        map(1, 2, vec![1]),
        map(2, 2, vec![0, 1]),
    );
    let all = [empty.clone(), zero.clone(), one.clone(), both.clone()];
    let check = |fake, at: (&FinMap, &FinMap), list: &[FinMap]| {
        let lattice = FakeLattice {
            base: FinSets,
            fake,
            at: (at.0.clone(), at.1.clone()),
        };
        check::subobject_lattice(&lattice, list, LIMIT)
    };
    check(LatticeFake::Genuine, (&zero, &one), &all).unwrap();
    let bounds = "⊥ ≤ k ≤ ⊤ fails";
    rejects(
        check(
            LatticeFake::TopTooSmall,
            (&zero, &one),
            std::slice::from_ref(&zero),
        ),
        bounds,
    );
    rejects(
        check(
            LatticeFake::BottomTooLarge,
            (&zero, &one),
            std::slice::from_ref(&zero),
        ),
        bounds,
    );
    let order = "m ∧ n ≤ m, n ≤ m ∨ n fails";
    let pair = [zero.clone(), one.clone()];
    rejects(
        check(LatticeFake::MeetTooLarge, (&zero, &one), &pair),
        order,
    );
    rejects(
        check(LatticeFake::JoinTooSmall, (&zero, &one), &pair),
        order,
    );
    rejects(
        check(
            LatticeFake::MeetTooSmall,
            (&both, &both),
            std::slice::from_ref(&both),
        ),
        "m ∧ n is not the greatest lower bound",
    );
    rejects(
        check(
            LatticeFake::JoinTooLarge,
            (&zero, &zero),
            std::slice::from_ref(&zero),
        ),
        "m ∨ n is not the least upper bound",
    );
    rejects(
        check(
            LatticeFake::Implication,
            (&zero, &zero),
            &[zero.clone(), both.clone()],
        ),
        "k ≤ (m ⇒ n) iff k ∧ m ≤ n fails",
    );
    rejects(
        check(LatticeFake::Negation, (&zero, &one), &pair),
        "k ≤ ¬m iff k ∧ m ≤ ⊥ fails",
    );
    rejects(
        check(
            LatticeFake::Containment,
            (&zero, &zero),
            std::slice::from_ref(&zero),
        ),
        "is_subobject_contained disagrees with factoring through",
    );
    rejects(
        check(LatticeFake::Elsewhere, (&zero, &one), &pair),
        "an operation gives no well-defined morphism into the object",
    );
    // Subobjects of different objects.
    assert_eq!(
        check(
            LatticeFake::Genuine,
            (&zero, &one),
            &[zero.clone(), map(1, 3, vec![0])]
        ),
        Err(Error::NotADiagram)
    );
}

// ---------------------------------------------------------------------
// Limits and colimits of diagrams of finite sets, broken.

#[derive(Clone, Copy, Debug, PartialEq)]
enum LimitFake {
    Genuine,
    /// The product of the objects (the colimit: the coproduct), ignoring
    /// the edges.
    NotACone,
    /// The first two legs exchanged.
    WrongEnds,
    /// Two copies of the vertex, the legs through the fold.
    TooLarge,
    /// The empty set (the colimit: the point).
    TooSmall,
    /// The universal morphism followed (preceded) by the reversal of the
    /// vertex.
    WrongUniversal,
    /// A universal morphism for every family, cone or not.
    AcceptsAnything,
    /// No universal morphism for any family.
    RefusesEverything,
}

#[derive(Clone)]
struct FakeLimits {
    base: FinSets,
    fake: LimitFake,
}
delegate!(FakeLimits, usize, FinMap);

impl HasDirectProducts for FakeLimits {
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
impl HasEqualizers for FakeLimits {
    fn equalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        FinSets.equalizer(morphisms)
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
impl HasCoproducts for FakeLimits {
    fn coproduct(&self, cofactors: &[usize]) -> Result<ConeOf<Self>> {
        FinSets.coproduct(cofactors)
    }
    fn universal_morphism_from_coproduct(
        &self,
        coproduct: &ConeOf<Self>,
        test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        FinSets.universal_morphism_from_coproduct(coproduct, test, tau)
    }
}
impl HasCoequalizers for FakeLimits {
    fn coequalizer(&self, morphisms: &[FinMap]) -> Result<ConeOf<Self>> {
        FinSets.coequalizer(morphisms)
    }
    fn universal_morphism_from_coequalizer(
        &self,
        morphisms: &[FinMap],
        coequalizer: &ConeOf<Self>,
        tau: &FinMap,
    ) -> Result<FinMap> {
        FinSets.universal_morphism_from_coequalizer(morphisms, coequalizer, tau)
    }
}

/// The cone broken as `fake` says, from the genuine one (`limit` on the
/// limit side).
fn broken_cone(fake: LimitFake, genuine: ConeOf<FinSets>, limit: bool) -> Result<ConeOf<FinSets>> {
    let n = genuine.vertex;
    Ok(match fake {
        LimitFake::WrongEnds => {
            let mut legs = genuine.legs;
            legs.swap(0, 1);
            Cone { vertex: n, legs }
        }
        LimitFake::TooLarge => {
            let legs = genuine
                .legs
                .iter()
                .map(|leg| {
                    if limit {
                        let fold = map(2 * n, n, (0..2 * n as u32).map(|x| x % n as u32).collect());
                        FinSets.pre_compose(&fold, leg)
                    } else {
                        FinSets.pre_compose(leg, &map(n, 2 * n, (0..n as u32).collect()))
                    }
                })
                .collect::<Result<_>>()?;
            Cone {
                vertex: 2 * n,
                legs,
            }
        }
        LimitFake::TooSmall => {
            let vertex = usize::from(!limit);
            let legs = genuine
                .legs
                .iter()
                .map(|leg| {
                    if limit {
                        map(0, leg.range(), Vec::new())
                    } else {
                        map(leg.source(), 1, vec![0; leg.source()])
                    }
                })
                .collect();
            Cone { vertex, legs }
        }
        _ => genuine,
    })
}

impl HasFiniteLimits for FakeLimits {
    fn limit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        if self.fake == LimitFake::NotACone {
            return FinSets.direct_product(diagram.objects());
        }
        broken_cone(self.fake, FinSets.limit(diagram)?, true)
    }
    fn universal_morphism_into_limit(
        &self,
        diagram: &DiagramOf<Self>,
        limit: &ConeOf<Self>,
        test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        match self.fake {
            LimitFake::RefusesEverything => Err(Error::NotACone),
            LimitFake::AcceptsAnything if !diagram.is_cone(&FinSets, tau) => {
                FinMap::new(*test, limit.vertex, vec![0; *test])
            }
            LimitFake::WrongUniversal => {
                let u = FinSets.universal_morphism_into_limit(diagram, limit, test, tau)?;
                FinSets.pre_compose(&u, &reversal(limit.vertex))
            }
            // The genuine universal morphism, into the broken vertex.
            _ => {
                let genuine = FinSets.limit(diagram)?;
                let u = FinSets.universal_morphism_into_limit(diagram, &genuine, test, tau)?;
                let n = genuine.vertex;
                match self.fake {
                    LimitFake::TooLarge => {
                        FinSets.pre_compose(&u, &map(n, 2 * n, (0..n as u32).collect()))
                    }
                    LimitFake::TooSmall if *test == 0 => FinMap::new(0, 0, Vec::new()),
                    LimitFake::TooSmall => Err(Error::NotACone),
                    _ => Ok(u),
                }
            }
        }
    }
}

impl HasFiniteColimits for FakeLimits {
    fn colimit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        if self.fake == LimitFake::NotACone {
            return FinSets.coproduct(diagram.objects());
        }
        broken_cone(self.fake, FinSets.colimit(diagram)?, false)
    }
    fn universal_morphism_from_colimit(
        &self,
        diagram: &DiagramOf<Self>,
        colimit: &ConeOf<Self>,
        test: &usize,
        tau: &[FinMap],
    ) -> Result<FinMap> {
        match self.fake {
            LimitFake::RefusesEverything => Err(Error::NotACone),
            LimitFake::AcceptsAnything if !diagram.is_cocone(&FinSets, tau) => {
                FinMap::new(colimit.vertex, *test, vec![0; colimit.vertex])
            }
            LimitFake::WrongUniversal => {
                let u = FinSets.universal_morphism_from_colimit(diagram, colimit, test, tau)?;
                FinSets.pre_compose(&reversal(colimit.vertex), &u)
            }
            // The genuine universal morphism, from the broken vertex.
            _ => {
                let genuine = FinSets.colimit(diagram)?;
                let u = FinSets.universal_morphism_from_colimit(diagram, &genuine, test, tau)?;
                let n = genuine.vertex;
                match self.fake {
                    LimitFake::TooLarge => FinSets.pre_compose(
                        &map(2 * n, n, (0..2 * n as u32).map(|x| x % n as u32).collect()),
                        &u,
                    ),
                    // The point: the common value of a constant cocone.
                    LimitFake::TooSmall => {
                        let value = tau
                            .iter()
                            .find_map(|t| t.images().first().copied())
                            .ok_or(Error::NotACone)?;
                        FinMap::new(1, *test, vec![value])
                    }
                    _ => Ok(u),
                }
            }
        }
    }
}

#[test]
fn fake_limits_of_diagrams() {
    let fake = |fake| FakeLimits {
        base: FinSets,
        fake,
    };
    // Two parallel maps `3 → 2` agreeing on `{0, 2}` (the limit has two
    // elements) and two maps `2 → 3` whose colimit has two classes.
    let limits = Diagram::new(
        &FinSets,
        vec![3, 2],
        vec![
            (0, map(3, 2, vec![0, 0, 1]), 1),
            (0, map(3, 2, vec![0, 1, 1]), 1),
        ],
    )
    .unwrap();
    let colimits = Diagram::new(
        &FinSets,
        vec![2, 3],
        vec![(0, map(2, 3, vec![0, 1]), 1), (0, map(2, 3, vec![0, 2]), 1)],
    )
    .unwrap();
    assert_eq!(FinSets.limit(&limits).unwrap().vertex, 2);
    assert_eq!(FinSets.colimit(&colimits).unwrap().vertex, 2);
    let tests = [0, 1, 2];
    let limit = |f| check::limit_of_diagram(&fake(f), &limits, &tests, LIMIT);
    let colimit = |f| check::colimit_of_diagram(&fake(f), &colimits, &tests, LIMIT);
    for (f, law) in [
        (LimitFake::NotACone, "the legs do not form a cone"),
        (
            LimitFake::WrongEnds,
            "the legs do not go from the vertex to the objects of the diagram",
        ),
        (
            LimitFake::TooLarge,
            "uniqueness: two morphisms from a test object to the vertex give the same cone",
        ),
        (
            LimitFake::TooSmall,
            "existence: a test object has more cones than morphisms to the vertex",
        ),
        (
            LimitFake::WrongUniversal,
            "the universal morphism u of a cone τ has u ; legs ≠ τ",
        ),
        (
            LimitFake::AcceptsAnything,
            "a family that is not a cone has a universal morphism",
        ),
        (
            LimitFake::RefusesEverything,
            "the universal morphism of a cone is an error",
        ),
    ] {
        rejects(limit(f), law);
        rejects(colimit(f), law);
    }
    limit(LimitFake::Genuine).unwrap();
    colimit(LimitFake::Genuine).unwrap();
}

/// The genuine structures the fakes are made from, through the checks
/// (also with `IsomorphismTests` at hand, which the twists use).
#[test]
fn genuine_structures_pass() {
    let cartesian = CartesianMonoidal(FinSets);
    check::monoidal_axioms(&cartesian, &[0, 1, 2], LIMIT).unwrap();
    check::braided_axioms(&cartesian, &[0, 1, 2], true, LIMIT).unwrap();
    check::closed_monoidal_axioms(&cartesian, &[0, 1, 2], LIMIT).unwrap();
    check::homomorphism_structure(&FinSets, &[0, 1, 2], LIMIT).unwrap();
    assert!(FinSets.is_isomorphism(&exchange_first(4)).unwrap());
}
