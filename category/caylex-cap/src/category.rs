//! Categories given by their basic operations, and the opposite category.
use crate::error::{Error, Result};
use std::fmt::Debug;
use std::sync::Arc;

/// Whether two shared values are the same: the same allocation, or equal
/// (the pointer is compared first). Shared by the checks that a `C`-set,
/// a category or a complex belongs where it is used.
pub(crate) fn same<T: PartialEq + ?Sized>(a: &Arc<T>, b: &Arc<T>) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// A computable category, given by its basic operations (CAP's
/// `IdentityMorphism`, `PreCompose`, `Source`, `Range`,
/// `IsEqualForMorphisms`, `IsWellDefinedForObjects/Morphisms`).
///
/// Composition is written in diagrammatic order: `pre_compose(f, g)` is
/// `f ; g`, first `f` and then `g` (the usual `g ∘ f`), defined when
/// `range(f) = source(g)`. Implementations must satisfy the category
/// axioms; the instances of this crate are tested against them. The
/// equality of morphisms is [`Category::is_equal_for_morphisms`], an
/// equivalence relation, and every operation (composition here, and the
/// operations of the capabilities, such as the addition of
/// [`crate::PreAdditive`]) takes equal morphisms to equal results: the
/// checks of [`crate::check`] compose listed representatives and rely on
/// it.
pub trait Category {
    type Object: Clone + PartialEq + Debug;
    type Morphism: Clone + Debug;
    fn source(&self, f: &Self::Morphism) -> Self::Object;
    fn range(&self, f: &Self::Morphism) -> Self::Object;
    fn identity_morphism(&self, a: &Self::Object) -> Self::Morphism;
    /// `f ; g` (CAP's `PreCompose(f, g)`); [`Error::NotComposable`] unless
    /// `range(f) = source(g)`.
    fn pre_compose(&self, f: &Self::Morphism, g: &Self::Morphism) -> Result<Self::Morphism>;
    /// Equality of parallel morphisms (`false` for non-parallel ones).
    fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool;
    fn is_well_defined_object(&self, a: &Self::Object) -> bool;
    fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool;

    /// `g ∘ f` (CAP's `PostCompose(g, f)`), that is `f ; g`.
    fn post_compose(&self, g: &Self::Morphism, f: &Self::Morphism) -> Result<Self::Morphism> {
        self.pre_compose(f, g)
    }
    /// `f_1 ; f_2 ; … ; f_n` for a non-empty list.
    fn pre_compose_list(&self, morphisms: &[Self::Morphism]) -> Result<Self::Morphism> {
        let (first, rest) = morphisms.split_first().ok_or(Error::WrongLength {
            what: "morphisms to compose",
            expected: 1,
            actual: 0,
        })?;
        rest.iter()
            .try_fold(first.clone(), |acc, g| self.pre_compose(&acc, g))
    }
    /// Whether `f` and `g` have the same source and the same range.
    fn is_parallel(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
        self.source(f) == self.source(g) && self.range(f) == self.range(g)
    }
    fn is_endomorphism(&self, f: &Self::Morphism) -> bool {
        self.source(f) == self.range(f)
    }
}

/// The opposite category `C^op`: the same objects and morphisms, with
/// source and range exchanged and composition reversed. Every limit of
/// `C^op` is a colimit of `C` and conversely, so each universal
/// construction of `C` gives its dual on `Opposite<C>` for free (see
/// [`crate::limits`]).
#[derive(Clone, Debug, PartialEq)]
pub struct Opposite<C>(pub C);

impl<C: Category> Category for Opposite<C> {
    type Object = C::Object;
    type Morphism = C::Morphism;
    fn source(&self, f: &Self::Morphism) -> Self::Object {
        self.0.range(f)
    }
    fn range(&self, f: &Self::Morphism) -> Self::Object {
        self.0.source(f)
    }
    fn identity_morphism(&self, a: &Self::Object) -> Self::Morphism {
        self.0.identity_morphism(a)
    }
    /// `f ; g` in `C^op` is `g ; f` in `C`.
    fn pre_compose(&self, f: &Self::Morphism, g: &Self::Morphism) -> Result<Self::Morphism> {
        self.0.pre_compose(g, f)
    }
    fn is_equal_for_morphisms(&self, f: &Self::Morphism, g: &Self::Morphism) -> bool {
        self.0.is_equal_for_morphisms(f, g)
    }
    fn is_well_defined_object(&self, a: &Self::Object) -> bool {
        self.0.is_well_defined_object(a)
    }
    fn is_well_defined_morphism(&self, f: &Self::Morphism) -> bool {
        self.0.is_well_defined_morphism(f)
    }
}

/// A category whose hom-sets can be listed (finite ones, up to a bound).
/// It lets universal properties be checked by definition
/// ([`crate::check`]) and limits of finite categories be found by search
/// ([`crate::search`]).
pub trait FiniteHomSets: Category {
    /// Every morphism `a → b`, each once, in an order that is the same at
    /// every call; [`Error::LimitExceeded`] if there are more than
    /// `limit`. Counting a hom-set by its listing, and finding a morphism's
    /// position in it (as [`crate::functor::instances::Representable`]
    /// does, wherever its search starts), rely on both.
    fn morphisms(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        limit: usize,
    ) -> Result<Vec<Self::Morphism>>;
}

impl<C: FiniteHomSets> FiniteHomSets for Opposite<C> {
    fn morphisms(
        &self,
        a: &Self::Object,
        b: &Self::Object,
        limit: usize,
    ) -> Result<Vec<Self::Morphism>> {
        self.0.morphisms(b, a, limit)
    }
}

/// A category with finitely many objects, listed.
pub trait FiniteObjects: Category {
    fn objects(&self) -> Vec<Self::Object>;
}

impl<C: FiniteObjects> FiniteObjects for Opposite<C> {
    fn objects(&self) -> Vec<Self::Object> {
        self.0.objects()
    }
}
