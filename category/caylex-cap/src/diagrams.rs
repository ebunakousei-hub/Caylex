//! Limits and colimits of arbitrary finite diagrams (CAP's `Limit`,
//! `ProjectionInFactorOfLimit`, `UniversalMorphismIntoLimit` and their
//! duals; Catlab's limits of free diagrams), derived from products and
//! equalizers (coproducts and coequalizers).
//!
//! A [`Diagram`] is a finite graph in a category: an object `D_v` per
//! vertex and a morphism `D_e: D_{s(e)} → D_{t(e)}` per edge. A cone over
//! it is a family `λ_v: L → D_v` with `λ_{s(e)} ; D_e = λ_{t(e)}` for every
//! edge; a cocone is a family `λ_v: D_v → L` with `D_e ; λ_{t(e)} =
//! λ_{s(e)}`. The graph need not be acyclic, and parallel edges, loops and
//! isolated vertices are allowed: products (no edges), equalizers (two
//! vertices, parallel edges), fiber products and wide pullbacks (a cospan)
//! are particular diagrams.
//!
//! **Derivation.** With `P = Π_v D_v` and `Q = Π_e D_{t(e)}`, the cones from
//! `T` are the morphisms `u: T → P` (by the product) with `u ; π_{t(e)} = u
//! ; π_{s(e)} ; D_e` for every edge, that is `u ; s = u ; d` for `s =
//! ⟨π_{t(e)}⟩_e` and `d = ⟨π_{s(e)} ; D_e⟩_e: P → Q` (by the product `Q`).
//! So they are the morphisms through the equalizer `ι: L → P` of `s` and
//! `d`, and `L` with legs `ι ; π_v` is the limit. Without edges, the limit
//! is the product itself. The universal morphism recovers `ι` from the legs
//! as `⟨λ_v⟩`, so it needs the limit cone only, not the products and the
//! equalizer it came from. It takes the cone the category's equalizer
//! takes as `ι`: for matrices any limit cone (the kernel lift solves for
//! the factorization), for finite sets and `C`-sets the one computed here
//! (their equalizers list their elements in increasing order, and so does
//! `⟨λ_v⟩` only for that cone), as for every universal morphism of this
//! crate (CAP's `…WithGiven…` operations). Colimits are the dual: the
//! coequalizer of `⟨ι_{s(e)}⟩` and `⟨D_e ; ι_{t(e)}⟩: ∐_e D_{s(e)} → ∐_v
//! D_v`.
//!
//! [`crate::FinSets`] computes its limits directly instead, as the tuples
//! of the product that satisfy the equations, in the same numbering (the
//! same cone, element for element, without `Q`; see its impl of
//! [`HasFiniteLimits`]).
use crate::category::{Category, Opposite};
use crate::error::{Error, Result};
use crate::limits::{
    Cone, ConeOf, HasCoequalizers, HasCoproducts, HasDirectProducts, HasEqualizers, Side,
    single_leg,
};

/// A finite diagram: objects, and morphisms `(s, D_e, t)` from `objects[s]`
/// to `objects[t]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Diagram<O, M> {
    objects: Vec<O>,
    morphisms: Vec<(usize, M, usize)>,
}

/// The diagram type of a category.
pub type DiagramOf<C> = Diagram<<C as Category>::Object, <C as Category>::Morphism>;

impl<O: Clone + PartialEq, M: Clone> Diagram<O, M> {
    /// [`Error::NotWellDefined`] for an object or a morphism that is not
    /// well defined in `c`, [`Error::OutOfRange`] for an edge with an end
    /// that is not a vertex, [`Error::NotADiagram`] for a morphism that
    /// does not go from the object of its source to that of its target.
    pub fn new<C>(c: &C, objects: Vec<O>, morphisms: Vec<(usize, M, usize)>) -> Result<Self>
    where
        C: Category<Object = O, Morphism = M> + ?Sized,
    {
        if !objects.iter().all(|a| c.is_well_defined_object(a)) {
            return Err(Error::NotWellDefined("object of a diagram"));
        }
        for (s, f, t) in &morphisms {
            for &end in [s, t] {
                if end >= objects.len() {
                    return Err(Error::OutOfRange {
                        what: "vertex of a diagram",
                        index: end,
                    });
                }
            }
            if !c.is_well_defined_morphism(f) {
                return Err(Error::NotWellDefined("morphism of a diagram"));
            }
            if c.source(f) != objects[*s] || c.range(f) != objects[*t] {
                return Err(Error::NotADiagram);
            }
        }
        Ok(Self { objects, morphisms })
    }
    pub fn objects(&self) -> &[O] {
        &self.objects
    }
    pub fn morphisms(&self) -> &[(usize, M, usize)] {
        &self.morphisms
    }
    /// The same diagram in the opposite category: each edge reversed.
    pub fn opposite(&self) -> Self {
        Self {
            objects: self.objects.clone(),
            morphisms: self
                .morphisms
                .iter()
                .map(|(s, f, t)| (*t, f.clone(), *s))
                .collect(),
        }
    }
    /// Whether `family` is a cone: one leg per object, out of one object,
    /// to the objects, with `λ_s ; D_e = λ_t` for every edge. The legs are
    /// taken to be well defined, as `source` and `range` take them (see
    /// [`crate::limits`]).
    pub fn is_cone<C>(&self, c: &C, family: &[M]) -> bool
    where
        C: Category<Object = O, Morphism = M> + ?Sized,
    {
        self.is_family(c, family, Side::Out)
            && self.morphisms.iter().all(|(s, f, t)| {
                c.pre_compose(&family[*s], f)
                    .is_ok_and(|g| c.is_equal_for_morphisms(&g, &family[*t]))
            })
    }
    /// Whether `family` is a cocone: one leg per object, into one object,
    /// from the objects, with `D_e ; λ_t = λ_s` for every edge (the legs
    /// taken to be well defined).
    pub fn is_cocone<C>(&self, c: &C, family: &[M]) -> bool
    where
        C: Category<Object = O, Morphism = M> + ?Sized,
    {
        self.is_family(c, family, Side::In)
            && self.morphisms.iter().all(|(s, f, t)| {
                c.pre_compose(f, &family[*t])
                    .is_ok_and(|g| c.is_equal_for_morphisms(&g, &family[*s]))
            })
    }
    /// Whether `family` has one leg per object, between one object (the
    /// vertex) and the objects, out of the vertex or into it.
    fn is_family<C>(&self, c: &C, family: &[M], side: Side) -> bool
    where
        C: Category<Object = O, Morphism = M> + ?Sized,
    {
        let ends = |l: &M| match side {
            Side::Out => (c.source(l), c.range(l)),
            Side::In => (c.range(l), c.source(l)),
        };
        family.len() == self.objects.len()
            && family.first().is_none_or(|first| {
                let vertex = ends(first).0;
                family.iter().zip(&self.objects).all(|(l, d)| {
                    let (from, to) = ends(l);
                    from == vertex && to == *d
                })
            })
    }
}

/// The pieces of the derived limit: the product `P` of the objects, the
/// product `Q` of the targets of the edges, and `s, d: P → Q`.
struct Pieces<O, M> {
    product: Cone<O, M>,
    pair: [M; 2],
}

fn pieces<C: HasDirectProducts + ?Sized>(
    c: &C,
    diagram: &DiagramOf<C>,
) -> Result<Pieces<C::Object, C::Morphism>> {
    let product = c.direct_product(&diagram.objects)?;
    leg_per_object(&product, diagram)?;
    let targets: Vec<C::Object> = diagram
        .morphisms
        .iter()
        .map(|(_, _, t)| diagram.objects[*t].clone())
        .collect();
    let edges = c.direct_product(&targets)?;
    let s = diagram
        .morphisms
        .iter()
        .map(|(_, _, t)| product.legs[*t].clone())
        .collect::<Vec<_>>();
    let d = diagram
        .morphisms
        .iter()
        .map(|(s, f, _)| c.pre_compose(&product.legs[*s], f))
        .collect::<Result<Vec<_>>>()?;
    let s = c.universal_morphism_into_direct_product(&edges, &product.vertex, &s)?;
    let d = c.universal_morphism_into_direct_product(&edges, &product.vertex, &d)?;
    Ok(Pieces {
        product,
        pair: [s, d],
    })
}

/// [`Error::WrongLength`] unless the (co)product of the objects of the
/// diagram, from the category, has a leg per object (so that indexing its
/// legs by the vertices cannot panic).
fn leg_per_object<O, M>(cone: &Cone<O, M>, diagram: &Diagram<O, M>) -> Result<()> {
    if cone.legs.len() == diagram.objects.len() {
        Ok(())
    } else {
        Err(Error::WrongLength {
            what: "legs of the (co)product of the objects",
            expected: diagram.objects.len(),
            actual: cone.legs.len(),
        })
    }
}

/// The pieces of the derived colimit: the coproduct of the objects, and the
/// two morphisms into it from the coproduct of the sources of the edges.
fn copieces<C: HasCoproducts + ?Sized>(
    c: &C,
    diagram: &DiagramOf<C>,
) -> Result<Pieces<C::Object, C::Morphism>> {
    let coproduct = c.coproduct(&diagram.objects)?;
    leg_per_object(&coproduct, diagram)?;
    let sources: Vec<C::Object> = diagram
        .morphisms
        .iter()
        .map(|(s, _, _)| diagram.objects[*s].clone())
        .collect();
    let edges = c.coproduct(&sources)?;
    let s = diagram
        .morphisms
        .iter()
        .map(|(s, _, _)| coproduct.legs[*s].clone())
        .collect::<Vec<_>>();
    let d = diagram
        .morphisms
        .iter()
        .map(|(_, f, t)| c.pre_compose(f, &coproduct.legs[*t]))
        .collect::<Result<Vec<_>>>()?;
    let s = c.universal_morphism_from_coproduct(&edges, &coproduct.vertex, &s)?;
    let d = c.universal_morphism_from_coproduct(&edges, &coproduct.vertex, &d)?;
    Ok(Pieces {
        product: coproduct,
        pair: [s, d],
    })
}

/// CAP's `Limit` and `UniversalMorphismIntoLimit` for finite diagrams. The
/// defaults derive them from products and equalizers (see the module
/// documentation); a category may compute them directly.
pub trait HasFiniteLimits: HasDirectProducts + HasEqualizers {
    /// The limit, as a cone with one leg per object of the diagram.
    fn limit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        if diagram.morphisms.is_empty() {
            return self.direct_product(&diagram.objects);
        }
        let pieces = pieces(self, diagram)?;
        let equalizer = self.equalizer(&pieces.pair)?;
        let iota = single_leg(&equalizer)?;
        let legs = pieces
            .product
            .legs
            .iter()
            .map(|p| self.pre_compose(iota, p))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: equalizer.vertex,
            legs,
        })
    }
    /// For a cone `tau` from `test`, the unique `u: test → L` with `u ; λ_v =
    /// tau_v` ([`Error::NotACone`] if `tau` is not a cone from `test`).
    /// `limit` is the cone [`HasFiniteLimits::limit`] computed (see the
    /// module documentation for the cones the default takes).
    fn universal_morphism_into_limit(
        &self,
        diagram: &DiagramOf<Self>,
        limit: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        if !diagram.is_cone(self, tau) || tau.first().is_some_and(|t| self.source(t) != *test) {
            return Err(Error::NotACone);
        }
        if diagram.morphisms.is_empty() {
            return self.universal_morphism_into_direct_product(limit, test, tau);
        }
        let pieces = pieces(self, diagram)?;
        let iota = self.universal_morphism_into_direct_product(
            &pieces.product,
            &limit.vertex,
            &limit.legs,
        )?;
        let equalizer = Cone {
            vertex: limit.vertex.clone(),
            legs: vec![iota],
        };
        let into_product =
            self.universal_morphism_into_direct_product(&pieces.product, test, tau)?;
        self.universal_morphism_into_equalizer(&pieces.pair, &equalizer, &into_product)
    }
}

/// CAP's `Colimit` and `UniversalMorphismFromColimit` for finite diagrams,
/// derived from coproducts and coequalizers.
pub trait HasFiniteColimits: HasCoproducts + HasCoequalizers {
    /// The colimit, as a cocone with one leg per object of the diagram.
    fn colimit(&self, diagram: &DiagramOf<Self>) -> Result<ConeOf<Self>> {
        if diagram.morphisms.is_empty() {
            return self.coproduct(&diagram.objects);
        }
        let pieces = copieces(self, diagram)?;
        let coequalizer = self.coequalizer(&pieces.pair)?;
        let q = single_leg(&coequalizer)?;
        let legs = pieces
            .product
            .legs
            .iter()
            .map(|i| self.pre_compose(i, q))
            .collect::<Result<Vec<_>>>()?;
        Ok(Cone {
            vertex: coequalizer.vertex,
            legs,
        })
    }
    /// For a cocone `tau` into `test`, the unique `u: C → test` with `λ_v ;
    /// u = tau_v` ([`Error::NotACone`] if `tau` is not a cocone into
    /// `test`). `colimit` is the cocone [`HasFiniteColimits::colimit`]
    /// computed.
    fn universal_morphism_from_colimit(
        &self,
        diagram: &DiagramOf<Self>,
        colimit: &ConeOf<Self>,
        test: &Self::Object,
        tau: &[Self::Morphism],
    ) -> Result<Self::Morphism> {
        if !diagram.is_cocone(self, tau) || tau.first().is_some_and(|t| self.range(t) != *test) {
            return Err(Error::NotACone);
        }
        if diagram.morphisms.is_empty() {
            return self.universal_morphism_from_coproduct(colimit, test, tau);
        }
        let pieces = copieces(self, diagram)?;
        let q = self.universal_morphism_from_coproduct(
            &pieces.product,
            &colimit.vertex,
            &colimit.legs,
        )?;
        let coequalizer = Cone {
            vertex: colimit.vertex.clone(),
            legs: vec![q],
        };
        let from_coproduct = self.universal_morphism_from_coproduct(&pieces.product, test, tau)?;
        self.universal_morphism_from_coequalizer(&pieces.pair, &coequalizer, &from_coproduct)
    }
}

impl<C: HasCoproducts + HasCoequalizers> HasFiniteLimits for Opposite<C> {}
impl<C: HasDirectProducts + HasEqualizers> HasFiniteColimits for Opposite<C> {}
// The limits of finite sets are computed directly, in `finsets.rs`.
impl HasFiniteColimits for crate::FinSets {}
impl HasFiniteLimits for crate::Copresheaves {}
impl HasFiniteColimits for crate::Copresheaves {}
impl HasFiniteLimits for crate::MatrixCategory {}
impl HasFiniteColimits for crate::MatrixCategory {}
