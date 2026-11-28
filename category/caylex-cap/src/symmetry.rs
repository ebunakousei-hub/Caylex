//! The automorphism groups of `C`-sets and the orbit keys of natural maps,
//! for the symmetry reduction of [`crate::homsearch`] (its module
//! documentation states the reduction and its proofs).
//!
//! **`C`-sets as `caylex_cset` values.** A `C`-set `X` over a finite
//! category `C` is read as a `C`-set over the free schema with one object
//! per object of `C` and one morphism per generator of `C` (in the order of
//! [`caylex_fincat::ValidatedFinCat::generating_set`]), with the maps of
//! `X` at the generators, and no equation (the data are those of `X`, so
//! they satisfy every equation of `C` anyway). The isomorphisms of
//! `caylex_cset` are the bijections of each object that commute with every
//! morphism of the schema and keep every attribute (its `encode` module). A
//! bijection of the elements that commutes with the generators commutes
//! with every morphism of `C` (each is an identity or a composite of
//! generators), so the automorphisms of the two are the same;
//! `caylex_cset` numbers the elements object by object, as
//! [`crate::homsearch`] numbers its variables (the brute-force checks of
//! `tests/review_search.rs` compare the groups on schemas with composites,
//! loops, idempotents and many objects).
//!
//! **Orbit keys.** For natural maps `h, h': X ⇒ Y`, put `Z_h` the `C`-set
//! over the schema with objects `X_c` and `Y_c` for each object `c`, the
//! generators of `C` on both copies, and a morphism `h_c: X_c → Y_c` for
//! each `c`, with the data of `X`, `Y` and `h`. An isomorphism `Z_h → Z_h'`
//! is a pair of bijections `α` on `X` and `β` on `Y` commuting with the
//! generators (so automorphisms of `X` and `Y`) with `h_c ; β_c = α_c ;
//! h'_c`, that is `h' = α⁻¹ ; h ; β` (diagrammatic order): `Z_h ≅ Z_h'`
//! if and only if `h` and `h'` lie in one orbit of `Aut(X) × Aut(Y)`
//! acting by `(α, β) · h = α⁻¹ ; h ; β`. To restrict the group to a
//! subgroup that fixes some elements pointwise, each object of `Z_h` gets an
//! integer attribute: `i + 1` on an element `i` that must be fixed, `0`
//! elsewhere. An isomorphism preserves the attributes, so it fixes the
//! marked elements, and conversely a pair of automorphisms fixing them
//! preserves the attributes. The canonical form of `caylex_cset` is a
//! complete invariant of isomorphism (with attributes), so it is a complete
//! invariant of the orbits.
use crate::copresheaves::CSet;
use crate::error::{Error, Result};
use caylex_bsgs::PermutationGroup;
use caylex_cset::{
    AttrType, AttrValue, Budget, CSetData, CanonicalForm, ObjId, Schema, ValidatedCSet,
};
use caylex_fincat::ValidatedFinCat;
use std::sync::Arc;

fn cset_error(e: caylex_cset::Error) -> Error {
    Error::from(caylex_fincat::Error::from(e))
}

/// The free schema of the generators of `category` (see the module
/// documentation).
fn generator_schema(category: &ValidatedFinCat) -> Result<Arc<Schema>> {
    let mut b = Schema::builder();
    let objects: Vec<ObjId> = (0..category.object_count())
        .map(|c| b.object(format!("c{c}")))
        .collect();
    for (i, &s) in category.generating_set().iter().enumerate() {
        b.morphism(
            format!("s{i}"),
            objects[category.dom(s) as usize],
            objects[category.cod(s) as usize],
        );
    }
    Ok(Arc::new(b.build().map_err(cset_error)?))
}

/// `Aut(X)` as a permutation group on the elements of `x`, numbered object
/// by object (see the module documentation).
pub(crate) fn automorphisms(
    category: &ValidatedFinCat,
    x: &CSet,
    budget: &Budget,
) -> Result<PermutationGroup> {
    let schema = generator_schema(category)?;
    let data = CSetData {
        sizes: x.sizes().to_vec(),
        maps: category
            .generating_set()
            .iter()
            .map(|&s| x.map(s).to_vec())
            .collect(),
        attributes: Vec::new(),
    };
    let cset = ValidatedCSet::new(schema, data).map_err(cset_error)?;
    let analysis = cset.analyze(budget).map_err(cset_error)?;
    Ok(analysis.automorphisms.group().clone())
}

/// The orbit keys of natural maps `X ⇒ Y` under the automorphisms of `X`
/// and `Y` that fix the marked elements (see the module documentation).
pub(crate) struct OrbitKeys {
    schema: Arc<Schema>,
    /// The data of `Z_h` except the maps `h_c` (the last `objects` maps).
    sizes: Vec<usize>,
    maps: Vec<Vec<u32>>,
    attributes: Vec<Vec<AttrValue>>,
    budget: Budget,
}

impl OrbitKeys {
    /// `fixed_x[c][i]`: element `i` of `X(c)` must be fixed (likewise
    /// `fixed_y`).
    pub(crate) fn new(
        category: &ValidatedFinCat,
        x: &CSet,
        y: &CSet,
        fixed_x: &[Vec<bool>],
        fixed_y: &[Vec<bool>],
        budget: &Budget,
    ) -> Result<Self> {
        let objects = category.object_count();
        let mut b = Schema::builder();
        let copies: Vec<ObjId> = (0..2 * objects)
            .map(|i| {
                let side = if i < objects { "X" } else { "Y" };
                b.object(format!("{side}{}", i % objects))
            })
            .collect();
        let generators = category.generating_set();
        for side in 0..2 {
            for (i, &s) in generators.iter().enumerate() {
                b.morphism(
                    format!("{}{i}", ["Xs", "Ys"][side]),
                    copies[side * objects + category.dom(s) as usize],
                    copies[side * objects + category.cod(s) as usize],
                );
            }
        }
        for c in 0..objects {
            b.morphism(format!("h{c}"), copies[c], copies[objects + c]);
        }
        for (i, &object) in copies.iter().enumerate() {
            b.attribute(format!("fixed{i}"), object, AttrType::Int);
        }
        let schema = Arc::new(b.build().map_err(cset_error)?);
        let mut sizes = x.sizes().to_vec();
        sizes.extend_from_slice(y.sizes());
        let mut maps: Vec<Vec<u32>> = generators.iter().map(|&s| x.map(s).to_vec()).collect();
        maps.extend(generators.iter().map(|&s| y.map(s).to_vec()));
        let marks = |fixed: &[bool]| -> Vec<AttrValue> {
            fixed
                .iter()
                .enumerate()
                .map(|(i, &f)| AttrValue::Int(if f { i as i64 + 1 } else { 0 }))
                .collect()
        };
        let attributes = fixed_x.iter().chain(fixed_y).map(|f| marks(f)).collect();
        Ok(Self {
            schema,
            sizes,
            maps,
            attributes,
            budget: *budget,
        })
    }

    /// The key of `h` (its components, as in [`crate::NaturalMap`]): equal
    /// keys if and only if the maps lie in one orbit.
    pub(crate) fn key(&self, h: &[Vec<u32>]) -> Result<CanonicalForm> {
        let mut maps = self.maps.clone();
        maps.extend(h.iter().cloned());
        let data = CSetData {
            sizes: self.sizes.clone(),
            maps,
            attributes: self.attributes.clone(),
        };
        let z = ValidatedCSet::new(Arc::clone(&self.schema), data).map_err(cset_error)?;
        Ok(z.analyze(&self.budget).map_err(cset_error)?.canonical_form)
    }
}
