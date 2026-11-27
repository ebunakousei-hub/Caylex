//! The encoding of a C-set as a vertex- and arc-coloured digraph
//! (category/docs/architecture.md §2.1).
//!
//! - Vertices are the elements of all objects, numbered object by object
//!   (`ValidatedCSet::global`).
//! - The colour of a vertex is the rank of its [`ColorKey`] (its object and
//!   its attribute values) among the keys that occur.
//! - For each generating morphism `f` and element `x` of `dom(f)` there is
//!   one arc `x -> X(f)(x)` of colour `f`.
//!
//! **Correctness.** Let `φ` be a bijection of elements. It preserves the
//! vertex colours iff it maps each `X(c)` onto `Y(c)` and preserves every
//! attribute (equal ranks under equal palettes mean equal keys). Every
//! element has exactly one outgoing arc of colour `f` for each `f` leaving
//! its object, so `φ` maps the arcs onto the arcs iff
//! `φ(X(f)(x)) = Y(f)(φ(x))` for all `f` and `x`. Hence the colour- and
//! arc-preserving bijections are exactly the C-set isomorphisms. Equations
//! need no encoding: they hold in both C-sets, and isomorphisms preserve
//! them. Colours are ranks of values, never of labels, so the encoding of a
//! relabelled C-set is the relabelled encoding.
use crate::cset::ValidatedCSet;
use crate::error::Result;
use crate::schema::ObjId;
use crate::value::AttrValue;
use caylex_graph::ColoredDigraph;

/// What a vertex colour stands for: the object and the attribute values of
/// the element (attributes of the object in declaration order).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ColorKey {
    pub object: ObjId,
    pub values: Vec<AttrValue>,
}

/// A C-set as a coloured digraph, with the meaning of its vertex colours.
pub(crate) struct Encoding {
    pub(crate) digraph: ColoredDigraph,
    /// `palette[k]` is the key of vertex colour `k`, in increasing order.
    pub(crate) palette: Vec<ColorKey>,
}

pub(crate) fn encode(cset: &ValidatedCSet) -> Result<Encoding> {
    let schema = cset.schema();
    let mut keys = Vec::with_capacity(cset.total_size());
    for c in schema.objects() {
        let attributes: Vec<_> = schema.attributes_of(c).collect();
        for x in 0..cset.size(c) {
            keys.push(ColorKey {
                object: c,
                values: attributes
                    .iter()
                    .map(|&a| cset.attribute(a)[x].clone())
                    .collect(),
            });
        }
    }
    let mut palette = keys.clone();
    palette.sort_unstable();
    palette.dedup();
    let colors = keys
        .iter()
        .map(|key| palette.binary_search(key).expect("a key of the palette") as u32)
        .collect();
    let mut arcs = Vec::new();
    for f in schema.morphisms() {
        let (dom, cod) = (schema.dom(f), schema.cod(f));
        for (x, &y) in cset.map(f).iter().enumerate() {
            arcs.push((cset.global(dom, x as u32), cset.global(cod, y), f.0));
        }
    }
    Ok(Encoding {
        digraph: ColoredDigraph::new(colors, &arcs)?,
        palette,
    })
}
