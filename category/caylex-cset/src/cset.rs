//! Finite C-sets over a [`Schema`], checked on construction.
use crate::error::{Error, Result};
use crate::schema::{AttrId, MorId, ObjId, Path, Schema};
use crate::value::AttrValue;
use std::sync::Arc;

/// The raw data of a C-set, indexed like the schema's declarations: one set
/// size per object, one map per generating morphism (`maps[f][x]` is the
/// image of element `x` of `dom(f)`), one column per attribute.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CSetData {
    pub sizes: Vec<usize>,
    pub maps: Vec<Vec<u32>>,
    pub attributes: Vec<Vec<AttrValue>>,
}

/// A C-set whose data satisfy the schema: shapes, ranges, attribute types
/// (no NaN), and every equation at every element. It can only be obtained
/// from [`ValidatedCSet::new`].
#[derive(Clone, Debug)]
pub struct ValidatedCSet {
    schema: Arc<Schema>,
    data: CSetData,
    /// Global index of the first element of each object (elements of all
    /// objects are numbered consecutively, object by object).
    offsets: Vec<usize>,
}

impl ValidatedCSet {
    pub fn new(schema: Arc<Schema>, data: CSetData) -> Result<Self> {
        let shape = |what, expected, actual| {
            if expected == actual {
                Ok(())
            } else {
                Err(Error::ShapeMismatch {
                    what,
                    expected,
                    actual,
                })
            }
        };
        shape("sets", schema.object_count(), data.sizes.len())?;
        shape("maps", schema.morphisms().len(), data.maps.len())?;
        shape(
            "attribute columns",
            schema.attributes().len(),
            data.attributes.len(),
        )?;
        let total: usize = data.sizes.iter().sum();
        if total > u32::MAX as usize {
            return Err(Error::TooManyElements(total));
        }
        for f in schema.morphisms() {
            let map = &data.maps[f.index()];
            let (dom, cod) = (
                data.sizes[schema.dom(f).index()],
                data.sizes[schema.cod(f).index()],
            );
            if map.len() != dom {
                return Err(Error::WrongLength {
                    what: "map",
                    index: f.index(),
                    expected: dom,
                    actual: map.len(),
                });
            }
            if let Some((x, &y)) = map.iter().enumerate().find(|&(_, &y)| y as usize >= cod) {
                return Err(Error::ImageOutOfRange {
                    morphism: f.index(),
                    element: x as u32,
                    image: y,
                    codomain_size: cod,
                });
            }
        }
        for a in schema.attributes() {
            let column = &data.attributes[a.index()];
            let size = data.sizes[schema.attribute_object(a).index()];
            if column.len() != size {
                return Err(Error::WrongLength {
                    what: "attribute column",
                    index: a.index(),
                    expected: size,
                    actual: column.len(),
                });
            }
            let ty = schema.attribute_type(a);
            if let Some(x) = column.iter().position(|v| !v.admissible(ty)) {
                return Err(Error::InvalidValue {
                    attribute: a.index(),
                    element: x as u32,
                });
            }
        }
        let mut offsets = Vec::with_capacity(data.sizes.len() + 1);
        offsets.push(0);
        for &size in &data.sizes {
            offsets.push(offsets.last().unwrap() + size);
        }
        let cset = Self {
            schema,
            data,
            offsets,
        };
        for (equation, (lhs, rhs)) in cset.schema.equations().iter().enumerate() {
            for x in 0..cset.size(lhs.start) as u32 {
                if cset.follow(lhs, x) != cset.follow(rhs, x) {
                    return Err(Error::EquationFails {
                        equation,
                        element: x,
                    });
                }
            }
        }
        Ok(cset)
    }
    pub fn schema(&self) -> &Arc<Schema> {
        &self.schema
    }
    pub fn data(&self) -> &CSetData {
        &self.data
    }
    pub fn size(&self, object: ObjId) -> usize {
        self.data.sizes[object.index()]
    }
    /// The number of elements of all objects together.
    pub fn total_size(&self) -> usize {
        *self.offsets.last().unwrap()
    }
    pub fn map(&self, morphism: MorId) -> &[u32] {
        &self.data.maps[morphism.index()]
    }
    pub fn attribute(&self, attribute: AttrId) -> &[AttrValue] {
        &self.data.attributes[attribute.index()]
    }
    /// The image of element `x` of `path.start` along `path`.
    pub fn follow(&self, path: &Path, x: u32) -> u32 {
        path.morphisms
            .iter()
            .fold(x, |y, &f| self.map(f)[y as usize])
    }
    /// Global index of element `x` of `object` (see [`Self::local`]).
    pub(crate) fn global(&self, object: ObjId, x: u32) -> u32 {
        (self.offsets[object.index()] + x as usize) as u32
    }
    /// The object and local index of a global element.
    pub(crate) fn local(&self, global: u32) -> (ObjId, u32) {
        let object = self.offsets.partition_point(|&o| o <= global as usize) - 1;
        (
            ObjId(object as u32),
            (global as usize - self.offsets[object]) as u32,
        )
    }
    pub(crate) fn offset(&self, object: ObjId) -> usize {
        self.offsets[object.index()]
    }
}
