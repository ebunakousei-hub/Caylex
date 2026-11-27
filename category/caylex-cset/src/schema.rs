//! Finitely presented schemas: objects, generating morphisms, equations
//! between paths, and attributes.
//!
//! A [`Schema`] exists only after [`SchemaBuilder::build`] has checked it:
//! every identifier belongs to it, every path composes, and the two sides
//! of every equation share their endpoints.
use crate::error::{Error, Result, Side};
use crate::value::AttrType;

/// An object of a schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ObjId(pub(crate) u32);
/// A generating morphism of a schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MorId(pub(crate) u32);
/// An attribute of a schema (a map from an object to a value type).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AttrId(pub(crate) u32);

macro_rules! index {
    ($($id:ident),*) => {$(
        impl $id {
            /// The position in declaration order.
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )*};
}
index!(ObjId, MorId, AttrId);

/// A path of generating morphisms from `start`, in diagrammatic order:
/// `[f, g]` is `f` followed by `g` (the element `x` goes to `g(f(x))`). The
/// empty path is the identity of `start`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Path {
    pub start: ObjId,
    pub morphisms: Vec<MorId>,
}
impl Path {
    pub fn new(start: ObjId, morphisms: impl IntoIterator<Item = MorId>) -> Self {
        Self {
            start,
            morphisms: morphisms.into_iter().collect(),
        }
    }
    pub fn identity(start: ObjId) -> Self {
        Self::new(start, [])
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Morphism {
    pub(crate) name: String,
    pub(crate) dom: ObjId,
    pub(crate) cod: ObjId,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Attribute {
    pub(crate) name: String,
    pub(crate) object: ObjId,
    pub(crate) ty: AttrType,
}

/// A checked schema (see the module documentation). The empty schema is
/// valid.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Schema {
    objects: Vec<String>,
    morphisms: Vec<Morphism>,
    attributes: Vec<Attribute>,
    equations: Vec<(Path, Path)>,
}
impl Schema {
    pub fn builder() -> SchemaBuilder {
        SchemaBuilder::default()
    }
    pub fn object_count(&self) -> usize {
        self.objects.len()
    }
    pub fn objects(&self) -> impl ExactSizeIterator<Item = ObjId> + '_ {
        (0..self.objects.len() as u32).map(ObjId)
    }
    pub fn morphisms(&self) -> impl ExactSizeIterator<Item = MorId> + '_ {
        (0..self.morphisms.len() as u32).map(MorId)
    }
    pub fn attributes(&self) -> impl ExactSizeIterator<Item = AttrId> + '_ {
        (0..self.attributes.len() as u32).map(AttrId)
    }
    /// The object at `index` in declaration order, if there is one.
    pub fn object(&self, index: usize) -> Option<ObjId> {
        (index < self.objects.len()).then_some(ObjId(index as u32))
    }
    /// The generating morphism at `index` in declaration order, if there is
    /// one.
    pub fn morphism_id(&self, index: usize) -> Option<MorId> {
        (index < self.morphisms.len()).then_some(MorId(index as u32))
    }
    pub fn object_name(&self, object: ObjId) -> &str {
        &self.objects[object.index()]
    }
    pub fn morphism_name(&self, morphism: MorId) -> &str {
        &self.morphisms[morphism.index()].name
    }
    pub fn attribute_name(&self, attribute: AttrId) -> &str {
        &self.attributes[attribute.index()].name
    }
    pub fn dom(&self, morphism: MorId) -> ObjId {
        self.morphisms[morphism.index()].dom
    }
    pub fn cod(&self, morphism: MorId) -> ObjId {
        self.morphisms[morphism.index()].cod
    }
    pub fn attribute_object(&self, attribute: AttrId) -> ObjId {
        self.attributes[attribute.index()].object
    }
    pub fn attribute_type(&self, attribute: AttrId) -> AttrType {
        self.attributes[attribute.index()].ty
    }
    /// The equations `lhs = rhs`, each between two paths with common
    /// endpoints.
    pub fn equations(&self) -> &[(Path, Path)] {
        &self.equations
    }
    /// The attributes on `object`, in declaration order.
    pub(crate) fn attributes_of(&self, object: ObjId) -> impl Iterator<Item = AttrId> + '_ {
        self.attributes()
            .filter(move |&a| self.attribute_object(a) == object)
    }
    /// The object a path ends at (the path is known to compose).
    pub(crate) fn end(&self, path: &Path) -> ObjId {
        path.morphisms.last().map_or(path.start, |&m| self.cod(m))
    }
}

/// Collects declarations; [`SchemaBuilder::build`] checks them.
#[derive(Clone, Debug, Default)]
pub struct SchemaBuilder {
    schema: Schema,
}
impl SchemaBuilder {
    pub fn object(&mut self, name: impl Into<String>) -> ObjId {
        self.schema.objects.push(name.into());
        ObjId(self.schema.objects.len() as u32 - 1)
    }
    pub fn morphism(&mut self, name: impl Into<String>, dom: ObjId, cod: ObjId) -> MorId {
        self.schema.morphisms.push(Morphism {
            name: name.into(),
            dom,
            cod,
        });
        MorId(self.schema.morphisms.len() as u32 - 1)
    }
    pub fn attribute(&mut self, name: impl Into<String>, object: ObjId, ty: AttrType) -> AttrId {
        self.schema.attributes.push(Attribute {
            name: name.into(),
            object,
            ty,
        });
        AttrId(self.schema.attributes.len() as u32 - 1)
    }
    pub fn equation(&mut self, lhs: Path, rhs: Path) -> &mut Self {
        self.schema.equations.push((lhs, rhs));
        self
    }
    pub fn build(self) -> Result<Schema> {
        let schema = self.schema;
        let objects = schema.objects.len();
        let known = |kind, index: usize, bound: usize| {
            if index < bound {
                Ok(())
            } else {
                Err(Error::UnknownId { kind, index })
            }
        };
        for m in &schema.morphisms {
            known("object", m.dom.index(), objects)?;
            known("object", m.cod.index(), objects)?;
        }
        for a in &schema.attributes {
            known("object", a.object.index(), objects)?;
        }
        for (equation, (lhs, rhs)) in schema.equations.iter().enumerate() {
            for (side, path) in [(Side::Left, lhs), (Side::Right, rhs)] {
                known("object", path.start.index(), objects)?;
                let mut at = path.start;
                for (position, &m) in path.morphisms.iter().enumerate() {
                    known("morphism", m.index(), schema.morphisms.len())?;
                    if schema.dom(m) != at {
                        return Err(Error::PathNotComposable {
                            equation,
                            side,
                            position,
                        });
                    }
                    at = schema.cod(m);
                }
            }
            if lhs.start != rhs.start || schema.end(lhs) != schema.end(rhs) {
                return Err(Error::EquationEndpoints { equation });
            }
        }
        Ok(schema)
    }
}
