//! Attribute values and their total order.
//!
//! Vertex colours of the encoding are ranks of values in this order
//! (category/docs/architecture.md §7-2): ranks depend only on the values,
//! never on element labels, insertion order or hashing, so canonical forms
//! are invariant.
use std::cmp::Ordering;

/// The type of an attribute.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[non_exhaustive]
pub enum AttrType {
    Int,
    /// A float compared by `f64::total_cmp`; NaN is rejected, and equality is
    /// exact (no tolerance).
    Float,
    /// Text compared by its bytes, lexicographically.
    Text,
}

/// One attribute value.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum AttrValue {
    Int(i64),
    Float(f64),
    Text(String),
}
impl AttrValue {
    pub fn attr_type(&self) -> AttrType {
        match self {
            Self::Int(_) => AttrType::Int,
            Self::Float(_) => AttrType::Float,
            Self::Text(_) => AttrType::Text,
        }
    }
    /// Whether the value may be stored under `ty`: the right type, and not
    /// a NaN.
    pub(crate) fn admissible(&self, ty: AttrType) -> bool {
        self.attr_type() == ty && !matches!(self, Self::Float(x) if x.is_nan())
    }
}
/// Values of different types are ordered by type; within a type as above.
/// On admissible values (no NaN) this is a total order, and `==` agrees
/// with it (`0.0` and `-0.0` differ, as `total_cmp` says).
impl Ord for AttrValue {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Float(a), Self::Float(b)) => a.total_cmp(b),
            (Self::Text(a), Self::Text(b)) => a.as_bytes().cmp(b.as_bytes()),
            _ => self.attr_type().cmp(&other.attr_type()),
        }
    }
}
impl PartialOrd for AttrValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq for AttrValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for AttrValue {}
impl std::hash::Hash for AttrValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Int(x) => (0u8, x).hash(state),
            Self::Float(x) => (1u8, x.to_bits()).hash(state),
            Self::Text(x) => (2u8, x).hash(state),
        }
    }
}
