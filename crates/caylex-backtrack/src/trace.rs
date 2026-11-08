use std::cmp::Ordering;

/// Exact, collision-free refinement events. No vertex IDs occur in the trace.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TraceEvent {
    Refiner(usize),
    Splitter {
        tag: u32,
        cell: usize,
        size: usize,
    },
    Cell {
        tag: u32,
        cell: usize,
        key: u32,
        size: usize,
    },
    EndRefine,
    Individualize {
        cell: usize,
        size: usize,
    },
    Leaf,
}
#[derive(Clone, Debug)]
pub struct RBase {
    pub points: Vec<u32>,
    pub order: Vec<u32>,
    pub trace: Vec<TraceEvent>,
}

pub(crate) struct Tracer {
    pub current: Vec<TraceEvent>,
    pub symmetry: Option<Vec<TraceEvent>>,
    pub best: Option<Vec<TraceEvent>>,
    pub enabled: bool,
    pub canonical_mode: bool,
    symmetry_possible: bool,
    canonical_cmp: Ordering,
}
impl Tracer {
    pub fn new(enabled: bool, canonical_mode: bool) -> Self {
        Self {
            current: vec![],
            symmetry: None,
            best: None,
            enabled,
            canonical_mode,
            symmetry_possible: true,
            canonical_cmp: Ordering::Less,
        }
    }
    pub fn emit(&mut self, event: TraceEvent) -> bool {
        let pos = self.current.len();
        if let Some(reference) = &self.symmetry {
            self.symmetry_possible &= reference.get(pos) == Some(&event);
        }
        if self.canonical_cmp == Ordering::Equal {
            if let Some(best) = &self.best {
                self.canonical_cmp = best.get(pos).map_or(Ordering::Greater, |b| event.cmp(b));
            }
        }
        self.current.push(event);
        !self.enabled
            || self.symmetry_possible
            || (self.canonical_mode && self.canonical_cmp != Ordering::Greater)
    }
    pub fn rollback(&mut self, mark: usize) {
        self.current.truncate(mark);
        self.symmetry_possible = self.symmetry.as_ref().is_none_or(|t| {
            self.current.len() <= t.len() && self.current == t[..self.current.len()]
        });
        self.canonical_cmp = self.best.as_ref().map_or(Ordering::Less, |best| {
            let common = self.current.len().min(best.len());
            self.current[..common].cmp(&best[..common]).then_with(|| {
                if self.current.len() > best.len() {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            })
        });
    }
}
