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
    ColorCount {
        tag: u32,
        cell: usize,
        color: u64,
        count: u32,
    },
    EndRefine,
    Individualize {
        cell: usize,
        size: usize,
    },
    Leaf,
}

#[cfg(test)]
mod tests {
    use super::*;
    fn assert_restored(t: &Tracer) {
        let symmetry = t
            .symmetry
            .as_ref()
            .is_none_or(|s| t.current.len() <= s.len() && t.current == s[..t.current.len()]);
        let canonical = t.best.as_ref().map_or(Ordering::Less, |best| {
            let common = t.current.len().min(best.len());
            t.current[..common].cmp(&best[..common]).then_with(|| {
                if t.current.len() > best.len() {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            })
        });
        assert_eq!(t.symmetry_possible, symmetry);
        assert_eq!(t.canonical_cmp, canonical);
    }
    fn explore(t: &mut Tracer, depth: usize, seed: usize) {
        if depth == 0 {
            t.emit(TraceEvent::Leaf);
            if t.symmetry.is_none() {
                t.set_symmetry();
            }
            if t.best.as_ref().is_none_or(|best| t.current < *best) {
                t.set_best();
            }
            return;
        }
        for branch in 0..3 {
            let mark = t.checkpoint();
            t.emit(TraceEvent::Refiner((seed + branch * 7) % 11));
            explore(t, depth - 1, seed * 3 + branch);
            t.rollback(mark);
            assert_restored(t);
        }
    }
    #[test]
    fn constant_time_marks_match_full_slice_oracle_across_best_updates() {
        let mut tracer = Tracer::new(false, true);
        explore(&mut tracer, 6, 5);
        assert!(tracer.best_version > 1);
        assert_eq!(tracer.symmetry_version, 1);
    }
}
#[derive(Clone, Debug)]
pub struct RBase {
    pub points: Vec<u32>,
    pub order: Vec<u32>,
    pub trace: Vec<TraceEvent>,
    /// Ordered structural cell IDs before each reference decision.
    pub partitions: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
pub(crate) struct TraceMark {
    len: usize,
    symmetry_possible: bool,
    canonical_cmp: Ordering,
    symmetry_version: u64,
    best_version: u64,
}

pub(crate) struct Tracer {
    pub current: Vec<TraceEvent>,
    pub symmetry: Option<Vec<TraceEvent>>,
    pub best: Option<Vec<TraceEvent>>,
    pub enabled: bool,
    pub canonical_mode: bool,
    symmetry_possible: bool,
    canonical_cmp: Ordering,
    symmetry_version: u64,
    best_version: u64,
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
            symmetry_version: 0,
            best_version: 0,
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
    pub fn checkpoint(&self) -> TraceMark {
        TraceMark {
            len: self.current.len(),
            symmetry_possible: self.symmetry_possible,
            canonical_cmp: self.canonical_cmp,
            symmetry_version: self.symmetry_version,
            best_version: self.best_version,
        }
    }
    pub fn symmetry_possible(&self) -> bool {
        self.symmetry_possible
    }
    pub fn set_symmetry(&mut self) {
        self.symmetry = Some(self.current.clone());
        self.symmetry_version += 1;
    }
    pub fn set_best(&mut self) {
        self.best = Some(self.current.clone());
        self.best_version += 1;
    }
    pub fn rollback(&mut self, mark: TraceMark) {
        self.current.truncate(mark.len);
        // A new reference/best was found below this checkpoint and therefore
        // shares its entire prefix. No trace-slice scan is needed on rollback.
        self.symmetry_possible = if self.symmetry_version != mark.symmetry_version {
            true
        } else {
            mark.symmetry_possible
        };
        self.canonical_cmp = if self.best_version != mark.best_version {
            Ordering::Equal
        } else {
            mark.canonical_cmp
        };
    }
}
