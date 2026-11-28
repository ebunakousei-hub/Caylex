use std::cmp::Ordering;
use std::sync::Arc;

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
    /// The events since the root while `record` holds; empty otherwise.
    pub current: Vec<TraceEvent>,
    /// Length of the trace since the root, recorded or not.
    len: usize,
    /// Whether events are stored in `current`. Only `set_symmetry` and
    /// `set_best` read the stored events; a search that calls neither again
    /// stops recording (see [`Self::stop_recording`]).
    record: bool,
    pub symmetry: Option<Arc<Vec<TraceEvent>>>,
    pub best: Option<Arc<Vec<TraceEvent>>>,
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
            len: 0,
            record: true,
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
    #[inline(always)]
    pub fn emit(&mut self, event: TraceEvent) -> bool {
        let pos = self.len;
        if let Some(reference) = &self.symmetry {
            self.symmetry_possible &= reference.get(pos) == Some(&event);
        }
        if self.canonical_cmp == Ordering::Equal {
            if let Some(best) = &self.best {
                self.canonical_cmp = best.get(pos).map_or(Ordering::Greater, |b| event.cmp(b));
            }
        }
        if self.record {
            self.current.push(event);
        }
        self.len += 1;
        !self.enabled
            || self.symmetry_possible
            || (self.canonical_mode && self.canonical_cmp != Ordering::Greater)
    }
    /// Emits `Cell { tag, cell: c, key: keys[v], size: 1 }` for each cell
    /// `c = {v}` of `p` from `cell` on, in order, while the cells are
    /// singletons, stopping after the first event whose `emit` answers
    /// false. Returns that answer (true if every event was accepted) and
    /// the cell after the last one emitted.
    ///
    /// This is exactly `emit` of each event in turn. When nothing is
    /// recorded and the comparison with the best trace is already decided
    /// (`canonical_cmp != Equal`, or no best trace), an event changes only
    /// `len` and `symmetry_possible`, the latter only from true to false
    /// (`&=`), and the answer is `!enabled || symmetry_possible || c` with
    /// `c = canonical_mode && canonical_cmp != Greater` fixed for the whole
    /// run. So the loop below compares with the reference only while
    /// `symmetry_possible` holds and evaluates the same answers; otherwise
    /// it falls back to `emit`.
    pub fn emit_singleton_cells(
        &mut self,
        p: &crate::Partition,
        keys: &[u32],
        tag: u32,
        mut cell: usize,
    ) -> (bool, usize) {
        let n = p.degree();
        if self.record || (self.canonical_cmp == Ordering::Equal && self.best.is_some()) {
            while cell < n && p.next[cell] == cell + 1 {
                let key = keys[p.vertices[cell] as usize];
                let accepted = self.emit(TraceEvent::Cell {
                    tag,
                    cell,
                    key,
                    size: 1,
                });
                cell += 1;
                if !accepted {
                    return (false, cell);
                }
            }
            return (true, cell);
        }
        let fixed =
            !self.enabled || (self.canonical_mode && self.canonical_cmp != Ordering::Greater);
        let reference = self.symmetry.as_deref().map_or(&[][..], Vec::as_slice);
        let compare = self.symmetry.is_some();
        let (mut len, mut possible) = (self.len, self.symmetry_possible);
        let mut accepted = true;
        while cell < n && p.next[cell] == cell + 1 {
            // Read even when unused, as `emit` of the event would.
            let key = keys[p.vertices[cell] as usize];
            if compare && possible {
                possible = matches!(
                    reference.get(len),
                    Some(&TraceEvent::Cell { tag: t, cell: c, key: k, size: 1 })
                        if t == tag && c == cell && k == key
                );
            }
            len += 1;
            cell += 1;
            if !(fixed || possible) {
                accepted = false;
                break;
            }
        }
        self.len = len;
        self.symmetry_possible = possible;
        (accepted, cell)
    }
    /// Length of the trace since the root.
    pub fn len(&self) -> usize {
        self.len
    }
    /// Stops storing events; `len`, the comparisons with the reference and
    /// the best trace, and checkpoints are unaffected. `set_symmetry` and
    /// `set_best` (the only readers of `current`) must not be called
    /// afterwards. Subgroup and transporter searches stop once the
    /// reference trace is set: from then on only its comparisons and the
    /// trace length matter.
    pub fn stop_recording(&mut self) {
        self.record = false;
        self.current = Vec::new();
    }
    pub fn checkpoint(&self) -> TraceMark {
        TraceMark {
            len: self.len,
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
        assert!(self.record, "the trace is not recorded");
        self.symmetry = Some(Arc::new(self.current.clone()));
        self.symmetry_possible = true;
        self.symmetry_version += 1;
    }
    /// Full lexicographic comparison at a leaf. During refinement Equal means
    /// an equal prefix, so lengths must also be compared here.
    pub fn canonical_cmp(&self) -> Ordering {
        self.canonical_cmp.then_with(|| {
            self.best
                .as_ref()
                .map_or(Ordering::Less, |best| self.len.cmp(&best.len()))
        })
    }
    pub fn set_best(&mut self) {
        assert!(self.record, "the trace is not recorded");
        self.best = Some(
            if let Some(reference) = self
                .symmetry
                .as_ref()
                .filter(|reference| self.symmetry_possible && reference.len() == self.len)
            {
                Arc::clone(reference)
            } else {
                Arc::new(self.current.clone())
            },
        );
        self.canonical_cmp = Ordering::Equal;
        self.best_version += 1;
    }
    pub fn take_symmetry_trace(&mut self) -> Vec<TraceEvent> {
        self.symmetry.take().map_or_else(Vec::new, |trace| {
            Arc::try_unwrap(trace).unwrap_or_else(|trace| (*trace).clone())
        })
    }
    pub fn rollback(&mut self, mark: TraceMark) {
        self.len = mark.len;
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
            assert_eq!(
                t.canonical_cmp(),
                t.best.as_ref().map_or(Ordering::Less, |best| t
                    .current
                    .as_slice()
                    .cmp(best.as_slice()))
            );
            if t.symmetry.is_none() {
                t.set_symmetry();
            }
            if t.best
                .as_ref()
                .is_none_or(|best| t.current.as_slice() < best.as_slice())
            {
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

    #[test]
    fn singleton_runs_emit_exactly_like_single_events() {
        // Partition with singletons and larger cells: colours give cells
        // {0} {1} {2} {3,4} {5} {6} {7,8,9} {10} in position order.
        let colors = [0, 1, 2, 3, 3, 4, 5, 6, 6, 6, 7];
        let p = crate::Partition::new(&colors).unwrap();
        let keys: Vec<u32> = (0..11).map(|v| (v * 5 % 3) as u32).collect();
        let n = p.degree();
        let cell_event = |cell: usize, key: u32| TraceEvent::Cell {
            tag: 2,
            cell,
            key,
            size: 1,
        };
        // A reference that agrees with the singleton events of the run from
        // cell 0 except, when `wrong` is given, at that cell.
        let reference = |wrong: Option<usize>| {
            let mut events = vec![TraceEvent::Refiner(0)];
            for c in 0..n {
                let key = keys[p.vertices()[c] as usize];
                events.push(cell_event(c, key + u32::from(wrong == Some(c))));
            }
            events
        };
        // Every combination of the tracer states that the fast path
        // distinguishes: recording, trace pruning, canonical mode with a
        // best trace that is equal, smaller or greater so far, and a
        // reference that agrees, disagrees somewhere, or is missing.
        for scenario in 0..96 {
            let build = || {
                let enabled = scenario & 1 == 1;
                let canonical = scenario & 2 == 2;
                let mut t = Tracer::new(enabled, canonical);
                t.emit(TraceEvent::Refiner(0));
                match (scenario >> 2) % 3 {
                    0 => {}
                    1 => t.symmetry = Some(Arc::new(reference(None))),
                    _ => t.symmetry = Some(Arc::new(reference(Some(2 + scenario % 3)))),
                }
                if canonical {
                    match (scenario >> 4) % 3 {
                        0 => {}
                        1 => {
                            t.best = Some(Arc::new(reference(Some(1))));
                            t.canonical_cmp = Ordering::Equal;
                        }
                        _ => {
                            t.best = Some(Arc::new(reference(None)));
                            t.canonical_cmp = Ordering::Greater;
                        }
                    }
                }
                if scenario >= 48 {
                    t.stop_recording();
                }
                t
            };
            for start in [0, 3, 5] {
                let mut fast = build();
                let mut slow = build();
                let got = fast.emit_singleton_cells(&p, &keys, 2, start);
                let mut cell = start;
                let mut accepted = true;
                while cell < n && p.next_cell(cell) == cell + 1 {
                    let key = keys[p.vertices()[cell] as usize];
                    accepted = slow.emit(cell_event(cell, key));
                    cell += 1;
                    if !accepted {
                        break;
                    }
                }
                assert_eq!(got, (accepted, cell), "scenario {scenario} from {start}");
                assert_eq!(fast.len, slow.len);
                assert_eq!(fast.current, slow.current);
                assert_eq!(fast.symmetry_possible, slow.symmetry_possible);
                assert_eq!(fast.canonical_cmp, slow.canonical_cmp);
            }
        }
    }

    #[test]
    fn unrecorded_trace_compares_like_a_recorded_one() {
        // A subgroup search stops recording once the reference is set; the
        // answers of `emit`, the length and the rollbacks must not change.
        let event = |x: usize| match x % 3 {
            0 => TraceEvent::Refiner(x % 5),
            1 => TraceEvent::Cell {
                tag: 1,
                cell: x % 4,
                key: (x % 7) as u32,
                size: 1,
            },
            _ => TraceEvent::EndRefine,
        };
        for enabled in [false, true] {
            let mut recorded = Tracer::new(enabled, false);
            let mut unrecorded = Tracer::new(enabled, false);
            for x in 0..12 {
                recorded.emit(event(x));
                unrecorded.emit(event(x));
            }
            recorded.set_symmetry();
            unrecorded.set_symmetry();
            recorded.rollback(TraceMark {
                len: 0,
                ..recorded.checkpoint()
            });
            unrecorded.rollback(TraceMark {
                len: 0,
                ..unrecorded.checkpoint()
            });
            unrecorded.stop_recording();
            let mut marks = vec![];
            let mut seed = 11usize;
            for step in 0..200 {
                seed = seed
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let choice = (seed >> 33) % 4;
                if choice == 0 {
                    marks.push((recorded.checkpoint(), unrecorded.checkpoint()));
                } else if choice == 1 && !marks.is_empty() {
                    let (a, b) = marks.pop().unwrap();
                    recorded.rollback(a);
                    unrecorded.rollback(b);
                } else {
                    // Mostly the reference event at this position, sometimes not.
                    let x = if (seed >> 40) % 5 == 0 {
                        step
                    } else {
                        recorded.len()
                    };
                    assert_eq!(recorded.emit(event(x)), unrecorded.emit(event(x)));
                }
                assert_eq!(recorded.len(), unrecorded.len());
                assert_eq!(recorded.len(), recorded.current.len());
                assert_eq!(recorded.symmetry_possible(), unrecorded.symmetry_possible());
                assert!(unrecorded.current.is_empty());
            }
        }
    }

    #[test]
    fn full_comparison_handles_prefix_lengths_and_shared_reference() {
        let mut t = Tracer::new(false, true);
        t.emit(TraceEvent::Refiner(1));
        let short = t.checkpoint();
        t.emit(TraceEvent::Leaf);
        t.set_symmetry();
        t.set_best();
        assert!(Arc::ptr_eq(
            t.symmetry.as_ref().unwrap(),
            t.best.as_ref().unwrap()
        ));
        assert_eq!(t.canonical_cmp(), Ordering::Equal);
        let mark = t.checkpoint();
        t.emit(TraceEvent::Leaf);
        assert_eq!(t.canonical_cmp(), Ordering::Greater);
        t.rollback(mark);
        // A proper prefix of the best trace compares less.
        t.rollback(short);
        assert_eq!(t.current.len(), 1);
        assert_eq!(t.canonical_cmp(), Ordering::Less);
    }
}
