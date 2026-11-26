//! Cooperative, nested deadlines across all algorithm phases on this thread.
use crate::{Error, Result};
pub use caylex_resource::{ProcessMemory, process_memory};
use std::{
    cell::{Cell, RefCell},
    time::Instant,
};

#[derive(Clone, Copy, Debug, Default)]
pub struct ResourceLimits {
    pub time_limit_ms: Option<u64>,
    /// Absolute process memory, including the runtime and caller's allocations.
    pub memory_limit_bytes: Option<usize>,
}
#[derive(Clone)]
struct State {
    start: Instant,
    limits: ResourceLimits,
}
// Both initializers are already `const`; Clippy 1.100 still reports
// `missing_const_for_thread_local` on them (a false positive).
thread_local! { #[allow(clippy::missing_const_for_thread_local)] static SCOPES: RefCell<Vec<Option<State>>> = const { RefCell::new(Vec::new()) }; }
thread_local! { #[allow(clippy::missing_const_for_thread_local)] static ACTIVE: Cell<usize> = const { Cell::new(0) }; }
thread_local! { #[allow(clippy::missing_const_for_thread_local)] static FAULTS: RefCell<Vec<Option<Fault>>> = const { RefCell::new(Vec::new()) }; }
thread_local! { #[allow(clippy::missing_const_for_thread_local)] static ARMED: Cell<usize> = const { Cell::new(0) }; }

#[derive(Clone, Copy)]
struct Fault {
    /// Checkpoints observed on this thread since the guard was armed.
    seen: u64,
    /// 1-based index of the first failing checkpoint; `None` only counts.
    fail_at: Option<u64>,
}

/// Deterministic interruption for tests: while the guard lives, the `n`-th
/// [`checkpoint`] call on this thread (counted from arming) and every later
/// one return [`Error::TimeLimit`] with `limit_ms: 0`, exactly as an expired
/// zero-millisecond deadline would. Callers therefore take their ordinary
/// resource-limit paths, and the error stays sticky like a real deadline.
///
/// An armed guard counts as an active budget ([`budget_active`] is true), so
/// code that only prepares for interruption under a budget (for example the
/// backup in `PermutationGroup::adjoin_generator`) behaves as under a time
/// limit. When no guard is armed nothing changes: [`checkpoint`] keeps its
/// single thread-local test, and only the cold path reads one more counter.
///
/// Guards nest like [`ResourceScope`]: each counts every checkpoint, the first
/// to reach its index fails it, and they may be dropped in any order. Faults
/// are thread-local and deliberately not part of a [`ResourceContext`]
/// snapshot, since counts across threads would not be deterministic.
///
/// ```
/// use caylex_core::{Error, resources::{FaultInjection, checkpoint}};
/// let fault = FaultInjection::fail_at(2);
/// assert!(checkpoint().is_ok());
/// assert!(matches!(checkpoint(), Err(Error::TimeLimit { limit_ms: 0, .. })));
/// assert!(checkpoint().is_err());
/// assert!(fault.fired());
/// assert_eq!(fault.checkpoints(), 3);
/// drop(fault);
/// assert!(checkpoint().is_ok());
/// ```
pub struct FaultInjection {
    depth: usize,
    _local: std::marker::PhantomData<std::rc::Rc<()>>,
}
impl FaultInjection {
    /// Fail the `n`-th checkpoint after arming (1-based) and all later ones.
    /// Panics if `n` is zero.
    pub fn fail_at(n: u64) -> Self {
        assert!(n > 0, "checkpoint indices are 1-based");
        Self::arm(Some(n))
    }
    /// Count checkpoints without failing any, to size a [`Self::fail_at`]
    /// sweep. Counting alone also makes [`budget_active`] true.
    pub fn counting() -> Self {
        Self::arm(None)
    }
    fn arm(fail_at: Option<u64>) -> Self {
        let depth = FAULTS.with(|faults| {
            let mut faults = faults.borrow_mut();
            faults.push(Some(Fault { seen: 0, fail_at }));
            faults.len() - 1
        });
        ARMED.with(|armed| armed.set(armed.get() + 1));
        ACTIVE.with(|active| active.set(active.get() + 1));
        Self {
            depth,
            _local: std::marker::PhantomData,
        }
    }
    fn fault(&self) -> Fault {
        FAULTS.with(|faults| faults.borrow()[self.depth].expect("armed fault"))
    }
    /// Checkpoints observed since arming, failed ones included.
    pub fn checkpoints(&self) -> u64 {
        self.fault().seen
    }
    /// Whether this guard has failed a checkpoint.
    pub fn fired(&self) -> bool {
        let fault = self.fault();
        fault.fail_at.is_some_and(|n| fault.seen >= n)
    }
}
impl Drop for FaultInjection {
    fn drop(&mut self) {
        FAULTS.with(|faults| {
            let mut faults = faults.borrow_mut();
            faults[self.depth] = None;
            while faults.last().is_some_and(Option::is_none) {
                faults.pop();
            }
        });
        ARMED.with(|armed| armed.set(armed.get() - 1));
        ACTIVE.with(|active| active.set(active.get() - 1));
    }
}
fn injected_fault() -> Result<()> {
    FAULTS.with(|faults| {
        let mut failed = false;
        for fault in faults.borrow_mut().iter_mut().flatten() {
            fault.seen = fault.seen.saturating_add(1);
            failed |= fault.fail_at.is_some_and(|n| fault.seen >= n);
        }
        if failed {
            Err(Error::TimeLimit {
                elapsed_ms: 0,
                limit_ms: 0,
            })
        } else {
            Ok(())
        }
    })
}

/// A Send+Sync snapshot of absolute deadlines and process-memory budgets.
/// Capture before spawning threads, then enter it on each worker thread.
#[derive(Clone)]
pub struct ResourceContext {
    states: Vec<State>,
}
pub struct InheritedResources {
    _scopes: Vec<ResourceScope>,
}
impl ResourceContext {
    pub fn capture() -> Self {
        Self {
            states: SCOPES.with(|scopes| scopes.borrow().iter().flatten().cloned().collect()),
        }
    }
    pub fn enter(&self) -> Result<InheritedResources> {
        let mut scopes = Vec::with_capacity(self.states.len());
        for state in &self.states {
            let depth = SCOPES.with(|scopes| {
                let mut scopes = scopes.borrow_mut();
                let depth = scopes.len();
                scopes.push(Some(state.clone()));
                depth
            });
            ACTIVE.with(|active| active.set(active.get() + 1));
            scopes.push(ResourceScope {
                start: state.start,
                depth,
                _local: std::marker::PhantomData,
            });
        }
        let guard = InheritedResources { _scopes: scopes };
        checkpoint()?;
        Ok(guard)
    }
}

/// Must remain on the thread which created it. Nested calls inherit every
/// active outer deadline, so rebasing and output BSGS construction cannot reset it.
pub struct ResourceScope {
    start: Instant,
    depth: usize,
    _local: std::marker::PhantomData<std::rc::Rc<()>>,
}
impl ResourceScope {
    pub fn enter(limits: ResourceLimits) -> Result<Self> {
        let start = Instant::now();
        if limits.time_limit_ms.is_none() && limits.memory_limit_bytes.is_none() {
            checkpoint()?;
            return Ok(Self {
                start,
                depth: usize::MAX,
                _local: std::marker::PhantomData,
            });
        }
        let depth = SCOPES.with(|scopes| {
            let mut scopes = scopes.borrow_mut();
            let depth = scopes.len();
            scopes.push(Some(State { start, limits }));
            depth
        });
        ACTIVE.with(|active| active.set(active.get() + 1));
        let scope = Self {
            start,
            depth,
            _local: std::marker::PhantomData,
        };
        checkpoint()?;
        Ok(scope)
    }
    pub fn elapsed_ns(&self) -> u64 {
        self.start.elapsed().as_nanos().min(u64::MAX as u128) as u64
    }
}
impl Drop for ResourceScope {
    fn drop(&mut self) {
        if self.depth == usize::MAX {
            return;
        }
        SCOPES.with(|scopes| {
            let mut scopes = scopes.borrow_mut();
            scopes[self.depth] = None;
            while scopes.last().is_some_and(Option::is_none) {
                scopes.pop();
            }
        });
        ACTIVE.with(|active| active.set(active.get() - 1));
    }
}
#[inline]
pub fn checkpoint() -> Result<()> {
    if !budget_active() {
        return Ok(());
    }
    check_active()
}
#[inline]
pub fn budget_active() -> bool {
    ACTIVE.with(Cell::get) != 0
}
#[cold]
#[inline(never)]
fn check_active() -> Result<()> {
    if ARMED.with(Cell::get) != 0 {
        injected_fault()?;
    }
    SCOPES.with(|scopes| {
        let scopes = scopes.borrow();
        let mut memory = None;
        for state in scopes.iter().flatten() {
            if let Some(limit_ms) = state.limits.time_limit_ms {
                let elapsed_ms = state.start.elapsed().as_millis().min(u64::MAX as u128) as u64;
                if elapsed_ms >= limit_ms {
                    return Err(Error::TimeLimit {
                        elapsed_ms,
                        limit_ms,
                    });
                }
            }
            if let Some(limit_bytes) = state.limits.memory_limit_bytes {
                // The OS already rejects every allocation exceeding this
                // ceiling. A smaller library-only budget still needs sampling.
                if caylex_resource::enforced_worker_memory_limit()
                    .is_some_and(|cap| cap <= limit_bytes)
                {
                    continue;
                }
                let used_bytes = match memory {
                    Some(bytes) => bytes,
                    None => {
                        let bytes = process_memory()
                            .map_err(|e| Error::ResourceControl(e.to_string()))?
                            .current_bytes;
                        memory = Some(bytes);
                        bytes
                    }
                };
                if used_bytes > limit_bytes {
                    return Err(Error::MemoryLimit {
                        used_bytes,
                        limit_bytes,
                    });
                }
            }
        }
        Ok(())
    })
}
