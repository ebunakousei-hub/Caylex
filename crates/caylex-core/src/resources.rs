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
