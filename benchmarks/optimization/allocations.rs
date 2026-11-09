//! Instrument only a separate untimed probe; timing binaries use System directly.
use serde_json::{Value, json};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
};
struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static ACTIVE: AtomicBool = AtomicBool::new(false);
static CALLS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);
static REALLOCS: AtomicU64 = AtomicU64::new(0);
fn record(size: usize) {
    if ACTIVE.load(Relaxed) {
        CALLS.fetch_add(1, Relaxed);
        BYTES.fetch_add(size as u64, Relaxed);
    }
}
// SAFETY: forwards every allocation, pointer and unchanged layout to System.
// The counters neither allocate nor access allocation contents.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        if ACTIVE.load(Relaxed) {
            REALLOCS.fetch_add(1, Relaxed);
        }
        unsafe { System.realloc(ptr, layout, size) }
    }
}
pub fn start() {
    CALLS.store(0, Relaxed);
    BYTES.store(0, Relaxed);
    REALLOCS.store(0, Relaxed);
    ACTIVE.store(true, Relaxed);
}
pub fn stop() -> Value {
    ACTIVE.store(false, Relaxed);
    json!({"allocation_calls_including_realloc":CALLS.load(Relaxed),
           "reallocation_calls":REALLOCS.load(Relaxed),
           "requested_bytes_including_realloc":BYTES.load(Relaxed)})
}
