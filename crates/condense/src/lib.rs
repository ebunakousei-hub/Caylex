#![allow(
    clippy::cloned_ref_to_slice_refs,
    clippy::items_after_test_module,
    clippy::needless_borrow,
    clippy::needless_range_loop,
    clippy::redundant_closure
)]

/// The drlib port lives in the `rust_drlib` crate; `condense::dr` keeps the old path.
pub use rust_drlib as dr;

/// Validated finite-graph domain model, induced-copy scanner, and legacy `drscan` bridge.
pub mod realize;
pub use realize::{graph, native_engine, realization, realization_type};
