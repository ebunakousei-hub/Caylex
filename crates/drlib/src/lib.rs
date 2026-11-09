//! `rust_drlib`: native Rust port of `drlib` (GAP library + C core,
//! `DefectRealization_lite/drlib/`) with the orbit-presheaf extension.
//! No GAP, nauty or external solver is needed (`geng` is optional for scans
//! with more than 8 vertices).
//!
//! The source files are organized into four layer directories under `src/`;
//! each module names the drlib file it replaces.
//!
//! 1. **Combinatorial kernel** (`src/kernel/`, [`kernel`])
//!    * [`graph`]  - `graph.g`: bitset graphs, graph6, constructors
//!    * [`perm`]   - GAP permutation groups: Schreier-Sims, stabilisers, orbits
//!    * [`aut`]    - nauty/GRAPE: automorphism groups by individualisation-refinement,
//!      edge-coloured automorphism groups (2-closure), canonical forms
//! 2. **Probe and realization theory** (`src/theory/`, [`theory`])
//!    * [`copies`]  - `copies.g`: induced copies, rooted embeddings
//!    * [`types`]   - `types.g`: types `(H, pi)`, canonical keys, `DR_AllTypes`
//!    * [`analyse`] - `analyse.g`: `DR_Analyse` (copies, (T), (C1), the type)
//!    * [`tuple_orbits`] - (new) canonical images of point tuples under a group;
//!      `Emb(A,B)/G` without listing `Emb(A,B)`
//!    * [`joint`] - (new) simultaneous realization of a probe family: joint fusion,
//!      joint keys, family scans
//!    * [`category`] - (new) orbit presheaves `A |-> Emb(A,B)/G`; a realization is a
//!      natural transformation `h_Y -> O_{B,G}`, (T)/(C1) are surjectivity at `Y`/`K_1`
//! 3. **Searches** (`src/search/`, [`search`])
//!    * [`scan`]   - `scan.g`, `drfilter.c`, `drgeng.c`: exhaustive scans with the
//!      necessary-condition filter of `drcore.h`
//!    * [`coset`]  - `coset.g`, `drcoset.c`: targeted search by coset construction
//!      (2-closure, kill/co-kill, epimorphism and `Aut(G)` reductions, exact mode)
//!    * [`gprofile`] - `DR_GProfileOK`: (C1)/profile pre-check on `G`-orbits
//!    * [`dpll`]   - `drcoset.c` DPLL with lazily learned clauses over free orbitals
//!    * [`groups`] - `groups.g`: built-in, graph-like and JSON group lists, `DR_TargetSearch`
//!    * [`config`] - `drconfig.c`: CEGAR configuration export
//! 4. **Interfaces** (`src/interface/`, [`interface`])
//!    * [`io`]  - `io.g`: drlib JSON-lines results, `DR_ScanFile`, `DR_ScanMissing`
//!    * [`cli`] - the `condense dr ...` subcommands
//!
//! Every reported realization is decided exactly by [`analyse`]; filters and
//! pruning only remove candidates by proved necessary conditions (or, in the
//! documented `exact`/`dpll` modes, restrict to hosts on which the acting
//! group is transitive on the copies).

#![allow(
    clippy::collapsible_if,
    clippy::identity_op,
    clippy::manual_is_multiple_of,
    clippy::needless_range_loop,
    clippy::only_used_in_recursion,
    clippy::should_implement_trait,
    clippy::too_many_arguments,
    clippy::type_complexity
)]

// 1. Combinatorial kernel (`src/kernel/`)
#[path = "kernel/aut.rs"]
pub mod aut;
#[path = "kernel/graph.rs"]
pub mod graph;
#[path = "kernel/perm.rs"]
pub mod perm;

// 2. Probe and realization theory (`src/theory/`)
#[path = "theory/analyse.rs"]
pub mod analyse;
#[path = "theory/category.rs"]
pub mod category;
#[path = "theory/copies.rs"]
pub mod copies;
#[path = "theory/joint.rs"]
pub mod joint;
#[path = "theory/tuple_orbits.rs"]
pub mod tuple_orbits;
#[path = "theory/types.rs"]
pub mod types;

// 3. Searches (`src/search/`)
#[path = "search/config.rs"]
pub mod config;
#[path = "search/coset.rs"]
pub mod coset;
#[path = "search/dpll.rs"]
pub mod dpll;
#[path = "search/gprofile.rs"]
pub mod gprofile;
#[path = "search/groups.rs"]
pub mod groups;
#[path = "search/scan.rs"]
pub mod scan;

// 4. Interfaces (`src/interface/`)
#[path = "interface/cli.rs"]
pub mod cli;
#[path = "interface/io.rs"]
pub mod io;

/// Layer 1: Combinatorial kernel (`graph`, `perm`, `aut`).
pub mod kernel {
    pub use crate::{aut, graph, perm};
}

/// Layer 2: Probe and realization theory (`copies`, `types`, `analyse`, `tuple_orbits`, `joint`, `category`).
pub mod theory {
    pub use crate::{analyse, category, copies, joint, tuple_orbits, types};
}

/// Layer 3: Exhaustive and targeted searches (`scan`, `coset`, `gprofile`, `dpll`, `groups`, `config`).
pub mod search {
    pub use crate::{config, coset, dpll, gprofile, groups, scan};
}

/// Layer 4: File I/O and CLI subcommands (`io`, `cli`).
pub mod interface {
    pub use crate::{cli, io};
}

/// Keep legacy infallible kernel calls inside a fallible resource boundary.
/// Unexpected panics still unwind; only an expired budget becomes a limit error.
pub(crate) fn resource_work<T>(
    context: &caylex_core::ResourceContext,
    work: impl FnOnce() -> anyhow::Result<T>,
) -> anyhow::Result<T> {
    let _guard = context.enter()?;
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(work)) {
        Ok(result) => {
            let value = result?;
            caylex_core::resources::checkpoint()?;
            Ok(value)
        }
        Err(payload) => match caylex_core::resources::checkpoint() {
            Err(error) => Err(error.into()),
            Ok(()) => std::panic::resume_unwind(payload),
        },
    }
}

pub(crate) struct OwnedChild(pub std::process::Child);
impl std::ops::Deref for OwnedChild {
    type Target = std::process::Child;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for OwnedChild {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl Drop for OwnedChild {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}
