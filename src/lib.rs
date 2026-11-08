//! Exact finite permutation groups. Points are zero based; products act on the right.
//!
//! ```
//! use caylex::{Permutation, PermutationGroup, Result};
//! # fn main() -> Result<()> {
//! let g = PermutationGroup::new(4, vec![
//!     Permutation::from_cycles(4, &[&[0, 1, 2, 3]])?,
//!     Permutation::from_cycles(4, &[&[0, 1]])?,
//! ])?;
//! assert_eq!(g.order().to_string(), "24");
//! assert!(g.contains(&Permutation::from_cycles(4, &[&[0, 2]])?)?);
//! assert_eq!(g.point_stabilizer(0)?.order().to_string(), "6");
//! g.verify()?;
//! # Ok(()) }
//! ```
pub use caylex_bsgs::{
    BuildOptions, BuildStats, MembershipWorkspace, PermutationGroup, PrefixSifter,
    VerificationReport,
};
pub use caylex_core::{ENGINE_VERSION, Error, GroupOrder, Result};
pub use caylex_graph::{
    CANONICAL_CODE_VERSION, ColoredDigraph, ColoredDigraphTransporter, Graph, GraphResult,
    GraphTransporter, SearchConfig, SearchStats, analyze_parallel,
};
pub use caylex_permutation::Permutation;
pub use caylex_realization as realization;
pub use caylex_search::{
    BranchContext, CanonicalInGroupResult, CentralizerRefiner, ColoredCsrView, GroupRefiner,
    NormalizerRefiner, Partition, RBase, RefinementContext, Refiner, RefinerSession, SearchProblem,
    SetRefiner, Side, SubgroupResult, TransporterResult, TupleRefiner, canonical_in_group,
    centralizer, intersection, normalizer, set_stabilizer, set_transporter, tuple_stabilizer,
    tuple_transporter,
};
