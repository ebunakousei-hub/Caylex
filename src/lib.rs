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
    BuildOptions, BuildStats, MembershipWorkspace, PermutationGroup, VerificationReport,
};
pub use caylex_core::{Error, GroupOrder, Result};
pub use caylex_graph::{
    ColoredDigraph, Graph, GraphResult, GraphTransporter, SearchConfig, SearchStats,
};
pub use caylex_permutation::Permutation;
pub use caylex_search::{
    CentralizerRefiner, GroupRefiner, NormalizerRefiner, RBase, RefinementContext, Refiner,
    SearchProblem, SetRefiner, Side, SubgroupResult, TransporterResult, TupleRefiner, centralizer,
    intersection, normalizer, set_stabilizer, set_transporter, tuple_stabilizer, tuple_transporter,
};
